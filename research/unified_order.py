"""Order the strict unified proof audit by actual local imports.

Every explicitly selected module remains a mandatory target. Additional
local imports are included transitively. External Mathlib/upstream
modules are provided by the pinned environment; this script never
substitutes or generates proof modules.
"""
import argparse
import pathlib
import re
import sys

IMPORT = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$')
def imports(path):
    # Strip nested Lean block comments, and line comments. The import
    # header contains no strings; stop reading once declarations begin.
    s = path.read_text()
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and s.startswith('-/', i):
            depth -= 1
            i += 2
        elif not depth and s.startswith('--', i):
            j = s.find('\n', i)
            i = len(s) if j < 0 else j
        else:
            if not depth or s[i] == '\n':
                out.append(s[i])
            i += 1
    assert not depth, f'unterminated comment: {path}'
    for line in ''.join(out).splitlines():
        m = IMPORT.match(line)
        if m:
            yield from m[1].split()

def order(root, targets):
    root = pathlib.Path(root)
    # Only the copied Goldberg tree and top-level audit modules are local.
    # The pinned NoWanderingDomains source tree is already built by Lake.
    def is_local(dep):
        return (dep == 'Goldberg' or dep.startswith('Goldberg/') or '/' not in dep) and (root / (dep + '.lean')).is_file()
    state, ordered, deps = {}, [], {}
    stack = []
    def visit(name):
        if state.get(name) == 1:
            raise ValueError('local import cycle: ' + ' -> '.join(stack + [name]))
        if state.get(name) == 2:
            return
        path = root / (name + '.lean')
        if not path.is_file():
            raise FileNotFoundError(path)
        state[name] = 1
        stack.append(name)
        local = []
        for mod in imports(path):
            dep = mod.replace('.', '/')
            if is_local(dep):
                local.append(dep)
                visit(dep)
            elif dep == 'Goldberg' or dep.startswith('Goldberg/'):
                raise FileNotFoundError(f'{name} imports missing local {dep}.lean')
        stack.pop()
        deps[name] = tuple(dict.fromkeys(local))
        state[name] = 2
        ordered.append(name)
    for name in targets:
        visit(name)
    assert set(targets) <= set(ordered)
    pos = {m:i for i,m in enumerate(ordered)}
    assert all(pos[d] < pos[m] for m in ordered for d in deps[m])
    return ordered, deps

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--root', default='.')
    p.add_argument('targets', nargs='+')
    a = p.parse_args()
    ordered, deps = order(a.root, a.targets)
    # Tab-separated rows, with all dependencies on one line. The shell
    # runner checks every independent root and fails on blocked modules.
    for name in ordered:
        print(name + '\t' + ' '.join(deps[name]))
    print(f'Ordered {len(ordered)} mandatory local modules', file=sys.stderr)
