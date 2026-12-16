#!/usr/bin/env bash
# Fail closed: the asymptotic and both rigidity conclusions must be proved
# at the actual definitions, not merely as implications from analytic inputs.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ! -f Goldberg/Problem1bFinal.lean ]]; then
  echo 'NOT RELEASE-READY: missing Goldberg/Problem1bFinal.lean' >&2
  exit 1
fi
mkdir -p .lake/build/lib/lean/Goldberg
for f in Problem1b Problem1bSharp Problem1bRadius Problem1bReleaseTargets Problem1bFinal; do
  lake env lean -o ".lake/build/lib/lean/Goldberg/$f.olean" "Goldberg/$f.lean"
done
probe="$(mktemp /tmp/goldberg-1b-release-XXXXXX.lean)"
trap 'rm -f "$probe"' EXIT
cat >"$probe" <<'LEAN'
import Goldberg.Problem1bFinal
example : Goldberg1bRelease.SharpLimit := Goldberg1bRelease.sharp_final
example : Goldberg1bRelease.Rigidity := Goldberg1bRelease.rigidity_final
example : Goldberg1bRelease.CriticalRigidity := Goldberg1bRelease.critical_final
#print axioms Goldberg1bRelease.sharp_final
#print axioms Goldberg1bRelease.rigidity_final
#print axioms Goldberg1bRelease.critical_final
LEAN
lake env lean "$probe" | tee /tmp/goldberg-1b-release-axioms.txt
python3 - <<'PY'
import re
from pathlib import Path
s=Path('/tmp/goldberg-1b-release-axioms.txt').read_text()
allowed={'propext','Classical.choice','Quot.sound'}
for name in ('sharp_final','rigidity_final','critical_final'):
    m=re.search(r"'Goldberg1bRelease\."+name+r"' depends on axioms: \[([^\]]*)\]",s)
    if not m:
        raise SystemExit('Missing exact final theorem dependency report: '+name)
    deps={x.strip() for x in m.group(1).split(',') if x.strip()}
    if deps-allowed:
        raise SystemExit('Unexpected dependencies: '+str(deps-allowed))
print('All three exact asymptotic and rigidity statements kernel-checked.')
PY
