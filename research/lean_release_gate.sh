#!/usr/bin/env bash
# The publication gate is intentionally separate from research CI.
# It succeeds only when the exact unconditional statement is available.
set -euo pipefail
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
cat > "$tmp" <<'LEAN'
import Goldberg
example : Goldberg.A₂ = Goldberg.μ := Goldberg.goldberg_final
#print axioms Goldberg.goldberg_final
LEAN
lake env lean "$tmp" | tee /tmp/goldberg-release-axioms.txt
if grep -q 'sorryAx' /tmp/goldberg-release-axioms.txt; then exit 1; fi
# Standard Lean axioms only. No custom external mathematical premises.
python3 - <<'PY'
import re
s=open('/tmp/goldberg-release-axioms.txt').read()
m=re.search(r'depends on axioms:\s*\[([^\]]*)\]',s)
if not m: raise SystemExit('Missing dependency audit')
deps={x.strip() for x in m.group(1).split(',') if x.strip()}
assert deps <= {'propext','Classical.choice','Quot.sound'},deps
PY
