#!/usr/bin/env bash
# Run only the certificates needed by the R17 candidate, not historical explorations.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 archive/R3/verify.py
python3 research/check_mu.py
python3 research/G1/check_geometry.py
python3 research/G1/cert_modular_g1.py
python3 research/G1/check_derivative.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -m zipfile -e research/g8-jensen-certificate.zip "$tmp"
python3 "$tmp/cert_modular_exact.py"
python3 "$tmp/check_jensen.py"
echo 'PASS: R17 core arithmetic certificates (not full Lean verification)'
