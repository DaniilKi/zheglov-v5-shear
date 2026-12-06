#!/usr/bin/env bash
# Runs the exact checks of the note on Zheglov's shear one at a time (about 1 minute). Needs Python 3, sympy, python-flint.
# Usage: bash checks/run_all.sh   (the earlier check_scalar.py of this repository is in the repository root)
cd "$(dirname "$0")"
rc=0
for f in c02_lean_model c02_boundary c02_boundary_exhaustive c02_residue_extension c02_normal_order c02_zheglov_ABC c02_residue_proof_steps c02_residue_tame; do
  echo "== $f"; timeout 900 python -X utf8 $f.py | tail -n 3; [ ${PIPESTATUS[0]} -eq 0 ] || { echo "FAILED $f"; rc=1; }
done
exit $rc
