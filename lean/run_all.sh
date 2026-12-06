#!/usr/bin/env bash
# Compiles the three Lean files one at a time. Needs Lean 4 (leanprover/lean4:v4.35.0-rc3) and a Mathlib project:
# run from inside the Mathlib project, or set up `lake env` so that `lean` finds Mathlib.
# Usage: bash lean/run_all.sh   (from the repository root). Writes nothing; compare with the shipped lean/*.out.
cd "$(dirname "$0")/.."
for f in ShearScalar WeylShear ResidueTrace; do
  echo "== $f"; lake env lean lean/$f.lean 2>&1 | grep -E "axioms|error|sorry"
done
