#!/bin/sh
# Builds the project, and fails if a proof is incomplete or uses an axiom other than Lean's
# three: propext, Classical.choice and Quot.sound.  First it runs the tests of the scripts in scripts/compare.
set -e
cd "$(dirname "$0")/.."
python3 -I scripts/compare/test_assumptions.py
python3 -I scripts/compare/lost.py --test
lake build Grassroots
if grep -rnE '\b(sorry|admit)\b|^[[:space:]]*(axiom|unsafe)\b' Grassroots Grassroots.lean; then
  echo "FAILED: an incomplete proof or an added axiom"; exit 1
fi
lake env lean scripts/Axioms.lean > scripts/axioms.out 2>&1 || { cat scripts/axioms.out; exit 1; }
if grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" scripts/axioms.out | grep -v "does not depend on any axioms$" | grep .; then
  echo "FAILED: a statement depends on another axiom"; exit 1
fi
echo "OK: $(wc -l < scripts/axioms.out) statements checked"
