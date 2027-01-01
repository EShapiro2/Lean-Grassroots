#!/bin/sh
# Builds the project, and fails if a proof is incomplete or uses an axiom other than Lean's
# three: propext, Classical.choice and Quot.sound.  With the argument `part` it does this for the part of the project
# that needs no file of IVMAT (GrassrootsPart.lean, AxiomsPart.lean).  First it runs the tests of the scripts in scripts/compare.
set -e
cd "$(dirname "$0")/.."
python3 -I scripts/compare/test_assumptions.py
python3 -I scripts/compare/lost.py --test
if [ "$1" = part ]; then root=GrassrootsPart; lists=AxiomsPart; else root=Grassroots; lists="AxiomsPart Axioms"; fi
lake build $root GrassrootsPart
if grep -rnE '\b(sorry|admit)\b|^[[:space:]]*(axiom|unsafe)\b' Grassroots Grassroots.lean GrassrootsPart.lean; then
  echo "FAILED: an incomplete proof or an added axiom"; exit 1
fi
: > scripts/axioms.out
for l in $lists; do
  lake env lean scripts/$l.lean >> scripts/axioms.out 2>&1 || { grep -A3 error scripts/axioms.out; exit 1; }
done
if grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" scripts/axioms.out | grep -v "does not depend on any axioms$" | grep .; then
  echo "FAILED: a statement depends on another axiom"; exit 1
fi
echo "OK: $(grep -c "^'" scripts/axioms.out) statements checked"
