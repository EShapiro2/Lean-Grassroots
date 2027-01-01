# Lean Grassroots: instructions for Claude

Read `organisation/claude.md` of `EShapiro2/GLP` first, in full; every rule there applies.  The rules are there in one copy, and this file has only what is of this repo.

1. This repo has the Lean formalisation of the Grassroots papers.  It is private, as the papers are.
2. A folder for each paper, as `Grassroots/Calculus/`, and files by the sections of the paper.
3. The paper is the source of truth.  Each file names the paper's repo, its commit and its file.  Each Lean definition and theorem quotes the paper's statement.
4. If a proof fails because of the paper, stop, and bring Udi the failing step, with the paper's sentence.  Never change a statement to make a proof pass.
5. `README.md` has the table of the statements and which are proved.  Update it in the commit that proves a statement.
6. `docs/decisions.md` is the record: each decision of how a definition of a paper is written in Lean.
7. Before each push run `sh scripts/check.sh`.  It builds the project, and fails on an incomplete proof or an added axiom.  Add each new theorem of a paper to `scripts/Axioms.lean`, or to `scripts/AxiomsPart.lean` if it needs no file of IVMAT.
8. Lean is `lean-toolchain`, and Mathlib is `lake-manifest.json`.  In a cloud container the network may refuse Mathlib's built files; then `lake build` builds the needed part of Mathlib from its sources, in about ten minutes.
9. The aim of the work (Udi, 2026-12-29 11:17 UTC): "specifically, i want your work to help simplify the math, and uncover any gaps or inconsistencies; the proofs are not an end in itself, but a means to improve the paper and its math."  So report to Udi what can be simpler in a paper, and each gap and each inconsistency, with the paper's sentence.
