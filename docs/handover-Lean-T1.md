# Handover of Lean T1

Written by Lean T1 (the thread "Formalise the Calculus in Lean"), 2026-12-23 11:20 UTC.

## Where the work stands

- Branch `claude/project-thread-ry7m1n` of `EShapiro2/Lean-Grassroots`; there is no `main` yet.
- `README.md` has the table of the statements of the papers and which are proved.
- `docs/decisions.md` has the 24 decisions of how the definitions are written in Lean.  Udi has not yet seen them.
- Proved, with `sh scripts/check.sh` passing: of the Calculus, Consent, First act, Functional predicates, Records, A guard on each side, Extension, items 1, 2 and 3 of Theorem (Grassroots), and Corollary (Grassroots contracts).
- The papers followed: Calculus `edf61ff5`, DigitalRealisation `3d22ca37`.

## The next steps, in order

1. Done: Definition (Activity) and Corollary (Grassroots contracts), in `Sequences.lean` and `Activity.lean`.
2. DigitalRealisation Section 3, in `Grassroots/DigitalRealisation/`: Definitions (Digital contracts), (Digital configurations, projection), (Digital acts), Lemma (Projection), Theorem (Digital realisation).
3. Show Udi the decisions of `docs/decisions.md`, and ask him whether the branch is to be merged to `main`.
4. Then, by the approved plan: Calculus Sections 2 and 4, VMAT.

## The cloud setup

In `CLAUDE.md`, item 8, and in the project memory, `lean-work.md`.
