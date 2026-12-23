# Handover of Lean T1

Written by Lean T1 (the thread "Formalise the Calculus in Lean"), 2026-12-23 11:20 UTC.

## Where the work stands

- Branch `claude/project-thread-ry7m1n` of `EShapiro2/Lean-Grassroots`; there is no `main` yet.
- `README.md` has the table of the statements of the papers and which are proved.
- `docs/decisions.md` has the 18 decisions of how the definitions are written in Lean.  Udi has not yet seen them.
- Proved, with `sh scripts/check.sh` passing: of the Calculus, Consent, First act, Functional predicates, Records, A guard on each side, Extension, and items 1, 2 and 3 of Theorem (Grassroots).
- The papers followed: Calculus `edf61ff5`, DigitalRealisation `3d22ca37`.

## The next steps, in order

1. Calculus, Definition (Activity) and Corollary (Grassroots contracts), in `Grassroots/Calculus/Activity.lean`.  The plan of the proof:
   - A sequence of acts is `ℕ → Option (Act TS Ag)`.  The projection of a run on `G` is by a count of the kept acts before each transition.
   - Bullet 1 of grassroots: from the run with no transition, `reach_undertake_all` for each person of `P`, then `extension`.  It needs a lemma: a person who has undertaken `G` was a participant of an act of `G`.
   - Bullet 2: from an interleaving of the two activities build an `Interleaving` of the two runs whose projection it is.  One transition at a time; the run that the interleaving of the activities names moves when its next act is kept; a transition that is not kept moves freely; even steps prefer the first run and odd steps the second, for fairness.  Then `grassroots_item1`.
   - Bullet 3: cut the interleaved run after its last kept act, apply `grassroots_item2`, and project.
2. DigitalRealisation Section 3, in `Grassroots/DigitalRealisation/`: Definitions (Digital contracts), (Digital configurations, projection), (Digital acts), Lemma (Projection), Theorem (Digital realisation).
3. Show Udi the decisions of `docs/decisions.md`, and ask him whether the branch is to be merged to `main`.
4. Then, by the approved plan: Calculus Sections 2 and 4, VMAT.

## The cloud setup

In `CLAUDE.md`, item 8, and in the project memory, `lean-work.md`.
