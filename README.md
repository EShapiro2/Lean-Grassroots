# Lean Grassroots

The Lean 4 formalisation of the Grassroots papers.  `CLAUDE.md` has the rules of this repo, and `docs/decisions.md` how each definition is written in Lean.

Check: `sh scripts/check.sh`.

## Grassroots Contracts Calculus

Source: `EShapiro2/GCC-Grassroots-Contracts-Calculus`, commit `edf61ff5` (2026-12-22).  Lean: `Grassroots/Calculus/`.

| Statement of the paper | Lean | State |
|---|---|---|
| Section 3.1, Definition (Syntax) | `Terms.lean`, `Syntax.lean` | defined |
| Section 3.2, Definition (Operational semantics) | `Semantics.lean` | defined |
| Observation (Consent) | `consent` | proved |
| Observation (First act) | `first_act` | proved |
| Lemma (Functional predicates) | `MayBeTaken.produce_isLocalState`, `Run.isOver` | proved |
| Observation (Persons) | | not yet |
| Proposition (Volition-guarded transactions) | | not yet; needs VMAT |
| Section 3.3, Definitions (Implication of an act), (The two maps), Proposition (A contract and its implications) | | not yet; needs Section 2 |
| Section 5, interleaving | `Interleaving`, `Interleaving.run` | defined |
| Section 1, a grassroots contract | `Contract.Grassroots` | defined |
| Definition (Activity) | `Run.speechActs`, `projection`, `IsActivity`, `Participant`, `Interact`, `Run.activityOf` | defined |
| Observation (Local state) | `Step.conf_eq` | proved, as a fact of one transition |
| Proposition (Runs and activities) | | not yet |
| Lemma (Extension) | `extension` | proved |
| Lemma (Records) | `records` | proved |
| Lemma (A guard on each side) | `sides` | proved |
| Theorem (Grassroots), item 1 | `grassroots_item1` | proved |
| Theorem (Grassroots), item 2 | `grassroots_item2` | proved |
| Theorem (Grassroots), item 3 | `grassroots_item3` | proved |
| Corollary (Grassroots contracts) | `grassroots_contracts` | proved |
| Observation (Participants are persons) | | not yet |
| Proposition (Wards) | | not yet |
| Proposition (No privileged agent) | | not yet |

## Digital Realisation of Grassroots Contracts

Source: `EShapiro2/DigitalRealisation-of-Grassroots-Contracts`, commit `3d22ca37` (2026-12-21).

| Statement of the paper | Lean | State |
|---|---|---|
| Section 3, Definitions (Digital contracts), (Digital configurations, projection), (Digital acts) | | not yet |
| Lemma (Projection) | | not yet |
| Theorem (Digital realisation) | | not yet |
