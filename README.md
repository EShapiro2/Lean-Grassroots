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

Source: `EShapiro2/DigitalRealisation-of-Grassroots-Contracts`, commit `3d22ca37` (2026-12-21).  Lean: `Grassroots/Digital/`.

In Lean, Digital `G` is written as `G`, with the canonical text of `G`, and `μ` is the identity on the terms (`docs/decisions.md`, 25).  The renaming of the canonical texts is not yet in Lean.

| Statement of the paper | Lean | State |
|---|---|---|
| Section 3, Definition (Digital contracts) | `Contracts.lean`: `Sphere`, `Sphere.Valid`, `proxyContract`, `digital` | defined, with Digital `G` written as `G` |
| Definition (Digital configurations, projection) | `Acts.lean`: `Represented`, `read`, `projState` | defined |
| Definition (Digital acts) | `Acts.lean`: `Appoints`, `readHead`, `readBody`, `D1`, `DReady`, `dproduce`, `signers` | defined; the transaction, with its signatures, not |
| The acts of `𝒢^D` over `P^h`, the map `μ` on volitions, the runs of `𝒢^D` over `P^h` | `Acts.lean`: `IsAppointOf`, `DAct`, `bar`, `mu`, `DStep`, `DRun`, `DRun.Correct` | defined |
| Lemma (Projection) (1) | `Sphere.projection_represented` | proved |
| Lemma (Projection) (2) | `Sphere.projection_ready` | proved |
| Theorem (Digital realisation) | `Sphere.DRun.projection`, `Sphere.digital_realisation` | proved, with Digital `G` written as `G` |
