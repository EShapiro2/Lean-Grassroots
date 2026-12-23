# Handover of Lean T1

Written by Lean T1 (the thread "Formalise the Calculus in Lean"), 2026-12-23 10:50 UTC.  Lean T1 ends here; the next thread, with the 1M context, does the next step (Udi, 2026-12-23 10:44 UTC).

## Where the work stands

- Branch `claude/project-thread-ry7m1n` of `EShapiro2/Lean-Grassroots`, commit `5a4a159` and this handover; there is no `main` yet.  The check on GitHub passed at `1935503`.
- `README.md`: the table of the statements and which are proved.  `docs/decisions.md`: 24 decisions of how the definitions are written in Lean; Udi has not yet seen them.
- Proved of the Calculus (edf61ff5), `sh scripts/check.sh` passing with 12 statements: Consent, First act, Functional predicates, Extension, Records, A guard on each side, items 1, 2 and 3 of Theorem (Grassroots), Corollary (Grassroots contracts).
- No proof failed because of the paper.

## The next step: DigitalRealisation Section 3 (3d22ca37, main.tex lines 176 to 228)

Nothing of it is written.  The plan I reached, not yet a decision of Udi's:

1. Two stages.  Stage A: Digital G is written as G, so `μ` is the identity and `𝒢^D` is `𝒢` with Digital Proxy.  Stage B: the renaming of the canonical texts, and `μ`; it carries a run of the paper's `𝒢^D` to a run of Stage A.  Show Udi this order as a decision.
2. Assumptions to record: Identity is a contract of `𝒢` with no supercontract (it declares `person`); the canonical text of Digital Proxy is of no contract of `𝒢`; `Setting.contract_values` (S1).
3. Definitions, on any `Act`, as the paper's: Digital Proxy as a `Contract` with Appoint; `appointAct p`; appoints; the reading of an act (drop the literals of proxy and proxy_of, `p` for `h(p)`); D1; D2 by a form of R1 to R4 on a head, a body, participants, guards and created agents (`Ready` is of an `Act`, and the reading of Appoint is no ground instance); `c ⊙ g`; represented; the reading of a configuration; the place; the acts of `𝒢^D` over `P^h` (Appoint of a person of `P`; an act of `𝒢` whose volition is over `P`, not the implied undertaking of Identity); the three rules with the further premise of Will; `μ` on volitions; the projection.
4. Facts of the two kinds of acts.  An act of `𝒢` over `P`: appoints nobody, its reading is itself, D2 is `Ready` in the reading of `c`, and `⊙` is `⊕` at the places.  The Appoint of `p`: D1 is "p is not represented", and then D2 and the readiness of the implied undertaking of Identity both hold (`undertakeAct_ready`).
5. Invariant of a run, for Lemma (Projection) (1): a represented person `p` has `undertake(T)` at `h(p)`; the local state of `h(p)` is empty otherwise.  W1 has that no head removes an atom of `undertake`.  Two more invariants: each willed volition is of an act of `𝒢^D` over `P^h`; the further premise of Will holds of each willed pair.
6. `μ` is one-to-one on these volitions: an act of `𝒢` with the volition of the implied undertaking of Identity with `p` is that implied undertaking.  `Step.undertaken_act` in `Activity.lean` has the argument by C4; make it a lemma of its own.
7. The theorem: the run of `𝒢` over `P` has the projected states and labels; then the correct part, as the paper's proof.  Its acts with no guard need the volition over `P`: `Act.head_agents` and `records`.
8. Then: show Udi the decisions, and ask him whether the branch is to be merged to `main`.  Then Calculus Sections 2 and 4, and VMAT.

## The cloud setup

In `CLAUDE.md`, item 8, and in the project memory, `lean-work.md`.  Lean is at `/opt/lean` only in the container of Lean T1; a new container installs it again.
