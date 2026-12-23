# Handover of Lean T2

Written by Lean T2 on 2026-12-23, after its 3rd compaction.  Lean T2 stays and goes on.

## Where the work stands

The branch is `claude/project-thread-oe8w76` of `EShapiro2/Lean-Grassroots`; `main` does not exist.  `README.md` has the table of the statements, `docs/decisions.md` the decisions, 1 to 72.  `sh scripts/check.sh` passed with 46 statements at commit 1ccf364.

Done before the 3rd compaction:

- DigitalRealisation Section 3, `Grassroots/Digital/`, commit 3288fbc: Lemma (Projection) and Theorem (Digital realisation), of the paper's Digital `G`.
- Calculus Sections 3 and 5, `Grassroots/Calculus/`, each statement proved but Proposition (Volition-guarded transactions): commits 92e61fb, 283adf7, b80bc66 (`Projections.lean`), 8e6ade6 (`Wards.lean`).

Done after it, VMAT Sections 2 and 3, `Grassroots/VMAT/`, of `EShapiro2/Grassroots-atomic-transactions` at 9a2957b:

- e99e18b: `Transactions.lean` (Section 2.1), `TransitionSystems.lean` with Lemma (Extension), `TransSys.extension`.
- 14547a3: `Closure.lean`, `Volitional.lean` with `vmSys` and Lemma (Enabled Classes).
- 87c87db: `scripts/check.sh` passes a statement that depends on some of Lean's three axioms.
- 4d7df89: `Protocols.lean` with Proposition (Coalescence).
- 5ca6d26: `Interleavings.lean` (`interleaving_safe`, `interleaving_live`), `TransactionsBased.lean` with `tb_oblivious`.
- 1ccf364: `VolitionalProtocols.lean` with `vProtocol`, `volitional_containment`, `interleaving_safety`, `v_oblivious`, `guarded_oblivious`, `volitional_coalescence`.

## The next step

The Calculus's Proposition (Volition-guarded transactions), `sections/01b-contract-object.tex` line 173 and its proof in `sections/appendix-grassroots-proofs.tex`: the agent configurations of a run of `𝒢` over `P` are a safe run of `𝓕(P)`, and of a correct run a correct run.  It needs: the transaction that a ready act induces, as an `MTrans` with `S := LocalState Ag`; `R` as a `VSpec` with no if-then-else transaction; the equivalence of one volition; `S(P)`; `VPSpec` of them; the sequence of agent configurations with consecutive equal ones taken once.  Nothing of it is written.

Then VMAT Section 4, `sections/platforms.tex`, `platform-sn.tex`, `platform-coins.tex`, not yet read.

Section 4 of the Calculus, Section 2.2 and Proposition (The operations commute) wait.  Definition (Operations on well-formed contracts), `sections/01c-algebra.tex`, has a fault: the result has the implications of `G`, but its predicates are pairs with its own canonical text.  Lean T2 reported it to the coordinator on 2026-12-23 for the Calculus's owner; no answer yet.

## For Udi

- Asked, not answered: whether the branch is pushed as `main`.
- Not yet asked: the decisions of `docs/decisions.md`, 1 to 72, for his approval.
- Not yet told: with the name of the origin act in an origin, the two maps of Section 3.3 do not give the name back (decision 46).
- Not yet told: Definition (Full text) of Section 2.2 leaves open the name of the one act of several acts of one origin, the name in the new place of a lifted phrase, and which names type an inherited act.

## The cloud container

Lean 4.37.1 is at `/opt/lean` (`export PATH=/opt/lean/bin:$PATH`); Mathlib is built in `.lake`.  One file: `lake env lean <file>`, after `lake build` of what it imports.  The papers are cloned at `/home/user/gcc-grassroots-contracts-calculus` (edf61ff), `/home/user/digitalrealisation-of-grassroots-contracts` (3d22ca3) and `/home/user/grassroots-atomic-transactions` (9a2957b), the rules at `/home/user/glp`.
