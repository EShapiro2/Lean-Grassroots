# Handover of Lean T2

Written by Lean T2 on 2026-12-23, on emerging from its 1st compaction, and again from its 2nd and its 3rd.  Lean T2 stays and goes on.

## Where the work stands

The branch is `claude/project-thread-oe8w76` of `EShapiro2/Lean-Grassroots`; `main` does not exist.  It has the work of Lean T1 (`docs/handover-Lean-T1.md`, commit 3183869).

Done, commit 56161d3: DigitalRealisation Section 3, in `Grassroots/Digital/`.

- `Contracts.lean`: the sphere, Digital Proxy, Appoint, `𝒢^D`, what Section 3 assumes (`Sphere.Valid`).
- `Acts.lean`: the reading, D1, D2, ready, the result, Appoint of `p`, the corresponding act, `μ` on volitions, runs of `𝒢^D` over `P^h`.
- `Facts.lean`, `Appoint.lean`: the facts of an act of `𝒢` and of an Appoint.
- `Projection.lean`: Lemma (Projection), `projection_represented` and `projection_ready`.
- `Realisation.lean`: Theorem (Digital realisation), `digital_realisation`.

These are of any set of contracts `𝒢'` (decision 25).

Done after it: the theorem of the paper's Digital `G`, with the map `μ` on the terms (decisions 38 to 43).

- `Retext.lean`: a map of the canonical texts on terms, atoms, implications and contracts.
- `RetextSemantics.lean`: the world `W.pull e`; `Run.retext`, `Run.retext_correct`.
- `RetextSetting.lean`: `Setting.pull`, the contracts Digital `G` are a set of contracts as `𝒢` is.
- `DigitalG.lean`: `digitalOf`, `digitalSet`, `digitalWorld`, `Sphere.ValidOf`, and `projection_represented_mu`, `projection_ready_mu`, `digital_realisation_mu`.

That is commit 3288fbc.

Done after it, of the Calculus, in `Grassroots/Calculus/`:

- Commit 92e61fb, Sections 2.1 and 3.3 (decisions 44 to 49): `Language.lean`, `Realising.lean`, with `eps_lam`, `lam_eps`, `equivalent_iff`.
- Commit 283adf7 (decisions 50 to 52): `Persons.lean`, `Anonymity.lean`, `OneKind.lean`, with Observation (Persons), Observation (Participants are persons), Proposition (No privileged agent).

- Commit b80bc66 (decisions 53, 54): `Projections.lean`, with Proposition (Runs and activities), `runs_and_activities`.
- Commit 8e6ade6 (decisions 55, 56): `Wards.lean`, with Proposition (Wards), `wards`.

`sh scripts/check.sh` passed with 30 statements.  `README.md` has the table.

## The next step

VMAT Sections 2 and 3, of `EShapiro2/Grassroots-atomic-transactions` at 9a2957b, in a new folder `Grassroots/VMAT/`; nothing of it is written.  Its `sections/transition-systems.tex` and `sections/grassroots-protocols.tex` are read; `sections/appendix-proofs.tex` has the proofs.  Then the Calculus's Proposition (Volition-guarded transactions), and VMAT Section 4.

Section 4 of the Calculus, Section 2.2 and Proposition (The operations commute) wait.  Definition (Operations on well-formed contracts), `sections/01c-algebra.tex`, has a fault: the result has the implications of `G`, but its predicates are pairs with its own canonical text.  Lean T2 reported it to the coordinator on 2026-12-23 for the Calculus's owner; no answer yet.

## For Udi

- Asked, not answered: whether the branch is pushed as `main`.
- Not yet asked: the decisions of `docs/decisions.md`, 1 to 56, for his approval.
- Not yet told: with the name of the origin act in an origin, the two maps of Section 3.3 do not give the name back (decision 46).
- Not yet told: Definition (Full text) of Section 2.2 leaves open the name of the one act of several acts of one origin, the name in the new place of a lifted phrase, and which names type an inherited act.
- Not yet told by Lean T2: the fault of Section 4, above, with the place of the lifted argument, union's record of how a contract was made, and Nimrod's comment inside the definition.

## The cloud container

Lean 4.37.1 is at `/opt/lean` (`export PATH=/opt/lean/bin:$PATH`); Mathlib is built in `.lake`.  One file: `lake env lean <file>`, after `lake build` of what it imports.  The papers are cloned at `/home/user/gcc-grassroots-contracts-calculus` (edf61ff) and `/home/user/digitalrealisation-of-grassroots-contracts` (3d22ca3) and `/home/user/grassroots-atomic-transactions` (9a2957b), the rules at `/home/user/glp`.
