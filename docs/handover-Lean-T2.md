# Handover of Lean T2

Written by Lean T2 on 2026-12-23, on emerging from its 1st compaction.  Lean T2 stays and goes on.

## Where the work stands

The branch is `claude/project-thread-oe8w76` of `EShapiro2/Lean-Grassroots`; `main` does not exist.  It has the work of Lean T1 (`docs/handover-Lean-T1.md`, commit 3183869).

Done, commit 56161d3: DigitalRealisation Section 3, in `Grassroots/Digital/`.

- `Contracts.lean`: the sphere, Digital Proxy, Appoint, `𝒢^D`, what Section 3 assumes (`Sphere.Valid`).
- `Acts.lean`: the reading, D1, D2, ready, the result, Appoint of `p`, the corresponding act, `μ` on volitions, runs of `𝒢^D` over `P^h`.
- `Facts.lean`, `Appoint.lean`: the facts of an act of `𝒢` and of an Appoint.
- `Projection.lean`: Lemma (Projection), `projection_represented` and `projection_ready`.
- `Realisation.lean`: Theorem (Digital realisation), `digital_realisation`.

These are proved with Digital `G` written as `G`, so with `μ` the identity on the terms (decision 25).  `sh scripts/check.sh` passed with 15 statements.

Done with this handover: `Const.text`, the canonical text as a constant of a kind of its own (decision 38), in `Calculus/Terms.lean`, `Syntax.lean`, `Meeting.lean` and `Digital/Facts.lean`.

## The next step

The renaming of the canonical texts, so that the Lean theorem is of the paper's Digital `G`.

1. `Grassroots/Calculus/Retext.lean`, begun and not yet committed: a map `f` of the canonical texts on constants, terms, predicates, atoms, literals, implications, and contracts (with a map `ν` of the names of contracts).  Three proofs in it fail yet: `Lit.retext_cancel`, `impliedUndertaking_retext`, `withUndertakings_retext`.
2. Then, of a permutation `e` of the strings: the world `W.pull e` (its types and its computable predicates read through `e`), acts, and that `sig`, truth, `produce`, ready, steps, runs and correct runs go from `(W.pull e, 𝒢*)` to `(W, 𝒢)`, `𝒢` the image of `𝒢*`.
3. Then that `Setting` goes from `(W, 𝒢)` to `(W.pull e, 𝒢*)`, so that the theorem assumes only what the paper assumes of `𝒢`.
4. Then the theorem of the paper's Digital `G`: `digital_realisation` of `(W*, 𝒢*)`, and the renaming back.  Record the decisions (the map `μ` as a permutation of the strings, the map of names), add the theorem to `scripts/Axioms.lean`, change the table of `README.md` and decision 25.

After it, by the plan Udi approved: Calculus Sections 2 and 4, VMAT Sections 2 and 3 with the Proposition on volition-guarded transactions, VMAT Section 4.

## For Udi, not yet asked

- The decisions of `docs/decisions.md`, 1 to 38, for his approval.
- Whether the branch is merged to `main`.

## The cloud container

Lean 4.37.1 is at `/opt/lean` (`export PATH=/opt/lean/bin:$PATH`); Mathlib is built in `.lake`.  One file: `lake env lean <file>`, after `lake build` of what it imports.  The papers are cloned at `/home/user/gcc-grassroots-contracts-calculus` (edf61ff) and `/home/user/digitalrealisation-of-grassroots-contracts` (3d22ca3), the rules at `/home/user/glp`.
