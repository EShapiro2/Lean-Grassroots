# The word of Lean on the revision of GLP, TGLP and IGLP

Lean T3, 2026-12-30.  It follows `docs/check-of-the-revision-2026-12-30.md`, whose twelve items are in at these commits.

| Paper | Commit | Word |
|---|---|---|
| GLP | GLP-ICLP-2026 477748a | Confirmed. |
| IGLP | CGLP f0beb6e | Confirmed. |
| TGLP | Moded-Types 06f16ff | Not yet: two places need a correction, below.  The rest is right. |

The proposed text of the five questions that wait for Udi is checked as mathematics, and is not taken as approved.

## Two corrections of TGLP

Both follow from my item 8, one condition for a variable pair.  I missed these two places when I proposed it.

1. `full/typed-constant-readers.tex`, Type checking of guards.  "Let S be the type of the occurrence and T the type declared for the position it occupies in the guard."  By the new Definition Type Assignment the type of a head writer is an output type, and the type that a guard declares is an input type, so S and T have no path in common.
Correction: "Let S be the type of the head writer X, and T? the type declared for the position of X? in the guard."  And, in the next sentence, "and X has that meet as its type in the whole clause" in place of "and the variable has that meet as its type in the whole clause, its head included, where condition 3 of Definition Well-Typed Clause is applied to it".
2. `appendix-implementation-notes.tex`, the paragraph on Definition Instantiation.  "in the body (3(b)) or in the head (3(a))".  Condition 3 has no cases now.
Correction: "in the body or in the head".

## What is checked in Lean

The Lean text is `Grassroots/GLP/` of this repo, on the branch `claude/project-thread-d0aytd`.  It has the Reduce of these commits, and clauses with no guards.

| Statement | Lean |
|---|---|
| GLP, SO Preservation | `Original.lean`, `original_so_preservation` |
| GLP, cGLP Computation is Deduction | `Original.lean`, `original_computation_is_deduction`, `original_solution` |
| GLP, Monotonicity | `Deduction.lean`, `monotonicity`: matching with a clause succeeds after readers are assigned |
| GLP, maGLP SO Preservation | `OriginalMaGLP.lean`, `original_maglp_so_preservation` |
| GLP, maGLP Computation is Deduction | `OriginalMaGLP.lean`, `original_maglp_deduction`, `original_maglp_solution` |
| TGLP, Soundness of Well-Typing, with subtyping | `Original.lean`, `original_soundness_subtyping`, with condition 4, for a subtyping relation with the properties that Transfer uses |
| IGLP, τ is Correct, the image of a run | `OriginalDGLP.lean`, `original_dglp_image` |

## What is checked by hand

- GLP: guards, with SO Preservation with Guards and the list of guards in Monotonicity; the theorem that maGLP is grassroots, and its corollary for the social graph.
- TGLP: the proof of Theorem Soundness as the paper has it; that Definitions Simple Prefix, Prefix Acceptance and Subtyping give the properties of the relation in Lean.
- IGLP: the liveness of dGLP; Bounded Tail Reduction; the lemmas Both Ends, Images, Delivery and π is Correct, and so Theorem madGLP Correctly Implements maGLP; that madGLP is grassroots.

## What is checked by runs

IGLP, madGLP against maGLP by the mapping π, with the program of GLP T24: on 2026-12-30 5,000 random runs, and 4,000 of the case of the index rule, `docs/check-of-the-revision-2026-12-30/alias.py`.  The runs of 2026-12-29 are in `docs/check-with-the-join-2026-12-29.md`.
A run is evidence, and not a proof.
