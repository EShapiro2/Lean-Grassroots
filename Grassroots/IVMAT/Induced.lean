/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters):
Definition (Implementation, Correct, Complete), and the parts Correct and Liveness of the theorem
for the sequence that a run induces.
Source: EShapiro2/IVMAT, commit f1a2b1f, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Liveness
import Grassroots.Calculus.Destutter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

open Grassroots.Calculus (Closed once blockStart once_some once_closed blockStart_succ block_cover
  once_zero)

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A}

/-- "A finite or infinite sequence of transitions of `𝒢` over `P` from the initial state of `𝒢` over
`P` is a run": the states of the run, and the labels of its transitions.
Difference: representation.  A finite sequence is `none` after its last state. -/
structure Sys.IsRun (S : Sys Ag Atom Vol A) (ρ : ℕ → Option (SState Ag Atom Vol))
    (lab : ℕ → Option (SLabel Ag Vol A)) : Prop where
  init : ρ 0 = some .initial
  closed : Closed ρ
  step : ∀ k s s', ρ k = some s → ρ (k + 1) = some s' → ∃ l, lab k = some l ∧ S.Step s l s'

/-- "A run of `𝒢` over `P` is correct for a set of acts if it has no suffix in every state of which
an act of the set may be taken and in which that act is not taken."  "The last state of a finite run
is a suffix of it."
Difference: none. -/
def Sys.CorrectFor (S : Sys Ag Atom Vol A) (ρ : ℕ → Option (SState Ag Atom Vol))
    (lab : ℕ → Option (SLabel Ag Vol A)) (Y : Set A) : Prop :=
  ¬ ∃ g ∈ Y, ∃ k₀, ρ k₀ ≠ none ∧ ∀ k ≥ k₀,
    (∀ s, ρ k = some s → S.MayBeTaken s g) ∧ (ρ (k + 1) ≠ none → lab k ≠ some (.act g))

variable [LinearOrder Ag]

/-- "The sequence `σ(r)` that `r` induces has the values of `σ` at the states of `r`, in their order,
with consecutive equal ones taken once." -/
noncomputable def induced (r : PRun S) : ℕ → Option (SState Ag Atom Vol) :=
  once fun n => sigma S (r.state n)

open Classical in
/-- "Each change of value in it is labelled by its transition of `r`." -/
noncomputable def inducedLab (r : PRun S) (k : ℕ) : Option (SLabel Ag Vol A) :=
  match blockStart (fun n => sigma S (r.state n)) (k + 1) with
  | some (n + 1) =>
    if h : ∃ l l', r.label n = some l ∧ InducedLabel S (r.state n).conf l l' ∧
        S.Step (sigma S (r.state n)) l' (sigma S (r.state (n + 1))) then some h.choose_spec.choose
    else none
  | _ => none

variable {M : Names S} {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-- Proposition (Safety): "For each run `r` of `𝒢^P` over `P`, `σ(r)` is a run of `𝒢` over `P`." -/
theorem induced_isRun (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hs : S.Suffice) (r : PRun S) :
    S.IsRun (induced r) (inducedLab r) where
  init := by
    rw [induced, once_zero, r.init]
    exact congrArg some sigma_initial
  closed := once_closed _
  step := by
    intro k s s' h h'
    obtain ⟨m, hm, rfl⟩ := once_some h
    obtain ⟨m', hm', rfl⟩ := once_some h'
    obtain ⟨h1, h2, h3⟩ := blockStart_succ hm hm'
    obtain ⟨n, rfl⟩ : ∃ n, m' = n + 1 := ⟨m' - 1, by omega⟩
    have e : sigma S (r.state n) = sigma S (r.state m) := h3 n (by omega) (by omega)
    have hex : ∃ l l', r.label n = some l ∧ InducedLabel S (r.state n).conf l l' ∧
        S.Step (sigma S (r.state n)) l' (sigma S (r.state (n + 1))) := by
      cases hl : r.label n with
      | none => exact absurd (by show sigma S (r.state (n + 1)) = _; rw [(r.stop n hl).1]; exact e) h2
      | some l =>
        rcases (safety wf hΔ hs (r.reach n) (r.step n l hl)).2.1 with h | ⟨l', h4, h5⟩
        · exact absurd (h.trans e) h2
        · exact ⟨l, l', rfl, h4, h5⟩
    refine ⟨hex.choose_spec.choose, ?_, ?_⟩
    · simp only [inducedLab, hm']; exact dite_eq_left hex
    · have := hex.choose_spec.choose_spec.2.2
      exact e ▸ this

/-- An act that may be taken in every state of a suffix of `σ(r)` may be taken in the value of each
state of a suffix of `r`. -/
theorem suffix_of_induced {k₀ : ℕ} {P : SState Ag Atom Vol → Prop} (h0 : induced r k₀ ≠ none)
    (h : ∀ k ≥ k₀, ∀ s, induced r k = some s → P s) : Ev fun n => P (sigma S (r.state n)) := by
  obtain ⟨s, h0⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨m₀, hm, rfl⟩ := once_some h0
  refine ⟨m₀, fun n hn => ?_⟩
  obtain ⟨k, m, hk, hb, hmn, heq⟩ := block_cover hm n hn
  have e := heq n hmn le_rfl
  show P (sigma S (r.state n))
  rw [show sigma S (r.state n) = sigma S (r.state m) from e]
  exact h k hk _ (by simp only [induced, once, hb, Option.map_some])

/-- An act that may be taken in the value of each state of a suffix of `r` is not taken in it. -/
theorem not_taken_of_may (L : Live S M Δ r T) (C : Contracts S Δ) {g : A}
    (h : Ev fun n => S.MayBeTaken (sigma S (r.state n)) g) :
    Ev fun n => S.MayBeTaken (sigma S (r.state n)) g ∧
      ∀ x r₁, r.label n ≠ some (.loc x (.commit r₁ g)) := by
  obtain ⟨N, h⟩ := h
  exact ⟨N, fun n hn => ⟨h n hn, fun x r₁ hl => taken_not L C hl rfl (h (n + 1) (by omega))⟩⟩

/-- Proposition (Liveness in a Run with Stopped Agents): "The sequence `σ(r)` is a run of `𝒢` over
`P` that is correct for the acts that are free in `r`." -/
theorem liveness_in_run [Finite Ag] (L : Live S M Δ r T) (C : Contracts S Δ) :
    S.IsRun (induced r) (inducedLab r) ∧
      S.CorrectFor (induced r) (inducedLab r) {g | FreeIn r T g} := by
  refine ⟨induced_isRun L.wf L.hΔ C.suffice r, ?_⟩
  rintro ⟨g, hg, k₀, h0, h⟩
  exact live_freeIn L C hg (not_taken_of_may L C
    (suffix_of_induced (P := fun s => S.MayBeTaken s g) h0 fun k hk => (h k hk).1))

/-- Corollary (Liveness with Stopped Agents): "The sequence `σ(r)` is correct for the acts that are
free of `S`." -/
theorem liveness_with_stopped [Finite Ag] (L : Live S M Δ r T) (C : Contracts S Δ) :
    S.CorrectFor (induced r) (inducedLab r) {g | FreeOf S T g} := by
  rintro ⟨g, hg, h⟩
  exact (liveness_in_run L C).2 ⟨g, FreeOf.freeIn L hg, h⟩

/-- Corollary (Liveness): "For each correct run of `𝒢^P` over `P`, the sequence that it induces is a
correct run of `𝒢` over `P`."  A run is correct if it is correct with the empty set stopped, and a
run of `𝒢` is correct if it is correct for each act. -/
theorem liveness [Finite Ag] (L : Live S M Δ r ∅) (C : Contracts S Δ) :
    S.IsRun (induced r) (inducedLab r) ∧
      S.CorrectFor (induced r) (inducedLab r) Set.univ := by
  refine ⟨(liveness_in_run L C).1, ?_⟩
  rintro ⟨g, -, k₀, h0, h⟩
  exact live_correct L C g (not_taken_of_may L C
    (suffix_of_induced (P := fun s => S.MayBeTaken s g) h0 fun k hk => (h k hk).1))

/-! ## Strong consistency -/

/-- "Then no act has a recipient, and the voters have the empty sets as deliveries." -/
theorem strong_deliveries (wf : S.WF) (hv : ∀ g, S.voters g = S.parts g) :
    S.HasDeliveries fun _ => ∅ where
  recipient_del g m hm hm' := absurd (hv g ▸ hm) hm'
  recipient_add g m hm hm' := absurd (hv g ▸ hm) hm'
  voter_add _ _ _ _ _ := id
  voter_del _ _ _ _ _ := id
  keeps g m _ s D hD h := by rw [Set.subset_empty_iff.1 hD, Set.union_empty]; exact h

/-- "The voters of `g` are its participants, so `g` is ready in `c`, by Lemma (Locality).  So the
voters suffice." -/
theorem strong_suffice (hv : ∀ g, S.voters g = S.parts g) : S.Suffice :=
  fun _ _ g _ h x hx => h x (hv g ▸ hx)

def strongTests : Tests S (fun _ => ∅) where
  atoms _ _ := ∅
  finite _ _ := Set.finite_empty
  tests g q _ s D hD h _ := by rw [Set.subset_empty_iff.1 hD, Set.union_empty] at h; exact h

/-- Corollary (Strong Consistency), the part Correct: "With each participant of each act a voter of
it", a run of `𝒢^P` over `P` induces a run of `𝒢` over `P`, and a correct run induces a correct
run. -/
theorem strong_consistency (wf : S.WF) (ha : Acts S) (hv : ∀ g, S.voters g = S.parts g) (r : PRun S) :
    S.IsRun (induced r) (inducedLab r) ∧ (Finite Ag → Names S → (∀ g x s, S.cond g x s → S.condHead g x s) →
      r.CorrectWith ∅ → S.CorrectFor (induced r) (inducedLab r) Set.univ) := by
  have hΔ := strong_deliveries wf hv
  refine ⟨induced_isRun wf hΔ (strong_suffice hv) r, fun _ M hh hr => ?_⟩
  have L : Live S M (fun _ => ∅) r ∅ := ⟨wf, hΔ, ⟨hh, fun g x _ s D hD h => by
    rw [Set.subset_empty_iff.1 hD, Set.union_empty]; exact h⟩, hr⟩
  exact (liveness L ⟨ha, ⟨strongTests⟩, strong_suffice hv⟩).2

end Grassroots.IVMAT
