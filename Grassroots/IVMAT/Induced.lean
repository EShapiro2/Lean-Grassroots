/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters):
Definition (Implementation, Correct, Complete), and the parts Correct and Liveness of the theorem
for the sequence that a run induces.
Source: EShapiro2/IVMAT, commit 1b3d719, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Liveness
import Grassroots.Calculus.Destutter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

open Grassroots.Calculus (Closed block_step once blockStart once_some once_closed blockStart_succ block_cover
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

/-- The transition of Decide with the commit changes the value of `σ`. -/
theorem commit_changes (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hs : S.Suffice) (ha : Acts S)
    {s s' : PState Ag Atom Vol A} {x : Ag} {r : Att Ag} {g : A} (h : PReach S s)
    (hst : PStep S s (.loc x (.commit r g)) s') : sigma S s' ≠ sigma S s := by
  have h3 := (safety wf hΔ hs h hst).2.2 x r g rfl
  intro e
  rw [e] at h3
  have hreach : S.Reach (sigma S s) := (safety wf hΔ hs h hst).1
  generalize sigma S s = t at h3 hreach
  have key : ∀ t', S.Step t (.act g) t' → t' ≠ t := by
    intro t' h4 e'
    cases h4 with
    | act hm =>
      by_cases hu : S.guards g = ∅
      · exact ha.changes g hu _ hreach hm.ready (congrArg SState.conf e')
      · obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.1 hu
        have := hm.willed y hy
        have e2 : {x ∈ t.wills | x.2 ≠ S.vol g} = t.wills := congrArg SState.wills e'
        rw [← e2] at this
        exact this.2 rfl
  exact key _ h3 rfl

/-- An act that `σ(r)` does not take in a suffix is not taken in a suffix of `r`. -/
theorem not_taken_of_induced (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hs : S.Suffice) (ha : Acts S)
    {g : A} {k₀ : ℕ} (h0 : induced r k₀ ≠ none)
    (h : ∀ k ≥ k₀, induced r (k + 1) ≠ none → inducedLab r k ≠ some (.act g)) :
    Ev fun n => ∀ x r₁, r.label n ≠ some (.loc x (.commit r₁ g)) := by
  obtain ⟨s, h0⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨m₀, hm, -⟩ := once_some h0
  refine ⟨m₀, fun n hn x r₁ hl => ?_⟩
  obtain ⟨k, m, hk, hb, hmn, heq⟩ := block_cover hm n hn
  have hne := commit_changes wf hΔ hs ha (r.reach n) (r.step n _ hl)
  have hb' := block_step hb hmn heq hne
  refine h k hk (by simp [induced, once, hb']) ?_
  have hex : ∃ l l', r.label n = some l ∧ InducedLabel S (r.state n).conf l l' ∧
      S.Step (sigma S (r.state n)) l' (sigma S (r.state (n + 1))) :=
    ⟨_, _, hl, .commit, (safety wf hΔ hs (r.reach n) (r.step n _ hl)).2.2 _ _ _ rfl⟩
  have h1 : inducedLab r k = some hex.choose_spec.choose := by
    simp only [inducedLab, hb']; exact dite_eq_left hex
  obtain ⟨h2, h3, -⟩ := hex.choose_spec.choose_spec
  rw [h1]
  generalize hex.choose_spec.choose = l' at h3 ⊢
  generalize hex.choose = l at h2 h3
  rw [hl] at h2
  cases h2
  cases h3
  rfl

/-- Proposition (Liveness in a Run with Stopped Agents): "The sequence `σ(r)` is a run of `𝒢` over
`P` that is correct for the acts that are free in `r`." -/
theorem liveness_in_run [Finite Ag] (L : Live S M Δ r T) (C : Contracts S Δ) :
    S.IsRun (induced r) (inducedLab r) ∧
      S.CorrectFor (induced r) (inducedLab r) {g | FreeIn r T g} := by
  refine ⟨induced_isRun L.wf L.hΔ C.suffice r, ?_⟩
  rintro ⟨g, hg, k₀, h0, h⟩
  exact live_freeIn L C hg ((suffix_of_induced (P := fun s => S.MayBeTaken s g) h0
    fun k hk => (h k hk).1).and (not_taken_of_induced L.wf L.hΔ C.suffice C.acts h0
      fun k hk => (h k hk).2))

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
  exact live_correct L C g ((suffix_of_induced (P := fun s => S.MayBeTaken s g) h0
    fun k hk => (h k hk).1).and (not_taken_of_induced L.wf L.hΔ C.suffice C.acts h0
      fun k hk => (h k hk).2))

/-! ## Strong consistency -/

/-- "Then no act has a recipient, and the voters have the empty sets as deliveries." -/
theorem strong_deliveries (wf : S.WF) (hv : ∀ g, S.voters g = S.parts g) :
    S.HasDeliveries fun _ => ∅ where
  recipient_del g m _ hm hm' := absurd (hv g ▸ hm) hm'
  recipient_add g m _ hm hm' := absurd (hv g ▸ hm) hm'
  recipient_same g m _ _ hm hm' := absurd (hv g ▸ hm) hm'
  voter_add _ _ _ _ _ _ := id
  voter_del _ _ _ _ _ _ := id
  voter_same g m _ s D hD := by simp [Set.subset_empty_iff.1 hD]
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
