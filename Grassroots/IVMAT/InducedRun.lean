/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): the run `τ(r)`, Theorem (Compilation), item 1, and Corollary (Cascade), its first part.
Source: EShapiro2/IVMAT, commit 32623e3, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.Induces
import Grassroots.IVMAT.Induced

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

open Grassroots.Calculus (Closed block_step once blockStart once_some once_closed blockStart_succ block_cover
  once_zero)

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A}

section Once
variable (f : ℕ → PState Ag Atom Vol A) (lab : ℕ → Option (PLabel Ag Vol A))

/-- The place in `f` of the value `k` of the sequence with consecutive equal values taken once; it
stays at the last. -/
noncomputable def place : ℕ → ℕ
  | 0 => 0
  | k + 1 => (blockStart f (k + 1)).getD (place k)

theorem place_eq {k m : ℕ} (h : blockStart f k = some m) : place f k = m := by
  cases k with
  | zero => simpa [blockStart, place] using h
  | succ k => simp [place, h]

theorem blockStart_closed {k : ℕ} (h : blockStart f k = none) : blockStart f (k + 1) = none := by
  have := once_closed f k (by simp [once, h])
  simpa [once] using this

noncomputable def onceLab (k : ℕ) : Option (PLabel Ag Vol A) :=
  match blockStart f (k + 1) with
  | some (m + 1) => lab m
  | _ => none

variable {f lab}

theorem onceLab_some (hm : ∀ n, Moves (S := S) (f n) (lab n) (f (n + 1))) {k m' : ℕ}
    (h : blockStart f (k + 1) = some m') : ∃ m l, m' = m + 1 ∧ blockStart f k = some (place f k) ∧
      f (place f k) = f m ∧ onceLab f lab k = some l ∧ lab m = some l ∧ PStep S (f m) l (f (m + 1)) := by
  cases h0 : blockStart f k with
  | none => rw [blockStart_closed f h0] at h; cases h
  | some m₀ =>
    obtain ⟨h1, h2, h3⟩ := blockStart_succ h0 h
    obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
    have e : f m = f m₀ := h3 m (by omega) (by omega)
    rcases hm m with ⟨-, h4⟩ | ⟨l, h4, h5⟩
    · exact absurd (h4.trans e) h2
    · exact ⟨m, l, rfl, by rw [place_eq f h0], by rw [place_eq f h0, e], by simp [onceLab, h, h4], h4, h5⟩

/-- The sequence of the values of `f`, "in their order, with consecutive equal ones taken once", is
a run of `M(𝒢)`. -/
noncomputable def onceRun (h0 : f 0 = .initial)
    (hm : ∀ n, Moves (S := S) (f n) (lab n) (f (n + 1))) : PRun S where
  state k := f (place f k)
  label := onceLab f lab
  init := h0
  step := by
    intro k l hl
    cases h : blockStart f (k + 1) with
    | none => simp [onceLab, h] at hl
    | some m' =>
      obtain ⟨m, l', rfl, -, h2, h3, -, h4⟩ := onceLab_some hm h
      rw [h3] at hl; cases hl
      rw [h2, place_eq f h]; exact h4
  stop := by
    intro k hl
    cases h : blockStart f (k + 1) with
    | none =>
      refine ⟨by simp [place, h], ?_⟩
      simp [onceLab, blockStart_closed f h]
    | some m' =>
      obtain ⟨m, l', rfl, -, -, h3, -⟩ := onceLab_some hm h
      rw [h3] at hl; cases hl

/-- The run has the values of `f`, each change of value by its label. -/
theorem onceRun_cover (h0 : f 0 = .initial)
    (hm : ∀ n, Moves (S := S) (f n) (lab n) (f (n + 1))) (N : ℕ) : ∃ m₀, ∀ n ≥ m₀, ∃ k ≥ N,
      (onceRun h0 hm).state k = f n ∧ (f (n + 1) ≠ f n → (onceRun h0 hm).label k = lab n) := by
  cases h : blockStart f N with
  | some m₀ =>
    refine ⟨m₀, fun n hn => ?_⟩
    obtain ⟨k, m, hk, hb, hmn, heq⟩ := block_cover h n hn
    refine ⟨k, hk, ?_, fun hne => ?_⟩
    · show f (place f k) = f n
      rw [place_eq f hb]; exact (heq n hmn le_rfl).symm
    · show onceLab f lab k = lab n
      simp [onceLab, block_step hb hmn heq hne]
  | none =>
    have key : ∀ N, blockStart f N = none → ∃ K, ∃ m, blockStart f K = some m ∧
        blockStart f (K + 1) = none ∧ place f N = m := by
      intro N
      induction N with
      | zero => intro h; simp [blockStart] at h
      | succ N ih =>
        intro h
        cases h' : blockStart f N with
        | none =>
          obtain ⟨K, m, h1, h2, h3⟩ := ih h'
          exact ⟨K, m, h1, h2, by simp [place, h, h3]⟩
        | some m => exact ⟨N, m, h', h, by simp [place, h, place_eq f h']⟩
    obtain ⟨K, m, h1, h2, h3⟩ := key N h
    have hall : ∀ n ≥ m, f n = f m := by
      intro n hn
      obtain ⟨k, m', hk, hb, hmn, heq⟩ := block_cover h1 n hn
      have : k = K := by
        by_contra hne
        have : ∀ j, blockStart f (K + 1 + j) = none := by
          intro j; induction j with
          | zero => exact h2
          | succ j ih => exact blockStart_closed f ih
        have := this (k - (K + 1))
        rw [show K + 1 + (k - (K + 1)) = k by omega, hb] at this
        cases this
      subst this
      rw [h1] at hb; cases hb
      exact heq n hmn le_rfl
    refine ⟨m, fun n hn => ⟨N, le_rfl, ?_, fun hne => ?_⟩⟩
    · show f (place f N) = f n
      rw [h3, hall n hn]
    · exact absurd ((hall (n + 1) (by omega)).trans (hall n hn).symm) hne

end Once

variable {P : Dispatch S}

/-- "The sequence `τ(r)` that `r` induces has the values of `τ` at the configurations of `r`, in
their order, with consecutive equal ones taken once."  Theorem (Compilation), item 1: "If `r` creates
new agents, then `τ(r)` is a run of `M(𝒢)` over `P`."
Difference: representation.  Decision 163. -/
noncomputable def CRun.induces (wf : S.WF) (M : Names S) (r : CRun P) (hn : r.CreatesNew) : PRun S :=
  onceRun (f := fun n => tau P (r.state n)) (lab := r.label) (by simp only [r.init]; exact tau_initial)
    (r.moves wf M hn)

/-- The run `τ(r)` has the values of `τ`, in their order, with consecutive equal ones taken once. -/
theorem CRun.induces_once (wf : S.WF) (M : Names S) (r : CRun P) (hn : r.CreatesNew) (k : ℕ)
    (s : PState Ag Atom Vol A) (h : once (fun n => tau P (r.state n)) k = some s) :
    (r.induces wf M hn).state k = s := by
  simp only [once, Option.map_eq_some_iff] at h
  obtain ⟨m, h, rfl⟩ := h
  show tau P (r.state (place _ k)) = _
  rw [place_eq _ h]

/-- Corollary (Cascade): "If `r` creates new agents, then `σ(τ(r))` is a run of `𝒢` over `P`." -/
theorem cascade_isRun {Δ : Ag → Set Atom} (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hs : S.Suffice) (r : CRun P) (hn : r.CreatesNew) :
    S.IsRun (induced (r.induces wf M hn)) (inducedLab (r.induces wf M hn)) :=
  induced_isRun wf hΔ hs _

end Grassroots.IVMAT
