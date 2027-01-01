/-
A sequence with consecutive equal elements taken once.  It serves the agent configurations of a
run, of the Grassroots Contracts Calculus, Section 3.2: "The agent configurations of a run of `𝒢`
over `P` are those of its states, in their order, with consecutive equal ones taken once."
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 05102100,
sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Sequences

namespace Grassroots.Calculus

variable {α : Type}

open Classical in
/-- The first index after `m` with an element that differs from that of `m`. -/
noncomputable def nextChange (f : ℕ → α) (m : ℕ) : Option ℕ :=
  if h : ∃ m', m < m' ∧ f m' ≠ f m then some (Nat.find h) else none

theorem nextChange_some {f : ℕ → α} {m m' : ℕ} (h : nextChange f m = some m') :
    m < m' ∧ f m' ≠ f m ∧ ∀ j, m ≤ j → j < m' → f j = f m := by
  classical
  unfold nextChange at h
  split_ifs at h with hex
  have hm' : Nat.find hex = m' := Option.some.inj h
  have hsp := Nat.find_spec hex
  rw [hm'] at hsp
  refine ⟨hsp.1, hsp.2, ?_⟩
  intro j hj hjm
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · rfl
  · by_contra hne
    have := Nat.find_min' hex ⟨hlt, hne⟩
    omega

theorem nextChange_of_ne {f : ℕ → α} {m n : ℕ} (hmn : m ≤ n)
    (heq : ∀ j, m ≤ j → j ≤ n → f j = f m) (hne : f (n + 1) ≠ f n) :
    nextChange f m = some (n + 1) := by
  classical
  have hex : ∃ m', m < m' ∧ f m' ≠ f m :=
    ⟨n + 1, by omega, by rw [← heq n hmn le_rfl]; exact hne⟩
  unfold nextChange
  simp only [hex, ↓reduceDIte]
  congr 1
  have h1 : Nat.find hex ≤ n + 1 :=
    Nat.find_min' hex ⟨by omega, by rw [← heq n hmn le_rfl]; exact hne⟩
  have hsp := Nat.find_spec hex
  by_contra hne'
  exact hsp.2 (heq _ (by omega) (by omega))

/-- The index at which block `k` of equal elements begins. -/
noncomputable def blockStart (f : ℕ → α) : ℕ → Option ℕ
  | 0 => some 0
  | k + 1 => (blockStart f k).bind (nextChange f)

/-- The sequence `f` with consecutive equal elements taken once. -/
noncomputable def once (f : ℕ → α) (k : ℕ) : Option α := (blockStart f k).map f

theorem once_zero (f : ℕ → α) : once f 0 = some (f 0) := rfl

theorem once_closed (f : ℕ → α) : Closed (once f) := by
  intro k hk
  have : blockStart f k = none := by simpa [once] using hk
  simp [once, blockStart, this]

theorem once_some {f : ℕ → α} {k : ℕ} {c : α} (h : once f k = some c) :
    ∃ m, blockStart f k = some m ∧ f m = c := by
  simpa [once] using h

theorem blockStart_succ {f : ℕ → α} {k m m' : ℕ} (h : blockStart f k = some m)
    (h' : blockStart f (k + 1) = some m') :
    m < m' ∧ f m' ≠ f m ∧ ∀ j, m ≤ j → j < m' → f j = f m := by
  apply nextChange_some
  simpa [blockStart, h] using h'

/-- The next block begins where the element changes. -/
theorem block_step {f : ℕ → α} {k m n : ℕ} (h : blockStart f k = some m) (hmn : m ≤ n)
    (heq : ∀ j, m ≤ j → j ≤ n → f j = f m) (hne : f (n + 1) ≠ f n) :
    blockStart f (k + 1) = some (n + 1) := by
  simp only [blockStart, h, Option.bind_some]
  exact nextChange_of_ne hmn heq hne

/-- Each index from the beginning of block `k₀` on is in a block from `k₀` on. -/
theorem block_cover {f : ℕ → α} {k₀ m₀ : ℕ} (h : blockStart f k₀ = some m₀) (n : ℕ)
    (hn : m₀ ≤ n) :
    ∃ k m, k₀ ≤ k ∧ blockStart f k = some m ∧ m ≤ n ∧ ∀ j, m ≤ j → j ≤ n → f j = f m := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨k₀, m₀, le_rfl, h, le_rfl, ?_⟩
    intro j hj hj'
    have : j = m₀ := by omega
    rw [this]
  | succ n hn ih =>
    obtain ⟨k, m, hk, hb, hmn, heq⟩ := ih
    by_cases hne : f (n + 1) = f n
    · refine ⟨k, m, hk, hb, by omega, ?_⟩
      intro j hj hj'
      rcases Nat.lt_or_ge j (n + 1) with hlt | hge
      · exact heq j hj (by omega)
      · have : j = n + 1 := by omega
        rw [this, hne]
        exact heq n hmn le_rfl
    · refine ⟨k + 1, n + 1, by omega, block_step hb hmn heq hne, le_rfl, ?_⟩
      intro j hj hj'
      have : j = n + 1 := by omega
      rw [this]

end Grassroots.Calculus
