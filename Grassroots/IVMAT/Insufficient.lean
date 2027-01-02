/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): item 2
of Theorem (Sufficient Voters).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Complete

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

open Grassroots.Calculus (once blockStart block_cover nextChange_of_ne)

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {Δ : Ag → Set Atom}

/-- "We order the ground terms, and write an act with a set of its guards as the first of its terms with these guards": each
term has a first one of the same act, with the same guards.
Difference: representation.  Decision 235. -/
def Terms (S : Sys Ag Atom Vol A) : Prop :=
  ∀ g, ∃ g', S.firstTerm g' ∧ S.parts g' = S.parts g ∧ S.guards g' = S.guards g ∧ S.voters g' = S.voters g ∧
    S.vol g' = S.vol g ∧ S.cond g' = S.cond g ∧ S.add g' = S.add g ∧ S.del g' = S.del g

/-- The round of an act that is ready at each voter, from a quiet state. -/
theorem act_round [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (F : Firsts S) {u : PState Ag Atom Vol A}
    {c : Ag → Set Atom} {g : A} (h : Stage S u c) (hg : S.firstTerm g) (W : Willed S c g) (hr : S.AtVoters c g) :
    Commits S c g ∧ ∃ t, Stage S t (S.produce c g) := by
  by_cases hu : S.guards g = ∅
  · obtain ⟨L, t, -, k2, -⟩ := free_round wf M hΔ hh ha F h W.undertook hu
    obtain ⟨-, -, k3, k4⟩ := k2.resolve_left fun k => k.2.2 hg hr
    exact ⟨k3, t, k4⟩
  · obtain ⟨L, t, -, -, k3, k4⟩ := guarded_round wf M hΔ hh ha F h hu hg W hr
    exact ⟨k3, t, k4⟩

/-- "a run `r` of `M(𝒢)` over `P` reaches a quiet state `u` whose value of `σ` has the configuration `c`.  It has the
round of each act that `ρ` takes." -/
theorem stage_reach [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (F : Firsts S) (T : Terms S)
    {s : SState Ag Atom Vol} (h : S.Reach s) : ∃ u, Stage S u s.conf := by
  induction h with
  | init => obtain ⟨-, u, -, -, h⟩ := stage_zero (S := S) (Vol := Vol); exact ⟨u, h⟩
  | step hr hs ih =>
    obtain ⟨u, h⟩ := ih
    have K := Known.reach wf F hr
    cases hs with
    | will => exact ⟨u, h⟩
    | unwill => exact ⟨u, h⟩
    | @act _ g hm =>
      obtain ⟨g', h1, h2, h3, h4, h5, h6, h7, h8⟩ := T g
      have e : ∀ c, S.produce c g' = S.produce c g := fun c => by unfold Sys.produce; rw [h7, h8]
      have := (act_round wf M hΔ hh ha F h h1 (K.willed (g := g') (by rw [h3, h5]; exact hm.willed))
        (by rw [Sys.AtVoters, h4, h6]; exact fun m hv => hm.ready m (wf.voters_parts g hv))).2
      rw [e] at this; exact this

theorem Sys.Step.ready {s t : SState Ag Atom Vol} {g : A} (h : S.Step s (.act g) t) :
    S.Ready s.conf g := by
  cases h with
  | act hm => exact hm.ready

/-- If a transition of a run changes the value of `σ` by Decide with the commit of an act that is
not ready in that value, then the sequence that the run induces is not a run of `𝒢`. -/
theorem not_run (r : PRun S) {n : ℕ} {x : Ag} {r₁ : Att Ag} {g : A}
    (hl : r.label n = some (.loc x (.commit r₁ g)))
    (hne : sigma S (r.state (n + 1)) ≠ sigma S (r.state n))
    (hr : ¬ S.Ready (sigma S (r.state n)).conf g) : ¬ S.IsRun (induced r) (inducedLab r) := by
  intro h
  obtain ⟨k, m, -, h1, h2, h3⟩ := block_cover (f := fun n => sigma S (r.state n)) (k₀ := 0) rfl n
    (Nat.zero_le n)
  have h4 : blockStart (fun n => sigma S (r.state n)) (k + 1) = some (n + 1) := by
    simp only [blockStart, h1, Option.bind_some]
    exact nextChange_of_ne h2 h3 hne
  obtain ⟨l, h5, -⟩ := h.step k (sigma S (r.state m)) (sigma S (r.state (n + 1)))
    (by simp [induced, once, h1]) (by simp [induced, once, h4])
  simp only [inducedLab, h4] at h5
  split at h5
  · rename_i hex
    obtain ⟨h6, h7, h8⟩ := hex.choose_spec.choose_spec
    have key : ∀ l₀ l', some (.loc x (.commit r₁ g)) = some l₀ →
        InducedLabel S (r.state n).conf l₀ l' →
        S.Step (sigma S (r.state n)) l' (sigma S (r.state (n + 1))) → False := by
      rintro l₀ l' e h7 h8
      cases e; cases h7
      exact hr h8.ready
    exact key _ _ (hl.symm.trans h6) h7 h8
  · exact absurd h5 (by simp)

/-- Theorem (Sufficient Voters), item 2: "If the voters do not suffice, then the implementation is
not correct": some run of `M(𝒢)` induces a sequence that is not a run of `𝒢`.
Difference: none. -/
theorem insufficient_voters [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (F : Firsts S) (T : Terms S) (hs : ¬ S.Suffice) :
    ∃ r : PRun S, ¬ S.IsRun (induced r) (inducedLab r) := by
  unfold Sys.Suffice at hs
  push Not at hs
  obtain ⟨s, hr, g₀, hw, hc, hn⟩ := hs
  obtain ⟨g, h1, h2, h3, h4, h5, h6, h7, h8⟩ := T g₀
  rw [← h3, ← h5] at hw
  rw [← h4, ← h6] at hc
  rw [Sys.Ready, ← h2, ← h6] at hn
  obtain ⟨u, h⟩ := stage_reach wf M hΔ hh ha F T hr
  obtain ⟨a, b, x, e, k1, k2, k3⟩ := (act_round wf M hΔ hh ha F h h1 ((Known.reach wf F hr).willed hw) hc).1
  obtain ⟨r, n, rfl, e2, -⟩ := k1.run
  obtain ⟨r', e3, -, e4, e5, -⟩ := r.extend k2 e2
  have e3 := e3 n le_rfl
  obtain ⟨q1, -, q2⟩ := ((k1.good wf hΔ).step wf hΔ k2).2.2 _ _ _ rfl
  refine ⟨r', not_run r' e4 ?_ ?_⟩
  · rw [e3, e5, q2]
    intro e
    by_cases hu : S.guards g = ∅
    · -- "So `g` changes the local state `c_x`."
      obtain ⟨x, hx, h9⟩ := ha.changes g hu
      refine h9 s hr (hc x hx) ?_
      have e := congrFun (congrArg SState.conf e) x
      rw [k3] at e; exact e
    · -- "Before Decide `y` is willing `i` …, so the value of `σ` has the pair `(y, i)`.  After it …"
      obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.1 hu
      have h9 := q1 y hy
      rw [← e] at h9
      exact h9.2 rfl
  · rw [e3, k3]; exact hn

end Grassroots.IVMAT
