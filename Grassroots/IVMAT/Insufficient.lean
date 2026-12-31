/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): item 2
of Theorem (Sufficient Voters).
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Complete

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

open Grassroots.Calculus (once blockStart block_cover nextChange_of_ne)

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag]

/-- "with no failing round, a run `r` of `𝒢^P` over `P` reaches a still state `u` whose value of `σ`
has the configuration `c`. … With no failing round no agent votes no, so no agent has a refusal." -/
theorem stage_reach [Finite Ag] (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    (ha : Acts S) (F : Firsts S) (M : Names S) {s : SState Ag Atom Vol} (h : S.Reach s) :
    ∃ q, Stage S q s.conf ∧ ∀ p g r y, .refused g r y ∉ q p := by
  induction h with
  | init => obtain ⟨q, h1, h2, -⟩ := stage_zero (S := S) (Vol := Vol); exact ⟨q, h1, h2⟩
  | step hr hs ih =>
    obtain ⟨q, h1, h2⟩ := ih
    have K := Known.reach wf F hr
    cases hs with
    | will => exact ⟨q, h1, h2⟩
    | unwill => exact ⟨q, h1, h2⟩
    | @act _ g hm =>
      obtain ⟨q', k1, k2, -⟩ := act_stage M wf hh ha F h1 (K.willed hm.willed) hm.ready
        fun p r y => h2 p g r y
      exact ⟨q', k1, fun p g r y hx => h2 _ _ _ _ (k2 _ _ _ _ hx)⟩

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

theorem sigma_quiet {q : PConf Ag Atom Vol A} (hd : ∀ x r g, ¬ Due q x r g) (x : Ag) :
    sigmaConf S q x = (q x).app := by
  ext a; simp [sigmaConf, hd]

/-- Theorem (Sufficient Voters), item 2: "If the voters do not suffice, then the implementation is
not correct": some run of `𝒢^P` induces a sequence that is not a run of `𝒢`.
Difference: none. -/
theorem insufficient_voters [Finite Ag] (wf : S.WF) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
    (ha : Acts S) (F : Firsts S) (M : Names S) (hs : ¬ S.Suffice) :
    ∃ r : PRun S, ¬ S.IsRun (induced r) (inducedLab r) := by
  unfold Sys.Suffice at hs
  push Not at hs
  obtain ⟨s, hr, g, hw, hc, hn⟩ := hs
  have K := (Known.reach wf F hr).willed hw
  obtain ⟨q, h, href⟩ := stage_reach wf hh ha F M hr
  have hcr : S.created g = ∅ := by
    by_contra hcr; exact hn (by rw [Sys.Ready, ← wf.creating g hcr]; exact hc)
  have hch : S.guards g = ∅ → ∃ x ∈ S.voters g, S.produce s.conf g x ≠ s.conf x := fun hu => by
    obtain ⟨x, hx, h⟩ := ha.changes g hu
    exact ⟨x, hx, h s hr (hc x hx)⟩
  generalize s.conf = c at *
  obtain ⟨p, q₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ := proposer M wf ha F h K hc
  have happ : ∀ x, (q₁ x).app = c x := by
    intro x; rw [← h.app]; ext a; exact h4 x (.app a) trivial
  have hpv := h1.voter wf
  have hj : ∀ x ∈ S.voters g, .joined ∈ q₁ x := by
    intro x hx
    rcases F.part g x _ (wf.voters_parts g hx) (hc x hx) with h9 | h9 | ⟨a, h9, -⟩
    · exact h6 x h9
    · exact h5 x (h.joined wf M ((K.guards x h9).imp id And.right))
    · exact h5 x (h.joined wf M (.inr ⟨a, h9⟩))
  obtain ⟨q', k, k1, k2, k3, k4, k5⟩ := votes_go (S := S) wf hh h3 h1 h2
    (by rw [happ]; exact ha.init_cond g p _ h2 (hc p hpv)) (fun y hy => by rw [happ]; exact hc y hy)
    (fun y hy => K.present happ hy) (fun r y hh => href _ _ _ _ ((h4 p (.refused g r y) trivial).1 hh))
    hj
  have happ' : ∀ x, (q' x).app = c x := by
    intro x
    by_cases hx : x = p
    · subst hx; rw [k3.app]; exact happ x
    · rw [k2 x hx]; exact happ x
  have hreach := (h8.trans k4).reach h.reach
  obtain ⟨r, n, e1, e2⟩ := hreach.run
  rw [← e1] at k5
  obtain ⟨r', e3, e4, e5, -⟩ := r.extend k5 e2
  have hdq : ∀ x r g', ¬ Due (yConf S q' g p ⟨p, k, 1⟩ k {y | y ∈ S.voters g ∧ y ≠ p}) x r g' := by
    rintro x r g' (hd | ⟨y, hd⟩) <;>
    · simp only [yConf] at hd
      split at hd
      · simp [wAt] at hd; exact absurd (k1 _ _ hd) id
      · split at hd
        · simp [wAt] at hd; exact absurd (k1 _ _ hd) id
        · exact absurd (k1 _ _ hd) id
  have happY : ∀ x, (yConf S q' g p ⟨p, k, 1⟩ k {y | y ∈ S.voters g ∧ y ≠ p} x).app = c x := by
    intro x
    rw [← happ' x]
    ext a
    simp only [PLoc.app, yConf, Set.mem_ofPred_eq]
    split
    · subst_vars; simp [wAt]
    · split <;> simp [wAt]
  refine ⟨r', not_run r' e4 ?_ ?_⟩
  all_goals rw [e3, e1]
  · rw [e5]
    intro e
    by_cases hu : S.guards g = ∅
    · -- "So `g` changes the local state `c_x`."
      obtain ⟨x, hx, h9⟩ := hch hu
      apply h9
      have e := congrFun (congrArg SState.conf e) x
      simp only [sigma] at e
      rw [sigma_quiet hdq, happY x] at e
      rw [← e]
      have hxp := wf.voters_parts g hx
      have M' := k1.made (S := S) g
      have hdue : ∀ r g', Due (cConf S q' g p ⟨p, k, 1⟩ ∅) x r g' ↔
          r = ⟨p, k, 1⟩ ∧ g' = g ∧ x ≠ p := by
        intro r g'
        constructor
        · rintro (hd | ⟨y, hd⟩) <;> simp only [cConf] at hd <;> split at hd
          · simp at hd; exact absurd (M' _ _ hd) id
          · split at hd
            · exact absurd ‹_› id
            · simp [wAt] at hd; exact absurd (k1 _ _ hd) id
          · rcases hd with hd | ⟨z, hz, hzp, -, hd⟩
            · exact absurd (M' _ _ hd) id
            · simp at hd; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hd; exact ⟨rfl, rfl, hzp⟩
          · split at hd
            · exact absurd ‹_› id
            · split at hd
              · simp [wAt] at hd; exact absurd (k1 _ _ hd) id
              · exact absurd (k1 _ _ hd) id
        · rintro ⟨rfl, rfl, hne⟩
          exact .inr ⟨p, by simp [cConf, hxp, hne]⟩
      have happC : (cConf S q' g p ⟨p, k, 1⟩ ∅ x).app = if x = p then S.produce c g x else c x := by
        split
        · subst_vars
          have : (cConf S q' g x ⟨x, k, 1⟩ ∅ x).app = (made S q' g x).app := by
            ext a; simp [cConf, PLoc.app]
          rw [this, made_app wf, happ']; rfl
        · rw [← happ' x]; ext a; simp [cConf, PLoc.app, *, wAt]
      unfold sigmaConf
      simp only [hdue, happC]
      split
      · simp [*]
      · ext a; simp [*, Sys.produce]
    have hpg : p ∈ S.guards g := h1.resolve_right fun h => hu h.1
    have e := congrArg SState.wills e
    have h9 : (p, S.vol g) ∈ sigmaWills S
        (yConf S q' g p ⟨p, k, 1⟩ k {y | y ∈ S.voters g ∧ y ≠ p}) := by
      refine ⟨.inl (by simp [yConf, wAt, hpg]), ?_⟩
      rintro r g' (hd | ⟨y, hd⟩)
      · simp [yConf, wAt] at hd; exact absurd (k1 _ _ hd) id
      · simp only [yConf] at hd
        split at hd
        · simp [wAt] at hd; exact absurd (k1 _ _ hd) id
        · split at hd
          · simp [wAt] at hd; exact absurd (k1 _ _ hd) id
          · exact absurd (k1 _ _ hd) id
    have h10 : (p, S.vol g) ∉ sigmaWills S (cConf S q' g p ⟨p, k, 1⟩ ∅) := by
      have M' := k1.made (S := S) g p
      rintro ⟨h11 | ⟨r, g', h11, -⟩, -⟩
      · simp [cConf] at h11; exact M' _ h11
      · simp [cConf] at h11; exact M' _ h11
    simp only [sigma] at e
    rw [e] at h10
    exact h10 h9
  · have e : (sigma S ⟨yConf S q' g p ⟨p, k, 1⟩ k {y | y ∈ S.voters g ∧ y ≠ p}, ∅⟩).conf = c := by
      funext x
      simp only [sigma]
      rw [sigma_quiet hdq, happY x]
    rw [e]; exact hn

end Grassroots.IVMAT
