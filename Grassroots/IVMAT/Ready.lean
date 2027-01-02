/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the first sentence of item 4
of Lemma (Invariants).
Source: EShapiro2/IVMAT, commit faf0462, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Runs

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {Δ : Ag → Set Atom} {r : PRun S}

/-! ## What a transition does at an agent -/

/-- The atoms of the contracts at an agent change by Decide and by Close, each with the commit. -/
theorem app_rule {n : ℕ} {q : Ag} (happ : (r.at (n + 1) q).app ≠ (r.at n q).app) :
    (∃ r₁ g, r.label n = some (.loc q (.commit r₁ g))) ∨ ∃ r₁ g, r.label n = some (.loc q (.closeCommit r₁ g)) := by
  have hex : ∃ a, ¬ (PAtom.app a ∈ r.at (n + 1) q ↔ PAtom.app a ∈ r.at n q) := by
    by_contra hno
    push Not at hno
    exact happ (Set.ext hno)
  have hloc : ∃ l D N, r.label n = some (.loc q l) ∧ Fires S q (r.at n q) l D N ∧
      ∃ a, PAtom.app a ∈ D ∨ PAtom.app a ∈ N := by
    obtain ⟨a, ha⟩ := hex
    by_cases h1 : PAtom.app a ∈ r.at n q
    · have h2 : PAtom.app a ∉ r.at (n + 1) q := fun h2 => ha ⟨fun _ => h1, fun _ => h2⟩
      rcases r.lost h1 h2 with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
      · exact absurd e (by simp)
      · exact ⟨l, D, N, hl, hf, a, .inl hD⟩
    · have h2 : PAtom.app a ∈ r.at (n + 1) q := by_contra fun h2 =>
        ha ⟨fun h => absurd h h2, fun h => absurd h h1⟩
      rcases r.gained h1 h2 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · exact ⟨l, D, N, hl, hf, a, .inr hN⟩
  obtain ⟨l, D₀, N₀, hl, hf₀, a, ha⟩ := hloc
  have hrule : (∃ r₁ g, l = .commit r₁ g) ∨ ∃ r₁ g, l = .closeCommit r₁ g := by
    cases hf₀ <;> simp [clears, toGuards, cancelHead, sendTo] at ha <;> first | (simp; done) | grind
  rcases hrule with ⟨r₁, g, rfl⟩ | ⟨r₁, g, rfl⟩
  · exact .inl ⟨r₁, g, hl⟩
  · exact .inr ⟨r₁, g, hl⟩

/-- What a transition does to the atoms of the contracts at an agent. -/
theorem app_step (wf : S.WF) (n : ℕ) (q : Ag) :
    (r.at (n + 1) q).app = (r.at n q).app ∨
    ∃ r₁ g, (r.at (n + 1) q).app = ((r.at n q).app \ S.del g q (r.at n q).app) ∪ S.add g q (r.at n q).app ∧
      ((q ∈ S.voters g ∧ Agreed (r.state n).conf q r₁ g ∧ ¬ Agreed (r.state (n + 1)).conf q r₁ g ∧
          ∀ r₂ g₂, Agreed (r.state (n + 1)).conf q r₂ g₂ → Agreed (r.state n).conf q r₂ g₂) ∨
        (q ∉ S.voters g ∧ q ∈ S.parts g)) := by
  by_cases happ : (r.at (n + 1) q).app = (r.at n q).app
  · exact .inl happ
  right
  have hrule := app_rule happ
  have I := (r.facts wf n).1
  rcases hrule with ⟨r₁, g, hl⟩ | ⟨r₁, g, hl⟩ <;> obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
  · cases hf with
    | commit h1 h2 h3 =>
      refine ⟨_, g, ?_, .inl ⟨I.asked_voter _ _ _ _ h1, ⟨_, h3⟩, fun h => ?_, fun r₂ g₂ h => ?_⟩⟩
      · ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp [clears]
      · obtain ⟨b, h⟩ := h
        rw [he, mem_upd] at h
        simp [clears] at h
      · obtain ⟨b, h⟩ := h
        rw [he, mem_upd] at h
        simp [clears] at h
        exact ⟨b, h.1⟩
  · cases hf with
    | closeVoter h1 h2 h3 h4 h5 h6 =>
      refine ⟨r₁, g, ?_, .inl ⟨h1, ⟨_, h5⟩, fun h => ?_, fun r₂ g₂ h => ?_⟩⟩
      · ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp
      · obtain ⟨b, h⟩ := h
        rw [he, mem_upd] at h
        simp at h
        exact h.2 (I.busy_line _ _ _ _ h.1).1
      · obtain ⟨b, h⟩ := h
        rw [he, mem_upd] at h
        simp at h
        exact ⟨b, h.1⟩
    | closeRecipient h1 h2 h3 =>
      refine ⟨r₁, g, ?_, .inr ⟨h2, h1⟩⟩
      ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp

/-- The atoms of the contracts at an agent are a local state in each state of a run, and the act of each attempt that
the agent agreed to is ready there. -/
theorem agreed_sound (wf : S.WF) (hΔ : S.HasDeliveries Δ) (r : PRun S) (x : Ag) (n : ℕ) : S.Sound (r.at n x).app ∧
    ∀ r₁ g, Agreed (r.state n).conf x r₁ g → S.cond g x (r.at n x).app := by
  induction n with
  | zero =>
    have h0 : r.at 0 x = ∅ := by simp [PRun.at, r.init, PState.initial]
    have h1 : (r.at 0 x).app = ∅ := by rw [h0]; rfl
    refine ⟨?_, fun r₁ g ⟨b, h⟩ => absurd (h : _ ∈ r.at 0 x) (by simp [h0])⟩
    rw [h1]
    exact ⟨wf.local_reach _ .init x, fun _ a h => absurd h id⟩
  | succ n ih =>
    obtain ⟨hso, ih⟩ := ih
    have I := (r.facts wf n).1
    -- the agreement was there, or came by the vote yes
    have back : ∀ r₁ g, Agreed (r.state (n + 1)).conf x r₁ g → Agreed (r.state n).conf x r₁ g ∨
          S.cond g x (r.at n x).app ∧ (r.at (n + 1) x).app = (r.at n x).app := by
      rintro r₁ g ⟨b, h1⟩
      by_cases h3 : .busy r₁ g b ∈ r.at n x
      · exact .inl ⟨b, h3⟩
      rcases r.gained h3 h1 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      have hlab : l = .voteYes r₁ g ∧ S.cond g x (r.at n x).app := by
        cases hf <;> simp [clears, toGuards, cancelHead, sendTo] at hN
        case voteYes _ _ h _ _ =>
          rcases hN with ⟨rfl, rfl, -⟩ | hN
          · exact ⟨rfl, h.1⟩
          · split at hN <;> cases hN
        all_goals (try split at hN) <;> simp at hN
      obtain ⟨rfl, h4⟩ := hlab
      refine .inr ⟨h4, by_contra fun h5 => ?_⟩
      rcases app_rule h5 with ⟨_, _, h6⟩ | ⟨_, _, h6⟩ <;> rw [hl] at h6 <;> simp at h6
    rcases app_step (r := r) wf n x with e | ⟨r₂, g₂, e, ⟨hv, h1, h3, h4⟩ | ⟨hv, hp⟩⟩
    · refine ⟨by rw [e]; exact hso, ?_⟩
      intro r₁ g h
      rcases back r₁ g h with h5 | ⟨h5, -⟩
      · rw [e]; exact ih _ _ h5
      · rw [e]; exact h5
    · refine ⟨by rw [e]; exact hso.put wf hv (ih _ _ h1), ?_⟩
      intro r₁ g h
      have h5 := h4 _ _ h
      have hv' := (I.agreed h5).2
      have hne : r₂ ≠ r₁ := by
        rintro rfl
        obtain rfl := I.atts_fun _ _ _ (I.agreed h1).1 (I.agreed h5).1
        exact h3 h
      refine (wf.indiff g x hv' _ _ fun a ha => ⟨g₂, (r.at n x).app, hv, I.busy_apart wf h1 h5 hne, ?_⟩).1.1
        (ih _ _ h5)
      rw [e] at ha
      simp only [Sys.changes, Set.mem_union, Set.mem_sdiff] at ha ⊢
      by_contra h7
      grind
    · have hd := hΔ.recipient_del g₂ x (r.at n x).app hp hv
      have ha := hΔ.recipient_add g₂ x (r.at n x).app hp hv
      rw [hd, Set.sdiff_empty] at e
      have hso' : S.Sound (r.at (n + 1) x).app := by
        rw [e]; exact hso.union hΔ wf (wf.add_finite _ _ _ (wf.local_finite _ hso.1)) ha
      refine ⟨hso', ?_⟩
      have hl' := hso'.1
      intro r₁ g h
      rcases back r₁ g h with h5 | ⟨h5, e'⟩
      · rw [e] at hl' ⊢; exact hΔ.keeps_union wf (I.agreed h5).2 hl' ha (ih _ _ h5)
      · rw [e']; exact h5

/-- Lemma (Invariants), the first sentence of item 4: "If `x` agreed to `e`, then the act of `e` is ready at `x` in the
local state of `x`."
Difference: none. -/
theorem agreed_ready (wf : S.WF) (hΔ : S.HasDeliveries Δ) (r : PRun S) {x : Ag} {n : ℕ} {e : Att Ag} {g : A}
    (h : Agreed (r.state n).conf x e g) : S.cond g x (r.at n x).app :=
  (agreed_sound wf hΔ r x n).2 e g h

end Grassroots.IVMAT
