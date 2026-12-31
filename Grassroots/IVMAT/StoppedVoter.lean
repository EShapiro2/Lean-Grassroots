/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 3, Definition (Stops, Correct with Stopped
Agents): the condition on the acts with no guard and with a voter that stopped.
1. `gives_up`: a proposer may give up such a proposal in each state in which no attempt of it has the vote yes of each
other voter, so a run can go on to one that meets the condition.
2. `attempt_gone`: in a run that meets it, an attempt of such an act by an agent that did not stop leaves the record of
each agent that did not stop.
Source: EShapiro2/IVMAT, branch revision, after bdef0c9, sections/cvgi.tex and sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Delivery

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A} {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-- A proposal of an act with no guard: its proposer may give up the act, or has an attempt of the proposal with the
vote yes of each other voter. -/
theorem gives_up (L : Live S M Δ r T) {n k a : ℕ} {p : Ag} {g : A} (h : .prop k a g ∈ r.at n p)
    (hg : S.guards g = ∅) :
    (∃ l D N, Fires S p (r.at n p) l D N ∧ l.GivesUp g ∧ .prop k a g ∈ D ∧ ∀ a', .prop k a' g ∉ N) ∨
      .recd (.att ⟨p, k, a⟩ g) ∈ r.at n p ∧ ∀ y ∈ S.voters g, y ≠ p → .recd (.yes ⟨p, k, a⟩ g y) ∈ r.at n p := by
  by_cases h1 : .recd (.att (⟨p, k, a⟩ : Att Ag) g) ∈ r.at n p
  · by_cases h2 : ∀ y ∈ S.voters g, y ≠ p → .recd (.yes ⟨p, k, a⟩ g y) ∈ r.at n p
    · exact .inr ⟨h1, h2⟩
    · push Not at h2
      obtain ⟨z, hz, hne, h3⟩ := h2
      have h4 := (r.inv L n).rec_att _ _ _ h1
      have h5 := (r.msgs L n).undecided _ _ h4.1 (h4.2.2 rfl).1 (h4.2.2 rfl).2
      exact .inl ⟨_, _, _, .giveUp (r := ⟨p, k, a⟩) rfl hg h1 h5.2.1 h hz hne h3, by simp [Rule.GivesUp], by simp, by simp⟩
  · exact .inl ⟨_, _, _, .dropGiveUp h hg h1, by simp [Rule.GivesUp], by simp, by simp⟩

/-- An attempt of an act with no guard and with a voter that stopped, by an agent that did not stop, leaves the record
of each agent that did not stop.  So such an attempt is not one by which `S` holds the act. -/
theorem attempt_gone (L : Live S M Δ r T) (hr : r.CorrectWith T) {n : ℕ} {r₁ : Att Ag} {g : A}
    (hat : (r₁, g) ∈ (r.hist n).atts) (hg : S.guards g = ∅) (hp : r₁.by_ ∉ T) (hv : ∃ v ∈ S.voters g, v ∈ T)
    {m : Ag} (hm : m ∉ T) (hmv : m ∈ S.voters g) : ∃ n' ≥ n, Gone r n' m r₁ := by
  have hd : ∃ n' ≥ n, r₁ ∈ (r.hist n').com ∨ r₁ ∈ (r.hist n').abt := by
    by_contra hno
    push Not at hno
    have und := fun n' (h : n' ≥ n) =>
      (r.msgs L n').undecided _ _ ((r.hist_mono h).1 hat) (hno n' h).1 (hno n' h).2
    obtain ⟨n', h, h'⟩ := hr.ends _ hp g hg hv n _ _ (und n le_rfl).2.2
    exact h' _ (und n' h).2.2
  obtain ⟨n', h, h'⟩ := hd
  obtain ⟨n₂, h2, h3⟩ := decided_gone L ((r.hist_mono h).1 hat) h' hmv hp hm
  exact ⟨n₂, le_trans h h2, h3⟩

end Grassroots.IVMAT
