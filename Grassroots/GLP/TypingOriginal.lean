/-
TGLP, Theorem (Soundness of Well-Typing), with subtyping, of the Reduce of the paper, for clauses
without guards.
Source: EShapiro2/Moded-Types, branch revision, commit 10f9cf6, sections/glp-semantics.tex.
-/
import Grassroots.GLP.Original
import Grassroots.GLP.TypingSub

namespace Grassroots.GLP

variable {S : Type} {D : TypeSys S}

theorem Lo.rw {procs : String → Option S} {G₀ : List Term} {c : Config} {live : Asg}
    {Δ : Var → S} (i : InvL c live) (s : St D procs G₀ c live Δ) {t u : Term} (a : Rw c.sub t u)
    {d : S} (h : Lo D (Out D c.sub live Δ) d t) : Lo D (Out D c.sub live Δ) d u := by
  induction a generalizing d with
  | refl => exact h
  | @var n T _ hm _ ih =>
    have e : look c.sub (Var.r n).name = some T := look_of_mem hm (i.once _)
    rcases h with h | h
    · exact ih (s.value_out i e h)
    · exact ih (s.value_out i e h).of_dual
  | fn f _ ih => obtain ⟨e, he, ha⟩ := h; exact ⟨e, he, ih ha⟩
  | pair _ _ i₁ i₂ => obtain ⟨e₁, e₂, he, h₁, h₂⟩ := h; exact ⟨e₁, e₂, he, i₁ h₁, i₂ h₂⟩

/-- Corollary (Extension to Subtyping) of Theorem (Soundness of Well-Typing), of the rule of the
paper, with the conditions of `soundness_subtyping`.
Difference: narrowing, by the condition on mode inversions.  Decisions 132 and 133. -/
theorem original_soundness_subtyping {comp : Bool} {procs : String → Option S} {P : List Clause}
    (hP : ∀ C ∈ P, ClauseT D True procs C) (hS : ∀ C ∈ P, C.SO) {G₀ : List Term}
    (so : GoalSO G₀) {Γ₀ : Nat → S} (h₀ : ∀ t ∈ G₀, GoalT D True procs Γ₀ t) {c : Config}
    (r : OReach comp P G₀ G₀ c) (n : Nat) :
    ∀ t ∈ G₀, ∃ p a d, t.binds (Asg.full c.sub) n = .fn p a ∧ procs p = some d ∧ Conf D d a := by
  obtain ⟨σ, r, B⟩ := r.marked hS so
  obtain ⟨live, Δ, i, s⟩ := r.proper.states hP hS so h₀
  have one : ∀ (t : Term) (d : S), Lo D (Out D σ live Δ) d t →
      Lo D (Out D σ live Δ) d (t.bind c.sub.full) := by
    intro t
    induction t with
    | var v =>
      intro d h
      simp only [Term.bind, Asg.full]
      rcases B.unf.look v.name with ⟨_, e⟩ | ⟨T, U, e₁, e₂, a⟩
      · rw [e]; exact h
      · rw [e₂]
        refine Lo.rw i s a ?_
        rcases h with h | h
        · exact s.value_out i e₁ h
        · exact (s.value_out i e₁ h).of_dual
    | nil => intro d h; exact h
    | fn f a ih => rintro d ⟨e, he, ha⟩; exact ⟨e, he, ih _ ha⟩
    | pair t u i₁ i₂ => rintro d ⟨e₁, e₂, he, h₁, h₂⟩; exact ⟨e₁, e₂, he, i₁ _ h₁, i₂ _ h₂⟩
  intro t ht
  obtain ⟨p, a, d, rfl, hp, h⟩ := s.start t ht
  suffices ∀ n, ∃ a', (Term.fn p a).binds (Asg.full c.sub) n = .fn p a' ∧
      Lo D (Out D σ live Δ) d a' by
    obtain ⟨a', h₁, h₂⟩ := this n; exact ⟨p, a', d, h₁, hp, h₂.conf⟩
  intro n
  induction n with
  | zero => exact ⟨a, rfl, h.lo fun _ _ _ q => .inr (.inl q)⟩
  | succ n ih =>
    obtain ⟨a', h₁, h₂⟩ := ih
    exact ⟨a'.bind (Asg.full c.sub), by simp only [Term.binds, h₁, Term.bind], one _ _ h₂⟩

end Grassroots.GLP
