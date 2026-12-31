/-
maGLP in which each agent `p` has a program `P p` of its own, that is, "Reduce `p`" is over `P p`.
Not a statement of a paper: a check for GLP #24, 2026-12-31, on a phone and a server that run two
programs.  Lean T4.
-/
import Grassroots.GLP.GuardsMaGLP

namespace Grassroots.GLP.PerAgent

/-- Reduce of `p` is over `P p`; the other transactions are those of maGLP. -/
inductive PStep (P : String → List GClause) : MA → MA → Prop where
  | reduce (p : String) (G₁ G₂ : List (String × MGoal)) (A : Term) (B : List Term)
      (σ : List (String × (Nat × Term))) (past new : Asg) :
      GReduce false (P p) (MA.seen ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩) ⟨[A], subOf p σ⟩
        ⟨B, subOf p σ ++ new⟩ →
      PStep P ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩
        ⟨G₁ ++ (B.map (fun t => (p, .goal t)) ++ G₂), σ ++ new.map (Prod.mk p), past ++ new⟩
  | other {m m' : MA} : AStep [] m m' → PStep P m m'

inductive PReach (P : String → List GClause) (m₀ : MA) : MA → Prop where
  | init : PReach P m₀ m₀
  | step {m m'} : PReach P m₀ m → PStep P m m' → PReach P m₀ m'

/-- SO Preservation. -/
theorem per_agent_so_preservation {P : String → List GClause} (hS : ∀ p, ∀ C ∈ P p, C.SO)
    {Q : List String} {m : MA} (r : PReach P (.start Q) m) :
    (∃ pending, AInv m pending) ∧ GoalSO (gterms m.goals) := by
  have key : ∃ pending, AInv m pending := by
    induction r with
    | init => exact ⟨[], .start Q⟩
    | step _ s ih =>
      obtain ⟨_, i⟩ := ih
      cases s with
      | other s => exact i.step (by simp) s
      | reduce p G₁ G₂ A B σ past new s =>
        obtain ⟨_, _, _, _, _, C, hC, ρ, m, k, _, _, _, hg, _, s⟩ := s.reduce
        refine i.step (M := [_]) ?_ (.reduce p G₁ G₂ A B σ past new s)
        intro C' hC'
        simp only [List.mem_singleton] at hC'; subst hC'
        exact (hS p C hC).inst hg
  obtain ⟨live, i⟩ := key
  exact ⟨⟨live, i⟩, fun v => by have := i.count v; omega⟩

/-- With the guards in the clauses. -/
inductive QStep (ok : MA → String → Term → Prop) (P : String → List FClause) :
    MA → MA → List Term → Prop where
  | reduce (p : String) (G₁ G₂ : List (String × MGoal)) (A : Term) (B : List Term)
      (σ : List (String × (Nat × Term))) (past new : Asg) (L : List Term) :
      FReduce (fun _ => ok ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩ p) (P p) ⟨[A], subOf p σ⟩
        ⟨B, subOf p σ ++ new⟩ L →
      QStep ok P ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩
        ⟨G₁ ++ (B.map (fun t => (p, .goal t)) ++ G₂), σ ++ new.map (Prod.mk p), past ++ new⟩ L
  | other {m m' : MA} : AStep [] m m' → QStep ok P m m' []

inductive QReach (ok : MA → String → Term → Prop) (P : String → List FClause) (m₀ : MA) :
    MA → List Term → Prop where
  | init : QReach ok P m₀ m₀ []
  | step {m m' L L'} : QReach ok P m₀ m L → QStep ok P m m' L' → QReach ok P m₀ m' (L ++ L')

theorem keepGoals {R : List Clause} {a : String} {m : List (String × MGoal)} {θ : Nat → Term} :
    ∀ t ∈ goalsOf a m, Proves R ((goalsOf a m).map (Term.inst θ)) (t.inst θ) :=
  fun t h => .hyp (List.mem_map.2 ⟨t, h, rfl⟩)

/-- A Reduce of another agent changes no goal of `a`; one of `a` is a step of maGLP over `P a`. -/
theorem QStep.proves {ok : MA → String → Term → Prop} {P : String → List FClause} {m m' : MA}
    {L : List Term} (s : QStep ok P m m' L) (h : ∀ e ∈ m.sub, e.2 ∈ m.past) {θ : Nat → Term}
    (hθ : Solves θ m'.past) (a : String) :
    ∀ t ∈ goalsOf a m.goals,
      Proves (withFacts (P a) L) ((goalsOf a m'.goals).map (Term.inst θ)) (t.inst θ) := by
  cases s with
  | other s => exact (FAStep.other (ok := ok) (P := P a) s).proves h hθ a
  | reduce p G₁ G₂ A B σ past new L s =>
    by_cases q : p = a
    · subst q; exact (FAStep.reduce p G₁ G₂ A B σ past new L s).proves h hθ p
    · have e : goalsOf a (G₁ ++ (B.map (fun t => (p, .goal t)) ++ G₂)) =
          goalsOf a (G₁ ++ (p, .goal A) :: G₂) := by
        have : ∀ B : List Term, goalsOf a (B.map fun t => (p, MGoal.goal t)) = [] := by
          intro B; induction B with
          | nil => rfl
          | cons t B ih => simp [goalsOf, q]
        simp only [goalsOf_append, this]
        simp [goalsOf, q]
      show ∀ t ∈ goalsOf a (G₁ ++ (p, .goal A) :: G₂), _
      rw [e]; exact keepGoals

theorem QStep.fa {ok : MA → String → Term → Prop} {P : String → List FClause} {m m' : MA}
    {L : List Term} (s : QStep ok P m m' L) : ∃ P', FAStep ok P' m m' L := by
  cases s with
  | other s => exact ⟨[], .other s⟩
  | reduce p G₁ G₂ A B σ past new L s => exact ⟨P p, .reduce p G₁ G₂ A B σ past new L s⟩

/-- Computation is Deduction: the outcome of each agent `p` follows from the clauses of the program
of `p`, and of no other agent, with the guards that succeed in the run. -/
theorem per_agent_deduction {ok : MA → String → Term → Prop} {P : String → List FClause}
    {Q : List String} {m m' : MA} {L₀ L : List Term} (r₀ : QReach ok P (.start Q) m L₀)
    (r : QReach ok P m m' L) {θ : Nat → Term} (hθ : Solves θ m'.past) (p : String) :
    ∀ t ∈ goalsOf p m.goals,
      Proves (withFacts (P p) L) ((goalsOf p m'.goals).map (Term.inst θ)) (t.inst θ) := by
  have a₀ : ∀ e ∈ m.sub, e.2 ∈ m.past := by
    clear r
    induction r₀ with
    | init => simp [MA.start]
    | step _ s ih => obtain ⟨_, s⟩ := s.fa; exact s.added ih
  have key : (∀ e ∈ m'.sub, e.2 ∈ m'.past) ∧ ∀ t ∈ goalsOf p m.goals,
      Proves (withFacts (P p) L) ((goalsOf p m'.goals).map (Term.inst θ)) (t.inst θ) := by
    clear r₀
    induction r with
    | init => exact ⟨a₀, keepGoals⟩
    | step r s ih =>
      obtain ⟨_, s'⟩ := s.fa
      obtain ⟨a, h⟩ := ih fun q hq => hθ q (s'.past_mono q hq)
      refine ⟨s'.added a, fun t ht => ((h t ht).mono (withFacts_mono fun t h =>
        List.mem_append_left _ h)).trans fun u hu => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      exact (s.proves a hθ p w hw).mono (withFacts_mono fun t h => List.mem_append_right _ h)
  exact key.2

end Grassroots.GLP.PerAgent

#print axioms Grassroots.GLP.PerAgent.per_agent_so_preservation
#print axioms Grassroots.GLP.PerAgent.per_agent_deduction
