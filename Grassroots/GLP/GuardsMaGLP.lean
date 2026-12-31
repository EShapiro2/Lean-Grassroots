/-
GLP, Sections 2.4 and 3.2: maGLP with guarded clauses.  Proposition (maGLP SO Preservation) with
guards that are not defined, and Proposition (maGLP Computation is Deduction) with the guards in the
clauses, defined guards included.
Source: EShapiro2/GLP-ICLP-2026, branch revision, commit 9b2cef0, sections/maglp.tex and glp.tex, with
the sentence that GLP #24 proposed by mail on 2026-12-31, 07:33 UTC.
-/
import Grassroots.GLP.OriginalMaGLP
import Grassroots.GLP.GuardsFacts

namespace Grassroots.GLP

/-! ### SO Preservation -/

/-- The transactions, Reduce with a guarded clause.  The others are those of `AStep` for the empty
program, which has no Reduce.
Difference: those of `GClause` and `AStep`.  Decision 142. -/
inductive GAStep (P : List GClause) : MA → MA → Prop where
  | reduce (p : String) (G₁ G₂ : List (String × MGoal)) (A : Term) (B : List Term)
      (σ : List (String × (Nat × Term))) (past new : Asg) :
      GReduce false P (MA.seen ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩) ⟨[A], subOf p σ⟩
        ⟨B, subOf p σ ++ new⟩ →
      GAStep P ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩
        ⟨G₁ ++ (B.map (fun t => (p, .goal t)) ++ G₂), σ ++ new.map (Prod.mk p), past ++ new⟩
  | other {m m' : MA} : AStep [] m m' → GAStep P m m'

inductive GAReach (P : List GClause) (m₀ : MA) : MA → Prop where
  | init : GAReach P m₀ m₀
  | step {m m'} : GAReach P m₀ m → GAStep P m m' → GAReach P m₀ m'

/-- Proposition (maGLP SO Preservation), of guarded clauses: "every variable occurs at most once in
the goals of all agents and the terms of their pending assignments, taken together."
Difference: those of `GClause`.  Decision 142. -/
theorem guarded_maglp_so_preservation {P : List GClause} (hS : ∀ C ∈ P, C.SO) {Q : List String}
    {m : MA} (r : GAReach P (.start Q) m) :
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
        exact (hS C hC).inst hg
  obtain ⟨live, i⟩ := key
  exact ⟨⟨live, i⟩, fun v => by have := i.count v; omega⟩

/-! ### Computation is Deduction -/

/-- The transactions, Reduce with a guarded clause that has its guards and its defined guards, as
`FReduce`.  `ok m p g` is that the guard `g` succeeds at the agent `p` in the configuration `m`.  The
last argument is the list of the guards that succeed.
Difference: those of `FReduce` and `AStep`.  Decision 142. -/
inductive FAStep (ok : MA → String → Term → Prop) (P : List FClause) :
    MA → MA → List Term → Prop where
  | reduce (p : String) (G₁ G₂ : List (String × MGoal)) (A : Term) (B : List Term)
      (σ : List (String × (Nat × Term))) (past new : Asg) (L : List Term) :
      FReduce (fun _ => ok ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩ p) P ⟨[A], subOf p σ⟩
        ⟨B, subOf p σ ++ new⟩ L →
      FAStep ok P ⟨G₁ ++ (p, .goal A) :: G₂, σ, past⟩
        ⟨G₁ ++ (B.map (fun t => (p, .goal t)) ++ G₂), σ ++ new.map (Prod.mk p), past ++ new⟩ L
  | other {m m' : MA} : AStep [] m m' → FAStep ok P m m' []

/-- The runs, each with the guards that succeed in it. -/
inductive FAReach (ok : MA → String → Term → Prop) (P : List FClause) (m₀ : MA) :
    MA → List Term → Prop where
  | init : FAReach ok P m₀ m₀ []
  | step {m m' L L'} : FAReach ok P m₀ m L → FAStep ok P m m' L' → FAReach ok P m₀ m' (L ++ L')

theorem withFacts_mono {P : List FClause} {L L' : List Term} (h : ∀ t ∈ L, t ∈ L') :
    ∀ C ∈ withFacts P L, C ∈ withFacts P L' := by
  intro C hC
  rcases List.mem_append.1 hC with hC | hC
  · exact List.mem_append_left _ hC
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hC
    exact List.mem_append_right _ (List.mem_map.2 ⟨t, h t ht, rfl⟩)

/-- Each assignment of an agent is an assignment of the run so far. -/
theorem FAStep.added {ok : MA → String → Term → Prop} {P : List FClause} {m m' : MA} {L : List Term}
    (s : FAStep ok P m m' L) (h : ∀ e ∈ m.sub, e.2 ∈ m.past) : ∀ e ∈ m'.sub, e.2 ∈ m'.past := by
  have app : ∀ {σ : List (String × (Nat × Term))} {past new : Asg} {p : String},
      (∀ e ∈ σ, e.2 ∈ past) → ∀ e ∈ σ ++ new.map (Prod.mk p), e.2 ∈ past ++ new := by
    intro σ past new p h e he
    rcases List.mem_append.1 he with he | he
    · exact List.mem_append_left _ (h e he)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he; exact List.mem_append_right _ hq
  cases s with
  | reduce p G₁ G₂ A B σ past new L _ => exact app h
  | other s =>
    cases s with
    | start => exact h
    | reduce p G₁ G₂ A B σ past new s => exact app h
    | communicate p q G σ₁ σ₂ past x T _ =>
      intro e he; exact h e (by simp at he ⊢; rcases he with h | h <;> simp [h])
    | coldCall p q G₁ G₂ H₁ H₂ σ past S S' T N R n n' => exact app (new := [_]) h
    | input p G₁ G₂ σ past s u x T => exact app (new := [_]) h

theorem FAStep.past_mono {ok : MA → String → Term → Prop} {P : List FClause} {m m' : MA}
    {L : List Term} (s : FAStep ok P m m' L) : ∀ p ∈ m.past, p ∈ m'.past := by
  cases s with
  | reduce => intro p hp; simp [hp]
  | other s => exact s.past_mono

/-- One transaction: each goal of an agent follows from its goals after it. -/
theorem FAStep.proves {ok : MA → String → Term → Prop} {P : List FClause} {m m' : MA}
    {L : List Term} (s : FAStep ok P m m' L) (h : ∀ e ∈ m.sub, e.2 ∈ m.past) {θ : Nat → Term}
    (hθ : Solves θ m'.past) (a : String) :
    ∀ t ∈ goalsOf a m.goals,
      Proves (withFacts P L) ((goalsOf a m'.goals).map (Term.inst θ)) (t.inst θ) := by
  cases s with
  | other s =>
    intro t ht
    exact (s.proves (by simp) h (fun h => absurd rfl h) hθ a t ht).mono (by simp)
  | reduce p G₁ G₂ A B σ past new L s =>
    have hs : Solves θ (subOf p σ ++ new) := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
        exact hθ _ (List.mem_append_left _ (h e (List.mem_filter.1 he).1))
      · exact hθ _ (List.mem_append_right _ hq)
    have l := (s.proves hs).2 A (by simp)
    have keep : ∀ {G : List Term} {t : Term}, t ∈ G →
        Proves (withFacts P L) (G.map (Term.inst θ)) (t.inst θ) :=
      fun h => .hyp (List.mem_map.2 ⟨_, h, rfl⟩)
    intro t ht
    rw [goalsOf_append] at ht
    simp only [goalsOf_append]
    rcases List.mem_append.1 ht with h | h
    · exact keep (List.mem_append_left _ h)
    · by_cases q : p = a
      · subst q
        rw [goalsOf_goals]
        simp only [goalsOf, List.filterMap_cons, ite_true] at h
        rcases List.mem_cons.1 h with rfl | h
        · refine l.trans fun u hu => .hyp ?_
          simp only [List.map_append, List.mem_append]; exact .inr (.inl hu)
        · exact keep (List.mem_append_right _ (List.mem_append_right _ h))
      · simp only [goalsOf, List.filterMap_cons, q, ite_false] at h
        exact keep (List.mem_append_right _ (List.mem_append_right _ h))

/-- "Propositions (cGLP Computation is Deduction) and (maGLP Computation is Deduction) hold for
guarded clauses" with each guard that succeeds in the run as a unit clause, for maGLP: the outcome of
each agent `p` is a logical consequence of the clauses with their guards, the unit clauses of the
defined guards, and the guards that succeed in the run.  `m` is any configuration of the run, as the
one after Start `p`, and `m'` the last.  No condition of SO or SRSW is assumed.
Difference: widening.  Decision 142. -/
theorem maglp_deduction_with_guards {ok : MA → String → Term → Prop} {P : List FClause}
    {Q : List String} {m m' : MA} {L₀ L : List Term} (r₀ : FAReach ok P (.start Q) m L₀)
    (r : FAReach ok P m m' L) {θ : Nat → Term} (hθ : Solves θ m'.past) (p : String) :
    ∀ t ∈ goalsOf p m.goals,
      Proves (withFacts P L) ((goalsOf p m'.goals).map (Term.inst θ)) (t.inst θ) := by
  have a₀ : ∀ e ∈ m.sub, e.2 ∈ m.past := by
    clear r
    induction r₀ with
    | init => simp [MA.start]
    | step _ s ih => exact s.added ih
  have key : (∀ e ∈ m'.sub, e.2 ∈ m'.past) ∧ ∀ t ∈ goalsOf p m.goals,
      Proves (withFacts P L) ((goalsOf p m'.goals).map (Term.inst θ)) (t.inst θ) := by
    clear r₀
    induction r with
    | init => exact ⟨a₀, fun t ht => .hyp (List.mem_map.2 ⟨t, ht, rfl⟩)⟩
    | step r s ih =>
      obtain ⟨a, h⟩ := ih fun q hq => hθ q (s.past_mono q hq)
      refine ⟨s.added a, fun t ht => ((h t ht).mono (withFacts_mono fun t h =>
        List.mem_append_left _ h)).trans fun u hu => ?_⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      exact (s.proves a hθ p w hw).mono (withFacts_mono fun t h => List.mem_append_right _ h)
  exact key.2

end Grassroots.GLP
