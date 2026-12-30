/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): what the agent goals of a correct run keep and reach, for Theorem (Compilation), item 2.
Source: EShapiro2/IVMAT, commit 70d17c5, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.Takes

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A} {P : Dispatch S}
  {c c' : CConf Ag Atom Vol A} {o : Option (PLabel Ag Vol A)}

/-! ## One transition -/

/-- A transition whose label is an act of one agent `x` makes its changes in the agent state. -/
theorem CStep.at_loc (h : CStep P c o c') {x : Ag} {l : Rule Ag Vol A} (ho : o = some (.loc x l)) :
    ∃ D N, Fires S x (c x).st l D N ∧ (c' x).st = ((c x).st \ D) ∪ {b ∈ N | ¬ b.IsSend} ∧
      (c' x).pend = none ∧ .joined ∈ (c x).st := by
  cases h with
  | readAns => simp only [Option.map_eq_some_iff] at ho; obtain ⟨_, _, h⟩ := ho; cases h
  | @readMsg y q m => cases m <;> simp at ho
  | @loc y a l' D N h1 h2 =>
    simp only [Option.some.injEq, PLabel.loc.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    refine ⟨D, N, ?_, by simp [AGoal.make], by simp [AGoal.make], ?_⟩ <;>
      cases P.may _ _ _ _ _ h2 <;> assumption
  | @own y l' D N L h1 h2 h3 h4 =>
    simp only [Option.some.injEq, PLabel.loc.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨D, N, h4, by simp [AGoal.make], by simp [AGoal.make], h2⟩
  | _ => simp at ho

/-- An atom leaves an agent state only by an act of its agent. -/
theorem CStep.st_lost (h : CStep P c o c') {x : Ag} {b : PAtom Ag Atom Vol A} (h1 : b ∈ (c x).st)
    (h2 : b ∉ (c' x).st) : ∃ l D N, o = some (.loc x l) ∧ Fires S x (c x).st l D N ∧ b ∈ D ∧
      (c' x).st = ((c x).st \ D) ∪ {b ∈ N | ¬ b.IsSend} ∧ (c' x).pend = none := by
  have key : ∀ l, o = some (.loc x l) → ∃ l D N, o = some (.loc x l) ∧ Fires S x (c x).st l D N ∧
      b ∈ D ∧ (c' x).st = ((c x).st \ D) ∪ {b ∈ N | ¬ b.IsSend} ∧ (c' x).pend = none := by
    intro l hl
    obtain ⟨D, N, h3, h4, h5, -⟩ := h.at_loc hl
    refine ⟨l, D, N, hl, h3, ?_, h4, h5⟩
    by_contra hb; rw [h4] at h2; exact h2 (.inl ⟨h1, hb⟩)
  cases h with
  | @loc y =>
    by_cases hxy : x = y
    · subst hxy; exact key _ rfl
    · simp [Function.update_apply, hxy, h1] at h2
  | @own y =>
    by_cases hxy : x = y
    · subst hxy; exact key _ rfl
    · simp [Function.update_apply, hxy, h1] at h2
  | readMsg => simp [h1] at h2
  | quiet => exact absurd h1 h2
  | _ => simp only [Function.update_apply] at h2; split at h2 <;> simp_all

/-- A decline comes to an agent state only by an act of its agent. -/
theorem CStep.declined_new (h : CStep P c o c') {x : Ag} {g : A} {e : Att Ag} {y : Ag}
    (h1 : .declined g e y ∉ (c x).st) (h2 : .declined g e y ∈ (c' x).st) :
    ∃ l D N, o = some (.loc x l) ∧ Fires S x (c x).st l D N ∧ .declined g e y ∈ N := by
  have key : ∀ l, o = some (.loc x l) →
      ∃ l D N, o = some (.loc x l) ∧ Fires S x (c x).st l D N ∧ .declined g e y ∈ N := by
    intro l hl
    obtain ⟨D, N, h3, h4, h5, -⟩ := h.at_loc hl
    refine ⟨l, D, N, hl, h3, ?_⟩
    rw [h4] at h2
    rcases h2 with h2 | h2
    · exact absurd h2.1 h1
    · exact h2.1
  cases h with
  | @loc z =>
    by_cases hxy : x = z
    · subst hxy; exact key _ rfl
    · simp [Function.update_apply, hxy, h1] at h2
  | @own z =>
    by_cases hxy : x = z
    · subst hxy; exact key _ rfl
    · simp [Function.update_apply, hxy, h1] at h2
  | readMsg => simp [h1] at h2
  | quiet => exact absurd h2 h1
  | _ => simp only [Function.update_apply] at h2; split at h2 <;> simp_all

/-- An act of one agent refuses no attempt. -/
theorem CStep.loc_refd (h : CStep P c o c') {x : Ag} {l : Rule Ag Vol A} (ho : o = some (.loc x l)) :
    (c' x).refd = (c x).refd := by
  cases h with
  | readAns => simp only [Option.map_eq_some_iff] at ho; obtain ⟨_, _, h⟩ := ho; cases h
  | @readMsg y q m => cases m <;> simp at ho
  | loc => simp only [Option.some.injEq, PLabel.loc.injEq] at ho; obtain ⟨rfl, rfl⟩ := ho; simp [AGoal.make]
  | own => simp only [Option.some.injEq, PLabel.loc.injEq] at ho; obtain ⟨rfl, rfl⟩ := ho; simp [AGoal.make]
  | _ => simp at ho

/-- The declines of an agent are finitely many. -/
theorem CStep.declines (h : CStep P c o c') (x : Ag)
    (hf : {q : A × Att Ag × Ag | .declined q.1 q.2.1 q.2.2 ∈ (c x).st}.Finite) :
    {q : A × Att Ag × Ag | .declined q.1 q.2.1 q.2.2 ∈ (c' x).st}.Finite := by
  by_cases hl : ∃ l, o = some (.loc x l)
  · obtain ⟨l, hl⟩ := hl
    obtain ⟨D, N, h3, h4, -, -⟩ := h.at_loc hl
    have hN : {q : A × Att Ag × Ag | .declined q.1 q.2.1 q.2.2 ∈ N}.Finite := by
      cases h3 with
      | @abortUnwilling g r y =>
        refine (Set.finite_singleton (g, r, y)).subset ?_
        rintro ⟨g', r', y'⟩ hq
        simp at hq; simp [hq]
      | _ => simp
    refine (hf.union hN).subset ?_
    intro q hq
    rw [Set.mem_ofPred_eq, h4] at hq
    rcases hq with hq | hq
    · exact .inl hq.1
    · exact .inr hq.1
  · refine hf.subset ?_
    intro q hq
    by_contra hn
    refine hl ?_
    cases h with
    | @loc z =>
      by_cases hxy : x = z
      · subst hxy; exact ⟨_, rfl⟩
      · simp only [Set.mem_ofPred_eq, Function.update_apply, hxy, ite_false] at hq hn; exact absurd hq hn
    | @own z =>
      by_cases hxy : x = z
      · subst hxy; exact ⟨_, rfl⟩
      · simp only [Set.mem_ofPred_eq, Function.update_apply, hxy, ite_false] at hq hn; exact absurd hq hn
    | readMsg => exact absurd hq hn
    | quiet => exact absurd hq hn
    | _ => simp only [Set.mem_ofPred_eq, Function.update_apply] at hq hn; split at hq <;> simp_all

/-- What an agent goal keeps: its undertaking, the agents of its `hello`s, and the attempts that
its person refused. -/
theorem CStep.mono (h : CStep P c o c') (x : Ag) :
    (.joined ∈ (c x).st → .joined ∈ (c' x).st) ∧ (c x).sent ⊆ (c' x).sent ∧ (c x).got ⊆ (c' x).got ∧
      (c x).refd ⊆ (c' x).refd := by
  refine ⟨fun h1 => ?_, ?_⟩
  · by_contra h2
    obtain ⟨l, D, N, -, h3, h4, -⟩ := h.st_lost h1 h2
    exact h3.keeps.1 h4
  · cases h with
    | readMsg => exact ⟨.rfl, .rfl, .rfl⟩
    | quiet => exact ⟨.rfl, .rfl, .rfl⟩
    | drop hR =>
      simp only [Function.update_apply]; split
      · subst_vars; exact ⟨.rfl, .rfl, Set.subset_union_left.trans hR⟩
      · exact ⟨.rfl, .rfl, .rfl⟩
    | dispProto hR =>
      simp only [Function.update_apply]; split
      · subst_vars; exact ⟨.rfl, .rfl, hR⟩
      · exact ⟨.rfl, .rfl, .rfl⟩
    | _ => simp only [Function.update_apply]; split <;> subst_vars <;> simp [AGoal.make]

/-- While an agent goal has an input that it read, its agent state stays. -/
theorem CStep.still (h : CStep P c o c') {x : Ag} (hp : (c' x).pend ≠ none) :
    (c' x).st = (c x).st ∧ (c' x).refd = (c x).refd := by
  cases h with
  | readMsg => exact ⟨rfl, rfl⟩
  | quiet => exact ⟨rfl, rfl⟩
  | _ =>
    simp only [Function.update_apply] at hp ⊢
    split <;> simp_all [AGoal.make]

/-- A message leaves the network output stream only when its agent goal reads it. -/
theorem CStep.out_lost (h : CStep P c o c') {x y : Ag} {m : NMsg Ag A} (h1 : (m, y) ∈ (c x).out)
    (h2 : (m, y) ∉ (c' x).out) : (c' y).pend = some (.msg x m) ∧
      ∀ μ, m = .proto μ → o = some (.communicate x μ y) := by
  cases h with
  | @readMsg z q m' L₁ L₂ h3 h4 =>
    by_cases hx : x = q
    · subst hx
      simp only [ite_true] at h2
      rw [h4] at h1
      have : m = m' ∧ y = z := by simp at h1 h2; grind
      obtain ⟨rfl, rfl⟩ := this
      refine ⟨by simp, ?_⟩
      rintro μ rfl; rfl
    · simp [hx, h1] at h2
  | quiet => exact absurd h1 h2
  | _ => simp only [Function.update_apply] at h2; split at h2 <;> simp_all [AGoal.make]

/-- The dispatch of a message. -/
theorem CStep.disp_msg (h : CStep P c o c') {x q : Ag} {m : NMsg Ag A}
    (hp : (c x).pend = some (.msg q m)) (hn : (c' x).pend = none) :
    (∀ μ, m = .proto μ → .recd μ ∈ (c' x).st) ∧ (m = .hello → q ∈ (c' x).got) ∧
      (m = .started → .joined ∈ (c' x).st) := by
  cases h with
  | quiet => simp [hp] at hn
  | readMsg h1 =>
    simp only at hn; split at hn
    · cases hn
    · rw [hp] at hn; cases hn
  | @dispProto y =>
    by_cases hxy : x = y
    · subst hxy; cases m <;> simp_all
    · simp [Function.update_apply, hxy, hp] at hn
  | @dispHello y =>
    by_cases hxy : x = y
    · subst hxy; cases m <;> simp_all
    · simp [Function.update_apply, hxy, hp] at hn
  | @dispStarted y =>
    by_cases hxy : x = y
    · subst hxy; cases m <;> simp_all
    · simp [Function.update_apply, hxy, hp] at hn
  | @readAns y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @readOwn y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @ownInput y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @drop y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @report y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @join y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @loc y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @create y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @hello y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @own y => by_cases hxy : x = y <;> simp_all [Function.update_apply]
  | @meet y => by_cases hxy : x = y <;> simp_all [Function.update_apply]

/-- A `hello` that an agent goal sent is on its way, or its agent goal has read it. -/
def Hellos (c : CConf Ag Atom Vol A) : Prop :=
  ∀ x q, q ∈ (c x).sent → (.hello, q) ∈ (c x).out ∨ (c q).pend = some (.msg x .hello) ∨ x ∈ (c q).got

theorem Hellos.step (H : Hellos c) (h : CStep P c o c') : Hellos c' := by
  intro x q hq
  by_cases hs : q ∈ (c x).sent
  · rcases H x q hs with h1 | h1 | h1
    · by_cases h2 : (.hello, q) ∈ (c' x).out
      · exact .inl h2
      · exact .inr (.inl (h.out_lost h1 h2).1)
    · by_cases h2 : (c' q).pend = none
      · exact .inr (.inr ((h.disp_msg h1 h2).2.1 rfl))
      · rcases h.kept h1 with h3 | h3
        · exact .inr (.inl h3.1)
        · exact absurd h3 h2
    · exact .inr (.inr ((h.mono q).2.2.1 h1))
  · left
    cases h with
    | @hello y a q' h1 h2 =>
      simp only [Function.update_apply] at hq ⊢
      split at hq
      · subst_vars
        rcases hq with rfl | hq
        · simp
        · exact absurd hq hs
      · exact absurd hq hs
    | readMsg => exact absurd hq hs
    | quiet => exact absurd hq hs
    | _ => simp only [Function.update_apply] at hq; split at hq <;> simp_all [AGoal.make]

end Grassroots.IVMAT
