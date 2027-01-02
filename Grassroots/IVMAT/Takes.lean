/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): Theorem (Compilation), item 2: the transitions of the compiled program.
Source: EShapiro2/IVMAT, commit 32623e3, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.InducedRun

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A} {P : Dispatch S}
  {c c' : CConf Ag Atom Vol A} {o : Option (PLabel Ag Vol A)}

/-! ## Each transition of a liveness class changes the state -/

/-- "The act has no guard, so it changes a local state". -/
theorem Fires.changes (wf : S.WF) {x : Ag} {s D N : PLoc Ag Atom Vol A} {l : Rule Ag Vol A}
    (h : Fires S x s l D N) (hv : l.vol x = none) : (s \ D) ∪ N ≠ s := by
  intro e
  have key : ∀ b, (b ∈ s ∧ b ∉ D ∨ b ∈ N) ↔ b ∈ s := fun b => by
    have := congrArg (b ∈ ·) e
    simpa using this
  cases h <;> simp only [Rule.vol, reduceCtorEq] at hv
  case ask g k h0 h1 h2 h3 h4 => exact h3 _ _ ((key (.asked (k + 1) 0 g)).1 (.inr (by simp)))
  case consent g p k h1 h2 h3 h4 h5 => exact h5 ((key (.recd (.ready ⟨p, k, 0⟩ x))).1 (.inr (by simp)))
  case consentAgain g r h1 h2 h3 h4 => have := (key (.again r g)).2 h3; simp at this
  case cancel g k a h1 h2 h3 h4 => have := (key (.asked k a g)).2 h1; simp [toGuards] at this
  case cancelWaits g k a y h1 h2 h3 h4 h5 h6 => have := (key (.asked k a g)).2 h1; simp [toGuards] at this
  case cancelAt g k a y h1 h2 h3 => have := (key (.asked k a g)).2 h1; simp [toGuards, cancelHead] at this
  case giveUp g k a y h1 h2 => have := (key (.asked k a g)).2 h1; simp [toGuards, cancelHead] at this
  case attempt g k y h1 h2 h3 h4 => have := (key (.asked k 0 g)).2 h1; simp [eq_sendTo] at this
  case attemptNext g k a y z h1 h2 h3 h4 h5 h6 => have := (key (.asked k a g)).2 h1; simp [eq_sendTo] at this
  case attemptOn g k a y z h1 h2 h3 h4 h5 h6 h7 => exact h7 ((key (.sent ⟨x, k, a⟩ z)).1 (.inr (by simp)))
  case lineUp g r m h1 h2 h3 => have := (key (.recd (.att r g))).2 h2; simp at this
  case voteYes g r m h1 h2 h3 h4 h5 => exact h4 ((key (.busy r g (bindOf S g x r))).1 (.inr (by simp)))
  case voteNo g r m h1 h2 h3 h4 h5 h6 => have := (key (.line r g m)).2 h3; simp at this
  case commit g k a h1 h2 h3 h4 h5 => have := (key (.asked k a g)).2 h1; simp at this
  case abort g k a y h1 h2 h3 h4 h5 => have := (key (.sent ⟨x, k, a⟩ y)).2 h4; simp [clears] at this
  case closeVoter g r m h1 h2 h3 h4 h5 h6 => have := (key (.recd (.commit r g))).2 h3; simp at this
  case closeRecipient g r h1 h2 h3 => have := (key (.recd (.commit r g))).2 h3; simp at this
  case closeAbort g r h1 h2 h3 h4 => have := (key (.recd (.abort r))).2 h3; simp at this
  case closeRetry g r h1 h2 h3 h4 => have := (key (.recd (.retry r))).2 h3; simp at this
  case closeCancel g p k h1 h2 h3 h4 h5 => have := (key (.recd (.cancel p k g))).2 h3; simp at this
  case clearVote μ r y h1 h2 h3 h4 => have := (key (.recd μ)).2 h3; simp at this
  case clearAnswer r y h1 h2 h3 => have := (key (.recd (.ready r y))).2 h2; simp at this

theorem PStep.changes (wf : S.WF) {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h : PStep S s l s')
    (hc : l.cls S ≠ none) : s' ≠ s := by
  intro e
  have e1 := congrArg PState.conf e
  have e2 := congrArg PState.wills e
  cases h with
  | will => exact hc rfl
  | unwill => exact hc rfl
  | @join c w x h1 h2 =>
    have e3 : {z ∈ w | z.2 ≠ .join x} = w := e2
    rw [← e3] at h2; exact h2.2 rfl
  | @meet c w x y h1 h2 h3 h4 h5 h6 h7 =>
    have e3 : {z ∈ w | z.2 ≠ .meet x y} = w := e2
    rw [← e3] at h6; exact h6.2 rfl
  | @create c w g x h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have : (x, PVol.create x (S.vol g) (S.created g)) ∈
      {z ∈ w | z.2 ≠ .create x (S.vol g) (S.created g)} := by rw [show {z ∈ w | z.2 ≠ _} = w from e2]; exact h9
    exact this.2 rfl
  | @communicate c w x μ y hxy h1 h2 h3 =>
    have := congrFun e1 x
    simp only [Function.update_apply, hxy, ite_false, ite_true] at this
    have h4 := h3
    rw [← this] at h4; exact h4.2 rfl
  | @loc c w x l D N h1 h2 h3 =>
    cases hv : l.vol x with
    | none =>
      have := congrFun e1 x
      simp only [Function.update_self] at this
      exact h2.changes wf hv this
    | some v =>
      have : (x, v) ∈ {z ∈ w | some z.2 ≠ l.vol x} := by
        rw [show {z ∈ w | some z.2 ≠ l.vol x} = w from e2]; exact h3 v hv
      exact this.2 hv.symm

/-! ## The dispatch of an input -/

/-- An agent goal that read an input keeps its state until it dispatches the input. -/
theorem CStep.kept (h : CStep P c o c') {x : Ag} {i : Input Ag Vol A} (hp : (c x).pend = some i) :
    ((c' x).pend = some i ∧ (c' x).st = (c x).st ∧ (c' x).sent = (c x).sent ∧ (c' x).got = (c x).got) ∨ (c' x).pend = none := by
  cases h with
  | quiet => simp [hp]
  | @readMsg y q m L₁ L₂ h1 h2 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [hxy, hp]
  | @readAns y a h1 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [Function.update_apply, hxy, hp]
  | @readOwn y h1 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [Function.update_apply, hxy, hp]
  | @own y l D N L h1 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [Function.update_apply, hxy, hp]
  | @meet y q h1 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [Function.update_apply, hxy, hp]
  | @ownInput y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]
  | @drop y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]
  | @report y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]
  | @join y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]
  | @loc y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp, AGoal.make]
  | @create y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]
  | @hello y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]
  | @dispProto y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]
  | @dispHello y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]
  | @dispStarted y => by_cases hxy : x = y <;> simp [Function.update_apply, hxy, hp]

/-- The dispatch of an answer takes what the answer and the agent state give. -/
theorem CStep.dispatches (h : CStep P c o c') {x : Ag} {a : Ans Ag Vol A}
    (hp : (c x).pend = some (.ans a)) (hn : (c' x).pend = none) :
    match P.take x (c x).st (c x).sent a with
    | none => (c' x).st = (c x).st
    | some .join => o = some (.join x)
    | some (.loc l D N) => o = some (.loc x l) ∧ (c' x).st = ((c x).make D N []).st
    | some (.create g) => o = some (.create g)
    | some (.hello q) => (c' x).sent = insert q (c x).sent := by
  cases h with
  | quiet => simp [hp] at hn
  | @readMsg y q m L₁ L₂ h1 h2 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [hxy, hp] at hn
  | @readAns y b h1 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [Function.update_apply, hxy, hp] at hn
  | @readOwn y h1 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [Function.update_apply, hxy, hp] at hn
  | @own y l D N L h1 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [Function.update_apply, hxy, hp] at hn
  | @meet y q h1 =>
    by_cases hxy : x = y
    · subst hxy; simp [hp] at h1
    · simp [Function.update_apply, hxy, hp] at hn
  | @ownInput y h1 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1
    · simp [Function.update_apply, hxy, hp] at hn
  | @dispProto y q μ h1 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1
    · simp [Function.update_apply, hxy, hp] at hn
  | @dispHello y q h1 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1
    · simp [Function.update_apply, hxy, hp] at hn
  | @dispStarted y q h1 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1
    · simp [Function.update_apply, hxy, hp] at hn
  | @drop y b h1 h2 h3 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1; simp only [h3, Function.update_self]
    · simp [Function.update_apply, hxy, hp] at hn
  | @report y F h1 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1
      cases ht : P.take x (c x).st (c x).sent .report with
      | none => simp
      | some t => cases P.may _ _ _ _ _ ht
    · simp [Function.update_apply, hxy, hp] at hn
  | @join y b h1 h2 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1; simp [h2]
    · simp [Function.update_apply, hxy, hp] at hn
  | @loc y b l D N h1 h2 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1; simp [h2]
    · simp [Function.update_apply, hxy, hp] at hn
  | @create y b g L h1 h2 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1; simp [h2]
    · simp [Function.update_apply, hxy, hp] at hn
  | @hello y b q h1 h2 =>
    by_cases hxy : x = y
    · subst hxy; rw [hp] at h1; cases h1; simp [h2]
    · simp [Function.update_apply, hxy, hp] at hn
