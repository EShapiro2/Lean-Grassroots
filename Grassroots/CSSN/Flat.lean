/-
A check, by computation, that a contract and its implications are well-formed.
The implications of the contracts of the child-safe social network have only variables, constants and the
anonymous variable as arguments, and no functional, counted, persistent or derived predicate.  Such an
implication is here a value `FImp`, with decidable conditions that imply W1 to W9 and C1 to C4 of the
Grassroots Contracts Calculus, Section 3.1, Definition (Syntax).
Source of the conditions: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 06c348d1,
sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Examples

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

set_option linter.unusedVariables false

/-! ## The implications as data -/

/-- An argument of a literal: a variable, the anonymous variable, or a constant. -/
inductive FArg
  | var (x : Var)
  | any
  | str (s : String)
  deriving DecidableEq

def FArg.isVariable : FArg → Bool
  | .var _ => true
  | _ => false

/-- `p` holds of the variable, if the argument is one. -/
def FArg.IsVar (p : Var → Prop) : FArg → Prop
  | .var x => p x
  | _ => True
instance (p : Var → Prop) [DecidablePred p] (a : FArg) : Decidable (a.IsVar p) := by
  cases a <;> unfold FArg.IsVar <;> infer_instance

def FArg.tm : FArg → Tm (Option Var)
  | .var x => Tm.leaf (some x)
  | .any => Tm.leaf none
  | .str s => Tm.const (.str s)

/-- A literal, with the name of its predicate. -/
structure FLit where
  neg : Bool
  agent : Var
  pred : String
  args : List FArg
  deriving DecidableEq

/-- The predicate named `s` of the contract with canonical text `T`. -/
def toPred (T s : String) : Pred :=
  if s = "person" then Pred.person else if s = "undertake" then Pred.undertake else Pred.decl T s

def FLit.lit (T : String) (l : FLit) : BLit := ⟨l.neg, l.agent, ⟨toPred T l.pred, l.args.map FArg.tm⟩⟩

/-- The agent atom `x:s(ts)`. -/
def at_ (x s : String) (ts : List FArg) : FLit := ⟨false, x, s, ts⟩
/-- The literal `¬x:s(ts)`. -/
def no (x s : String) (ts : List FArg) : FLit := ⟨true, x, s, ts⟩

/-- An implication.  Each variable in `data` is of the type of the strings, each one in `contracts` of the
type contract, and each other variable is over agents. -/
structure FImp where
  head : List FLit
  body : List FLit
  guards : List Var
  one : List (Var × Var)
  data : List Var
  contracts : List Var
  deriving DecidableEq

def FImp.ty (C : FImp) (x : Var) : ExTy :=
  if x ∈ C.data then .data else if x ∈ C.contracts then .contract else .agent

def FImp.imp (T : String) (C : FImp) : Imp TS where
  head := C.head.map (FLit.lit T)
  body := C.body.map (FLit.lit T)
  guards := C.guards
  ty := C.ty
  one := C.one

structure FDecl where
  pred : String
  computable : Bool
  reflexive : Bool
  origin : String

/-- An act of a contract, with its origin. -/
structure FAct where
  name : String
  imp : FImp
  originContract : String
  originName : String
  originImp : FImp

/-- A contract that is a subcontract of Identity. -/
structure FContract where
  name : String
  text : String
  decls : List FDecl
  acts : List FAct

def FDecl.decl (T : String) (d : FDecl) : Decl TS :=
  ⟨Pred.decl T d.pred, d.computable, d.reflexive, false, false, d.origin, false, none⟩

def FAct.named (T : String) (a : FAct) : NamedImp TS :=
  ⟨a.name, a.imp.imp T, a.originContract, a.originName, a.originImp.imp T⟩

def FContract.contract (F : FContract) : Contract TS where
  name := F.name
  text := F.text
  decls := F.decls.map (FDecl.decl F.text)
  imps := F.acts.map (FAct.named F.text)
  supers := [TI]

/-- The contract with its supercontract, Identity. -/
def FContract.set (F : FContract) : Set (Contract TS) := {identity, F.contract}

/-! ## The conditions -/

namespace FImp
variable (F : FContract) (C : FImp)

def FPrim (F : FContract) (s : String) : Prop :=
  s = "person" ∨ s = "undertake" ∨ ∃ d ∈ F.decls, d.computable = false ∧ d.pred = s
def FComp (F : FContract) (s : String) : Prop := ∃ d ∈ F.decls, d.computable = true ∧ d.pred = s
def FRefl (F : FContract) (s : String) : Prop := ∃ d ∈ F.decls, d.reflexive = true ∧ d.pred = s
instance (s) : Decidable (FPrim F s) := by unfold FPrim; infer_instance
instance (s) : Decidable (FComp F s) := by unfold FComp; infer_instance
instance (s) : Decidable (FRefl F s) := by unfold FRefl; infer_instance

def agents : List Var := (C.head ++ C.body).map FLit.agent

def HeadVar (x : Var) : Prop := ∃ l ∈ C.head, l.agent = x ∨ FArg.var x ∈ l.args
def BodyVar (x : Var) : Prop := ∃ l ∈ C.body, l.agent = x ∨ FArg.var x ∈ l.args
instance (x) : Decidable (C.HeadVar x) := by unfold HeadVar; infer_instance
instance (x) : Decidable (C.BodyVar x) := by unfold BodyVar; infer_instance

def Creates (x : Var) : Prop := C.guards ≠ [] ∧ x ∈ C.agents ∧ x ∉ C.guards ∧ ¬ C.BodyVar x
instance (x) : Decidable (C.Creates x) := by unfold Creates; infer_instance

/-- `v` is in a primitive body atom of `x`. -/
def InBody (x v : Var) : Prop :=
  ∃ l ∈ C.body, l.neg = false ∧ l.agent = x ∧ FPrim F l.pred ∧ FArg.var v ∈ l.args
instance (x v) : Decidable (C.InBody F x v) := by unfold InBody; infer_instance

def person (x : Var) : FLit := ⟨false, x, "person", []⟩

def IntroductoryAt (x y : Var) : Prop :=
  x ≠ y ∧ (∀ z ∈ C.agents, z = x ∨ z = y) ∧ x ∈ C.guards ∧ y ∈ C.guards ∧
  person x ∈ C.body ∧ person y ∈ C.body ∧ (∀ l ∈ C.body, l = person x ∨ l = person y) ∧
  (∀ l ∈ C.head, l.neg = false) ∧ (∀ l ∈ C.head, l.agent = x → FArg.var y ∈ l.args) ∧
  (∀ l ∈ C.head, l.agent = y → FArg.var x ∈ l.args)
instance (x y) : Decidable (C.IntroductoryAt x y) := by unfold IntroductoryAt; infer_instance

def Introductory : Prop := ∃ x ∈ C.agents, ∃ y ∈ C.agents, C.IntroductoryAt x y
instance : Decidable C.Introductory := by unfold Introductory; infer_instance

def Given (x v : Var) : Prop :=
  C.InBody F x v ∨ (x ∈ C.guards ∧ C.HeadVar v ∧
    (C.ty v ≠ .agent ∨ C.Creates v ∨ (C.Introductory ∧ x ∈ C.agents ∧ v ∈ C.agents)))
instance (x v) : Decidable (C.Given F x v) := by unfold Given; infer_instance

/-- The variables of the implication. -/
def vars : List Var := (C.head ++ C.body).flatMap
  (fun l => l.agent :: l.args.filterMap (fun | .var x => some x | _ => none)) ++ C.guards

def Initiator (x : Var) : Prop := x ∈ C.agents ∧ ∀ v ∈ C.vars, v ≠ x → C.Given F x v
instance (x) : Decidable (C.Initiator F x) := by unfold Initiator; infer_instance

/-- The agents that `n` edges connect to one of `S`. -/
def reach : ℕ → List Var → List Var
  | 0, S => S
  | n + 1, S => reach n (S ++ C.agents.filter (fun v => decide (v ∉ S ∧ ∃ u ∈ S, C.InBody F u v ∨ C.InBody F v u)))

/-- The conditions, on data, that imply that the implication is well-formed. -/
structure Ok : Prop where
  head : C.head ≠ []
  guards : ∀ x ∈ C.guards, x ∈ C.agents
  agents : ∀ x ∈ C.agents, C.ty x = .agent
  anon : ∀ l ∈ C.head, l.neg = false → FArg.any ∉ l.args
  refl : ∀ l ∈ C.head ++ C.body, FRefl F l.pred →
    l.args.length = 1 ∧ ∀ u ∈ l.args, u.IsVar fun v => C.ty v = .agent
  prim : ∀ l ∈ C.head, FPrim F l.pred
  self : ∀ l ∈ C.head, FRefl F l.pred → l.args ≠ [.var l.agent]
  pers : ∀ l ∈ C.head, l.neg = true → l.pred ≠ "undertake"
  w2 : ∀ l ∈ C.head, l.neg = true → FArg.any ∉ l.args → ({ l with neg := false } : FLit) ∈ C.body
  w4 : ∀ l ∈ C.body, FComp F l.pred → FArg.any ∉ l.args
  w5 : C.guards = [] → (∀ x ∈ C.agents, ∃ l ∈ C.head, l.agent = x) ∧
    ((∃ l ∈ C.head, l.neg = false ∧ ({ l with neg := true } : FLit) ∈ C.body) ∨
      (∃ l ∈ C.head, l.neg = true ∧ ({ l with neg := false } : FLit) ∈ C.body ∧ FArg.any ∉ l.args ∧
        ∀ l' ∈ C.head, l'.neg = false → l'.pred ≠ l.pred))
  w7 : (∃ x ∈ C.agents, C.Initiator F x) ∧ (C.guards ≠ [] → ∃ x ∈ C.guards, C.Initiator F x)
  w8 : ∀ l ∈ C.head, l.neg = false → ∀ a ∈ l.args, a.IsVar fun v => C.ty v = .agent →
    v ∈ C.agents ∨ ∃ u ∈ C.agents, C.InBody F u v
  w9 : (∀ u ∈ C.agents, ∀ v ∈ C.agents, v ∈ C.reach F C.agents.length [u]) ∨
    (∀ u ∈ C.agents, ∃ w ∈ C.reach F C.agents.length [u], w ∈ C.guards ∨ C.Creates w)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance : Decidable (C.Ok F) := decidable_of_iff
  ((C.head ≠ [] ∧ (∀ x ∈ C.guards, x ∈ C.agents) ∧ (∀ x ∈ C.agents, C.ty x = .agent) ∧
    (∀ l ∈ C.head, l.neg = false → FArg.any ∉ l.args) ∧
    (∀ l ∈ C.head ++ C.body, FRefl F l.pred →
      l.args.length = 1 ∧ ∀ u ∈ l.args, u.IsVar fun v => C.ty v = .agent) ∧
    (∀ l ∈ C.head, FPrim F l.pred) ∧ (∀ l ∈ C.head, FRefl F l.pred → l.args ≠ [.var l.agent]) ∧
    (∀ l ∈ C.head, l.neg = true → l.pred ≠ "undertake")) ∧
    (∀ l ∈ C.head, l.neg = true → FArg.any ∉ l.args → ({ l with neg := false } : FLit) ∈ C.body) ∧
    (∀ l ∈ C.body, FComp F l.pred → FArg.any ∉ l.args) ∧
    (C.guards = [] → (∀ x ∈ C.agents, ∃ l ∈ C.head, l.agent = x) ∧
      ((∃ l ∈ C.head, l.neg = false ∧ ({ l with neg := true } : FLit) ∈ C.body) ∨
        (∃ l ∈ C.head, l.neg = true ∧ ({ l with neg := false } : FLit) ∈ C.body ∧ FArg.any ∉ l.args ∧
          ∀ l' ∈ C.head, l'.neg = false → l'.pred ≠ l.pred))) ∧
    ((∃ x ∈ C.agents, C.Initiator F x) ∧ (C.guards ≠ [] → ∃ x ∈ C.guards, C.Initiator F x)) ∧
    (∀ l ∈ C.head, l.neg = false → ∀ a ∈ l.args, a.IsVar fun v => C.ty v = .agent →
      v ∈ C.agents ∨ ∃ u ∈ C.agents, C.InBody F u v) ∧
    ((∀ u ∈ C.agents, ∀ v ∈ C.agents, v ∈ C.reach F C.agents.length [u]) ∨
      (∀ u ∈ C.agents, ∃ w ∈ C.reach F C.agents.length [u], w ∈ C.guards ∨ C.Creates w)))
  ⟨fun ⟨⟨a, b, c, d, e, f, g, h⟩, i, j, k, l, m, n⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩,
   fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ => ⟨⟨a, b, c, d, e, f, g, h⟩, i, j, k, l, m, n⟩⟩

end FImp

/-! ## The data and the implications -/

theorem toPred_inj {T : String} : Function.Injective (toPred T) := by
  intro s s' h
  unfold toPred at h
  split_ifs at h <;> simp_all

theorem FArg.tm_inj : Function.Injective FArg.tm := by
  intro a b h
  cases a <;> cases b <;> simp_all [FArg.tm]

theorem FLit.lit_inj {T : String} : Function.Injective (FLit.lit T) := by
  rintro ⟨n, a, p, ts⟩ ⟨n', a', p', ts'⟩ h
  simp only [FLit.lit, Lit.mk.injEq, Atom.mk.injEq] at h
  obtain ⟨rfl, rfl, h1, h2⟩ := h
  rw [toPred_inj h1, List.map_injective_iff.2 FArg.tm_inj h2]

@[simp] theorem FLit.lit_neg {T : String} {l : FLit} : (l.lit T).neg = l.neg := rfl
@[simp] theorem FLit.lit_agent {T : String} {l : FLit} : (l.lit T).agent = l.agent := rfl
@[simp] theorem FLit.lit_pred {T : String} {l : FLit} : (l.lit T).atom.pred = toPred T l.pred := rfl
@[simp] theorem FLit.lit_args {T : String} {l : FLit} : (l.lit T).atom.args = l.args.map FArg.tm := rfl

theorem occurs_tm {a : FArg} {v : Option Var} :
    a.tm.Occurs v ↔ (v = none ∧ a = .any) ∨ ∃ x, v = some x ∧ a = .var x := by
  cases a <;> cases v <;> simp [FArg.tm, eq_comm]

theorem occurs_some {l : FLit} {T : String} {x : Var} :
    (∃ t ∈ (l.lit T).atom.args, t.Occurs (some x)) ↔ FArg.var x ∈ l.args := by
  simp [occurs_tm]

theorem occurs_none {l : FLit} {T : String} :
    (∀ t ∈ (l.lit T).atom.args, ¬ t.Occurs none) ↔ FArg.any ∉ l.args := by
  simp only [FLit.lit_args, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, occurs_tm]
  exact ⟨fun h h' => h _ h' (Or.inl ⟨trivial, rfl⟩), fun h a ha e => by
    rcases e with ⟨-, rfl⟩ | ⟨x, e, -⟩
    · exact h ha
    · cases e⟩

namespace FImp
variable {F : FContract} {C : FImp} {T : String}

theorem mem_head {l : BLit} : l ∈ (C.imp T).head ↔ ∃ f ∈ C.head, f.lit T = l := by simp [imp]
theorem mem_body {l : BLit} : l ∈ (C.imp T).body ↔ ∃ f ∈ C.body, f.lit T = l := by simp [imp]
theorem lit_mem_head {f : FLit} : f.lit T ∈ (C.imp T).head ↔ f ∈ C.head := by
  rw [mem_head]; exact ⟨fun ⟨g, h, e⟩ => FLit.lit_inj e ▸ h, fun h => ⟨f, h, rfl⟩⟩
theorem lit_mem_body {f : FLit} : f.lit T ∈ (C.imp T).body ↔ f ∈ C.body := by
  rw [mem_body]; exact ⟨fun ⟨g, h, e⟩ => FLit.lit_inj e ▸ h, fun h => ⟨f, h, rfl⟩⟩

theorem mem_agents {x : Var} : x ∈ (C.imp T).agents ↔ x ∈ C.agents := by
  simp only [Imp.agents, Set.mem_ofPred_eq, mem_head, mem_body, agents, List.mem_map, List.mem_append]
  constructor
  · rintro (⟨_, ⟨f, h, rfl⟩, rfl⟩ | ⟨_, ⟨f, h, rfl⟩, rfl⟩)
    · exact ⟨f, Or.inl h, rfl⟩
    · exact ⟨f, Or.inr h, rfl⟩
  · rintro ⟨f, h | h, rfl⟩
    · exact Or.inl ⟨_, ⟨f, h, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨f, h, rfl⟩, rfl⟩

theorem mem_headVars {x : Var} : x ∈ (C.imp T).headVars ↔ C.HeadVar x := by
  simp only [Imp.headVars, Set.mem_ofPred_eq, mem_head, HeadVar]
  constructor
  · rintro ⟨_, ⟨f, h, rfl⟩, h1⟩; exact ⟨f, h, h1.imp id occurs_some.1⟩
  · rintro ⟨f, h, h1⟩; exact ⟨_, ⟨f, h, rfl⟩, h1.imp id occurs_some.2⟩

theorem mem_bodyVars {x : Var} : x ∈ (C.imp T).bodyVars ↔ C.BodyVar x := by
  simp only [Imp.bodyVars, Set.mem_ofPred_eq, mem_body, BodyVar]
  constructor
  · rintro ⟨_, ⟨f, h, rfl⟩, h1⟩; exact ⟨f, h, h1.imp id occurs_some.1⟩
  · rintro ⟨f, h, h1⟩; exact ⟨_, ⟨f, h, rfl⟩, h1.imp id occurs_some.2⟩

theorem mem_vars {x : Var} : x ∈ (C.imp T).vars ↔ x ∈ C.vars := by
  have h : ∀ l : FLit, x ∈ l.agent :: l.args.filterMap (fun | .var x => some x | _ => none) ↔
      l.agent = x ∨ FArg.var x ∈ l.args := by
    intro l
    simp only [List.mem_cons, List.mem_filterMap, eq_comm (a := x)]
    refine or_congr Iff.rfl ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨a, h, e⟩
    cases a <;> simp_all
  simp only [Imp.vars, Set.mem_union, mem_headVars, mem_bodyVars, vars, List.mem_append, List.mem_flatMap,
    HeadVar, BodyVar, h, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨l, h1, h2⟩ | ⟨l, h1, h2⟩) | h1)
    · exact Or.inl ⟨l, Or.inl h1, h2⟩
    · exact Or.inl ⟨l, Or.inr h1, h2⟩
    · exact Or.inr h1
  · rintro (⟨l, h1 | h1, h2⟩ | h1)
    · exact Or.inl (Or.inl ⟨l, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨l, h1, h2⟩)
    · exact Or.inr h1

theorem creates_iff {x : Var} : (C.imp T).Creates x ↔ C.Creates x := by
  simp only [Imp.Creates, Creates, mem_agents, mem_bodyVars]; rfl

theorem person_lit {x : Var} : (person x).lit T = Imp.personLit x := by
  simp [person, FLit.lit, toPred, Imp.personLit]

theorem introductoryAt_iff {x y : Var} : (C.imp T).IntroductoryAt x y ↔
    x ∈ C.agents ∧ y ∈ C.agents ∧ C.IntroductoryAt x y := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨mem_agents.1 ((h2 x).2 (Or.inl rfl)), mem_agents.1 ((h2 y).2 (Or.inr rfl)), h1,
      fun z hz => (h2 z).1 (mem_agents.2 hz), h3, h4,
      lit_mem_body.1 (by rw [person_lit]; exact (h5 _).2 (Or.inl rfl)),
      lit_mem_body.1 (by rw [person_lit]; exact (h5 _).2 (Or.inr rfl)), fun l hl => ?_,
      fun l hl => h6 _ (lit_mem_head.2 hl), fun l hl e => occurs_some.1 (h7 _ (lit_mem_head.2 hl) e),
      fun l hl e => occurs_some.1 (h8 _ (lit_mem_head.2 hl) e)⟩
    rcases (h5 _).1 (lit_mem_body.2 hl) with h | h
    · exact Or.inl (FLit.lit_inj (h.trans person_lit.symm))
    · exact Or.inr (FLit.lit_inj (h.trans person_lit.symm))
  · rintro ⟨hx, hy, h1, h2, h3, h4, h5, h5', h5'', h6, h7, h8⟩
    refine ⟨h1, fun z => ⟨fun hz => h2 z (mem_agents.1 hz), ?_⟩, h3, h4, fun l => ⟨fun hl => ?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro (rfl | rfl)
      · exact mem_agents.2 hx
      · exact mem_agents.2 hy
    · obtain ⟨f, hf, rfl⟩ := mem_body.1 hl
      rcases h5'' f hf with rfl | rfl
      · exact Or.inl person_lit
      · exact Or.inr person_lit
    · rintro (rfl | rfl)
      · rw [← person_lit (T := T)]; exact lit_mem_body.2 h5
      · rw [← person_lit (T := T)]; exact lit_mem_body.2 h5'
    · intro l hl; obtain ⟨f, hf, rfl⟩ := mem_head.1 hl; exact h6 f hf
    · intro l hl e; obtain ⟨f, hf, rfl⟩ := mem_head.1 hl; exact occurs_some.2 (h7 f hf e)
    · intro l hl e; obtain ⟨f, hf, rfl⟩ := mem_head.1 hl; exact occurs_some.2 (h8 f hf e)

theorem introductory_iff : (C.imp T).Introductory ↔ C.Introductory := by
  simp only [Imp.Introductory, Introductory, introductoryAt_iff]
  exact ⟨fun ⟨x, y, h1, h2, h3⟩ => ⟨x, h1, y, h2, h3⟩, fun ⟨x, h1, y, h2, h3⟩ => ⟨x, y, h1, h2, h3⟩⟩

end FImp

/-! ## The declarations -/

namespace FContract
variable {F : FContract}

/-- The two implications have the same head, the same body and the same guards, as sets. -/
def _root_.Grassroots.CSSN.FImp.SameParts (C D : FImp) : Prop :=
  ((∀ l ∈ C.head, l ∈ D.head) ∧ ∀ l ∈ D.head, l ∈ C.head) ∧ ((∀ l ∈ C.body, l ∈ D.body) ∧ ∀ l ∈ D.body, l ∈ C.body) ∧
    (∀ x ∈ C.guards, x ∈ D.guards) ∧ ∀ x ∈ D.guards, x ∈ C.guards

instance (C D : FImp) : Decidable (C.SameParts D) := by unfold FImp.SameParts; infer_instance

/-- The conditions, on data, that imply that the contract is well-formed. -/
structure Ok (F : FContract) : Prop where
  text : F.text ≠ "Identity"
  names : ∀ d ∈ F.decls, d.pred ≠ "person" ∧ d.pred ≠ "undertake"
  nodup : (F.decls.map FDecl.pred).Nodup
  decl : ∀ d ∈ F.decls, d.computable = true → d.reflexive = false
  /-- Each named act has one implication, by C3 of the Calculus. -/
  acts : (F.acts.map fun a => (a.originContract, a.originName)).Nodup
  /-- Each implication, its head, its body and its guards, has one origin, by C3 of the Calculus. -/
  once : ∀ a ∈ F.acts, ∀ b ∈ F.acts, a.imp.SameParts b.imp →
    a.originContract = b.originContract ∧ a.originName = b.originName
  imps : ∀ a ∈ F.acts, a.imp.Ok F
  preds : ∀ a ∈ F.acts, ∀ l ∈ a.imp.head ++ a.imp.body, l.pred ∈ "person" :: "undertake" :: F.decls.map FDecl.pred
  origin : ∀ a ∈ F.acts, (∀ l ∈ a.originImp.head, l ∈ a.imp.head) ∧ (∀ l ∈ a.originImp.body, l ∈ a.imp.body) ∧
    (∀ x ∈ a.originImp.guards, x ∈ a.imp.guards) ∧
    (∀ x ∈ a.originImp.agents, a.imp.Creates x ↔ a.originImp.Creates x) ∧
    (∀ v ∈ a.imp.one, v ∈ a.originImp.one) ∧ (∀ v ∈ a.originImp.one, v ∈ a.imp.one)
  intro : ∀ a ∈ F.acts, a.imp.Introductory ∨ a.originImp.Introductory → a.originImp = a.imp
  c4 : ∀ a ∈ F.acts, ∀ l ∈ a.imp.head, l.pred ≠ "person" ∧ (l.neg = false → l.pred = "undertake" →
    (l.args.length = 1 ∧ ∀ u ∈ l.args, u.isVariable = true ∧ u.IsVar fun v => a.imp.ty v = .contract) ∧
    (l.agent ∉ a.imp.guards ∧ ∀ y ∈ a.imp.guards, (l.agent, y) ∉ a.imp.one ∧ (y, l.agent) ∉ a.imp.one) ∧
    a.imp.guards ≠ [])

theorem mem_set {G : Contract TS} : G ∈ F.set ↔ G = identity ∨ G = F.contract := by
  simp [FContract.set]

theorem toPred_decl (h : F.Ok) {d : FDecl} (hd : d ∈ F.decls) : toPred F.text d.pred = Pred.decl F.text d.pred := by
  obtain ⟨h1, h2⟩ := h.names d hd
  simp [toPred, h1, h2]

theorem sig_primitive (h : F.Ok) {s : String} :
    (sig F.set).primitive (toPred F.text s) ↔ FImp.FPrim F s := by
  constructor
  · rintro (h1 | h1 | ⟨G, hG, d, hd, h1, h2, h3⟩)
    · exact Or.inl (toPred_inj (h1.trans (by simp [toPred])))
    · exact Or.inr (Or.inl (toPred_inj (h1.trans (by simp [toPred]))))
    · rcases mem_set.1 hG with rfl | rfl
      · simp only [identity, List.mem_singleton] at hd
        subst hd
        exact Or.inl (toPred_inj (h1.symm.trans (by simp [toPred])))
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
        exact Or.inr (Or.inr ⟨e, he, h2, toPred_inj ((toPred_decl h he).trans h1)⟩)
  · rintro (rfl | rfl | ⟨d, hd, h1, rfl⟩)
    · exact Or.inl (by simp [toPred])
    · exact Or.inr (Or.inl (by simp [toPred]))
    · exact Or.inr (Or.inr ⟨F.contract, mem_set.2 (Or.inr rfl), _, List.mem_map_of_mem hd,
        (toPred_decl h hd).symm, h1, rfl⟩)

theorem sig_computable (h : F.Ok) {s : String} :
    (sig F.set).computable (toPred F.text s) ↔ FImp.FComp F s := by
  constructor
  · rintro ⟨G, hG, d, hd, h1, h2⟩
    rcases mem_set.1 hG with rfl | rfl
    · simp only [identity, List.mem_singleton] at hd
      subst hd
      cases h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      exact ⟨e, he, h2, toPred_inj ((toPred_decl h he).trans h1)⟩
  · rintro ⟨d, hd, h1, rfl⟩
    exact ⟨F.contract, mem_set.2 (Or.inr rfl), _, List.mem_map_of_mem hd, (toPred_decl h hd).symm, h1⟩

theorem sig_reflexive (h : F.Ok) {s : String} :
    (sig F.set).reflexive (toPred F.text s) ↔ FImp.FRefl F s := by
  constructor
  · rintro ⟨G, hG, d, hd, h1, h2⟩
    rcases mem_set.1 hG with rfl | rfl
    · simp only [identity, List.mem_singleton] at hd
      subst hd
      cases h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      exact ⟨e, he, h2, toPred_inj ((toPred_decl h he).trans h1)⟩
  · rintro ⟨d, hd, h1, rfl⟩
    exact ⟨F.contract, mem_set.2 (Or.inr rfl), _, List.mem_map_of_mem hd, (toPred_decl h hd).symm, h1⟩

theorem sig_persistent {φ : Pred} : (sig F.set).persistent φ ↔ φ = Pred.undertake := by
  constructor
  · rintro (h1 | ⟨G, hG, d, hd, h1, h2⟩)
    · exact h1
    · rcases mem_set.1 hG with rfl | rfl
      · simp only [identity, List.mem_singleton] at hd
        subst hd
        cases h2
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
        cases h2
  · exact Or.inl

theorem sig_functional {φ : Pred} : ¬ (sig F.set).functional φ := by
  rintro ⟨G, hG, d, hd, h1, h2⟩
  rcases mem_set.1 hG with rfl | rfl
  · simp only [identity, List.mem_singleton] at hd
    subst hd
    cases h2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    cases h2

theorem sig_counted {φ : Pred} : ¬ (sig F.set).counted φ := by
  rintro ⟨G, hG, d, hd, h1, h2⟩
  rcases mem_set.1 hG with rfl | rfl
  · simp only [identity, List.mem_singleton] at hd
    subst hd
    cases h2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    cases h2

theorem sig_clause {φ : Pred} {cl : Clause TS} : ¬ (sig F.set).clause φ cl := by
  rintro ⟨G, hG, d, hd, h1, h2⟩
  rcases mem_set.1 hG with rfl | rfl
  · simp only [identity, List.mem_singleton] at hd
    subst hd
    cases h2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    cases h2

end FContract

/-! ## Well-formed implications -/

namespace FImp
variable {F : FContract} {C : FImp} (hF : F.Ok)
include hF

theorem inPrimBodyAtomOf_iff {x v : Var} :
    (C.imp F.text).InPrimBodyAtomOf (sig F.set) x v ↔ C.InBody F x v := by
  constructor
  · rintro ⟨l, ⟨h1, h2, h3, h4⟩, h5⟩
    obtain ⟨f, hf, rfl⟩ := mem_body.1 h1
    exact ⟨f, hf, h2, h3, (FContract.sig_primitive hF).1 h4, occurs_some.1 h5⟩
  · rintro ⟨f, hf, h2, h3, h4, h5⟩
    exact ⟨f.lit F.text, ⟨lit_mem_body.2 hf, h2, h3, (FContract.sig_primitive hF).2 h4⟩, occurs_some.2 h5⟩

theorem givenBy_of {x v : Var} (h : C.Given F x v) : (C.imp F.text).GivenBy (sig F.set) x v := by
  rcases h with h | ⟨h1, h2, h3⟩
  · obtain ⟨l, h1, t, h2, h3⟩ := (inPrimBodyAtomOf_iff hF).2 h
    exact .body h1 h2 h3
  · refine .head h1 (mem_headVars.2 h2) ?_
    rcases h3 with h3 | h3 | ⟨h3, h4, h5⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl (creates_iff.2 h3))
    · exact Or.inr (Or.inr ⟨C.imp F.text, introductory_iff.2 h3, Imp.Augments.refl _, mem_agents.2 h4,
        mem_agents.2 h5⟩)

theorem initiator_of {x : Var} (h : C.Initiator F x) : (C.imp F.text).Initiator (sig F.set) x :=
  ⟨mem_agents.2 h.1, fun v hv hne => givenBy_of hF (h.2 v (mem_vars.1 hv) hne)⟩

theorem reach_connected {u : Var} {n : ℕ} : ∀ {S : List Var}, (∀ v ∈ S, v ∈ C.agents ∧
    (C.imp F.text).Connected (sig F.set) u v) → ∀ v ∈ C.reach F n S,
      v ∈ C.agents ∧ (C.imp F.text).Connected (sig F.set) u v := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro S hS
    refine ih fun v hv => ?_
    rcases List.mem_append.1 hv with h | h
    · exact hS v h
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      simp only [decide_eq_true_eq] at h2
      obtain ⟨h2, w, hw, h3⟩ := h2
      refine ⟨h1, (hS w hw).2.tail ?_⟩
      have hne : w ≠ v := fun e => h2 (e ▸ hw)
      rcases h3 with h3 | h3
      · exact Or.inl ⟨mem_agents.2 (hS w hw).1, mem_agents.2 h1, hne, (inPrimBodyAtomOf_iff hF).2 h3⟩
      · exact Or.inr ⟨mem_agents.2 h1, mem_agents.2 (hS w hw).1, hne.symm, (inPrimBodyAtomOf_iff hF).2 h3⟩

/-- An implication with these conditions is well-formed. -/
theorem Ok.wellFormed (h : C.Ok F) : (C.imp F.text).WellFormed (sig F.set) where
  form := by
    refine ⟨fun e => h.head (List.map_eq_nil_iff.1 e), fun x hx => mem_agents.2 (h.guards x hx),
      fun x hx => h.agents x (mem_agents.1 hx), fun l hl hn => ?_⟩
    obtain ⟨f, hf, rfl⟩ := mem_head.1 hl
    exact occurs_none.2 (h.anon f hf hn)
  typed := by
    refine fun l hl => ⟨fun hc => absurd hc FContract.sig_counted, fun hr => ?_⟩
    obtain ⟨f, hf, rfl⟩ : ∃ f ∈ C.head ++ C.body, f.lit F.text = l := by
      rcases hl with hl | hl
      · obtain ⟨f, hf, e⟩ := mem_head.1 hl; exact ⟨f, List.mem_append_left _ hf, e⟩
      · obtain ⟨f, hf, e⟩ := mem_body.1 hl; exact ⟨f, List.mem_append_right _ hf, e⟩
    obtain ⟨h1, h2⟩ := h.refl f hf ((FContract.sig_reflexive hF).1 hr)
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h1
    refine ⟨a.tm, by simp [ha], fun v hv => ?_⟩
    have := h2 a (by simp [ha])
    cases a <;> simp_all [FArg.tm, FArg.IsVar, imp, TS]
  w1 := by
    refine ⟨fun l hl => ?_, fun l hl hr => ?_, fun l hl hn hp => ?_⟩ <;> obtain ⟨f, hf, rfl⟩ := mem_head.1 hl
    · exact (FContract.sig_primitive hF).2 (h.prim f hf)
    · intro e
      refine h.self f hf ((FContract.sig_reflexive hF).1 hr) (List.map_injective_iff.2 FArg.tm_inj ?_)
      exact e
    · exact h.pers f hf hn (toPred_inj ((FContract.sig_persistent.1 hp).trans (by simp [toPred])))
  w2 := by
    intro l hl hn ha
    obtain ⟨f, hf, rfl⟩ := mem_head.1 hl
    exact lit_mem_body.2 (h.w2 f hf hn (occurs_none.1 ha))
  w3 := ⟨fun _ _ _ hf => absurd hf FContract.sig_functional,
    fun _ _ _ _ _ _ _ hc => absurd hc FContract.sig_counted⟩
  w4 := by
    refine ⟨fun l hl hc => ?_, fun _ _ _ hc => absurd hc FContract.sig_clause⟩
    obtain ⟨f, hf, rfl⟩ := mem_body.1 hl
    exact occurs_none.2 (h.w4 f hf ((FContract.sig_computable hF).1 hc))
  w5 := by
    intro hg
    obtain ⟨h1, h2⟩ := h.w5 hg
    refine ⟨fun x hx => ?_, h2.imp ?_ ?_⟩
    · obtain ⟨f, hf, e⟩ := h1 x (mem_agents.1 hx)
      exact ⟨_, lit_mem_head.2 hf, e⟩
    · rintro ⟨f, hf, h3, h4⟩
      refine ⟨_, lit_mem_head.2 hf, h3, _, lit_mem_body.2 h4, rfl, rfl, rfl, ?_⟩
      obtain ⟨us, hus⟩ := exists_eq_map_some_list (occurs_none (T := F.text).2 (h.anon f hf h3))
      refine ⟨us, hus, ?_⟩
      show List.Forall₂ Tm.IsInstance (f.lit F.text).atom.args us
      rw [hus, List.forall₂_map_left_iff]
      exact List.forall₂_same.2 fun t _ => Tm.isInstance_map_some t
    · rintro ⟨f, hf, h3, h4, h5, h6⟩
      refine ⟨_, lit_mem_head.2 hf, h3, lit_mem_body.2 h4, fun l' hl' hn _ hc => ?_,
        fun _ => occurs_none.2 h5⟩
      obtain ⟨f', hf', rfl⟩ := mem_head.1 hl'
      exact h6 f' hf' hn (toPred_inj hc.1.symm)
  w6 := fun _ _ _ => trivial
  w7 := by
    by_cases hg : C.guards = []
    · exact h.w7.1.imp fun x hx => ⟨initiator_of hF hx.2, fun h => absurd hg h⟩
    · exact (h.w7.2 hg).imp fun x hx => ⟨initiator_of hF hx.2, fun _ => hx.1⟩
  w8 := by
    intro l hl hn t ht v hv hty
    obtain ⟨f, hf, rfl⟩ := mem_head.1 hl
    have := h.w8 f hf hn _ (occurs_some.1 ⟨t, ht, hv⟩) hty
    exact this.imp mem_agents.2 fun ⟨u, _, h1⟩ => ⟨u, (inPrimBodyAtomOf_iff hF).2 h1⟩
  w9 := by
    have key : ∀ u ∈ C.agents, ∀ v ∈ C.reach F C.agents.length [u],
        (C.imp F.text).Connected (sig F.set) u v := fun u hu v hv =>
      (reach_connected hF (u := u) (fun w hw => by
        rw [List.mem_singleton] at hw; subst hw; exact ⟨hu, .refl⟩) v hv).2
    refine h.w9.imp (fun h1 u hu v hv => ?_) (fun h1 u hu => ?_)
    · exact key u (mem_agents.1 hu) v (h1 u (mem_agents.1 hu) v (mem_agents.1 hv))
    · obtain ⟨w, hw, h2⟩ := h1 u (mem_agents.1 hu)
      exact ⟨w, key u (mem_agents.1 hu) w hw, h2.imp id creates_iff.2⟩

end FImp

/-! ## Well-formed contracts -/

namespace FContract
variable {F : FContract} (hF : F.Ok)

/-- The conditions on an act. -/
def ActOk (F : FContract) (a : FAct) : Prop :=
  a.imp.Ok F ∧
  (∀ l ∈ a.imp.head ++ a.imp.body, l.pred ∈ "person" :: "undertake" :: F.decls.map FDecl.pred) ∧
  ((∀ l ∈ a.originImp.head, l ∈ a.imp.head) ∧ (∀ l ∈ a.originImp.body, l ∈ a.imp.body) ∧
    (∀ x ∈ a.originImp.guards, x ∈ a.imp.guards) ∧
    (∀ x ∈ a.originImp.agents, a.imp.Creates x ↔ a.originImp.Creates x) ∧
    (∀ v ∈ a.imp.one, v ∈ a.originImp.one) ∧ (∀ v ∈ a.originImp.one, v ∈ a.imp.one)) ∧
  (a.imp.Introductory ∨ a.originImp.Introductory → a.originImp = a.imp) ∧
  ∀ l ∈ a.imp.head, l.pred ≠ "person" ∧ (l.neg = false → l.pred = "undertake" →
    (l.args.length = 1 ∧ ∀ u ∈ l.args, u.isVariable = true ∧ u.IsVar fun v => a.imp.ty v = .contract) ∧
    (l.agent ∉ a.imp.guards ∧ ∀ y ∈ a.imp.guards, (l.agent, y) ∉ a.imp.one ∧ (y, l.agent) ∉ a.imp.one) ∧
    a.imp.guards ≠ [])
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4000 in
instance (a) : Decidable (ActOk F a) := by unfold ActOk; infer_instance

instance : Decidable F.Ok := decidable_of_iff
  (F.text ≠ "Identity" ∧ (∀ d ∈ F.decls, d.pred ≠ "person" ∧ d.pred ≠ "undertake") ∧
    (F.decls.map FDecl.pred).Nodup ∧ (∀ d ∈ F.decls, d.computable = true → d.reflexive = false) ∧
    (F.acts.map fun a => (a.originContract, a.originName)).Nodup ∧
    (∀ a ∈ F.acts, ∀ b ∈ F.acts, a.imp.SameParts b.imp →
      a.originContract = b.originContract ∧ a.originName = b.originName) ∧ ∀ a ∈ F.acts, ActOk F a)
  ⟨fun ⟨h1, h2, h3, h4, h6, h7, h5⟩ => ⟨h1, h2, h3, h4, h6, h7, fun a ha => (h5 a ha).1, fun a ha => (h5 a ha).2.1,
      fun a ha => (h5 a ha).2.2.1, fun a ha => (h5 a ha).2.2.2.1, fun a ha => (h5 a ha).2.2.2.2⟩,
    fun h => ⟨h.text, h.names, h.nodup, h.decl, h.acts, h.once, fun a ha => ⟨h.imps a ha, h.preds a ha, h.origin a ha,
      h.intro a ha, h.c4 a ha⟩⟩⟩

include hF

theorem hasPred {a : FAct} (ha : a ∈ F.acts) {l : FLit} (hl : l ∈ a.imp.head ++ a.imp.body) :
    F.contract.HasPred F.set (toPred F.text l.pred) ∨ toPred F.text l.pred = Pred.undertake := by
  have h := hF.preds a ha l hl
  simp only [List.mem_cons, List.mem_map] at h
  rcases h with h | h | ⟨d, hd, h⟩
  · exact Or.inl (Or.inr ⟨identity, ⟨mem_set.2 (Or.inl rfl), List.mem_singleton_self _⟩, _,
      List.mem_singleton_self _, by simp [h, toPred]⟩)
  · exact Or.inr (by simp [h, toPred])
  · exact Or.inl (Or.inl ⟨_, List.mem_map_of_mem hd, by rw [← h, toPred_decl hF hd]; rfl⟩)

omit hF in
theorem names_eq {G : Contract TS} (hG : G ∈ F.set) {T name : String}
    (h : G.HasPred F.set (Pred.decl T name)) : T = F.text := by
  have key : ∀ K ∈ F.set, K.Declares (Pred.decl T name) → T = F.text := by
    rintro K hK ⟨d, hd, e⟩
    rcases mem_set.1 hK with rfl | rfl
    · simp only [identity, List.mem_singleton] at hd
      subst hd
      cases e
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hd
      injection e with h1 h2
      exact h1.symm
  rcases h with h | ⟨K, hK, h⟩
  · exact key G hG h
  · exact key K hK.1 h

theorem wf_identity : identity.WellFormed F.set where
  imps := by intro n hn; simp [identity] at hn
  decls := by simp [Contract.DeclForm, identity]
  clauses := by simp [identity]
  c1 := by simp [Contract.C1, identity]
  c2 := by simp [Contract.C2, identity, Contract.Declares]
  c3 := by
    refine ⟨?_, ?_, ?_, ?_, fun T T' name h h' =>
      (names_eq (mem_set.2 (Or.inl rfl)) h).trans (names_eq (mem_set.2 (Or.inl rfl)) h').symm,
      by simp [identity]⟩
    · intro n hn; simp [identity] at hn
    · intro n hn; simp [identity] at hn
    · intro n hn; simp [identity] at hn
    · intro d hd hp; simp [identity] at hd; subst hd; simp at hp
  c4 := by intro n hn; simp [identity] at hn

theorem wf_contract : F.contract.WellFormed F.set where
  imps := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
    exact (hF.imps a ha).wellFormed hF
  decls := by
    refine ⟨fun d hd => ?_, fun d hd d' hd' h => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hd
      exact ⟨fun h => ⟨hF.decl f hf h, rfl, rfl, rfl⟩, fun h => absurd rfl h, (fun h => by cases h),
        Or.inr ⟨_, rfl⟩⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hd
      obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hd'
      injection h with h1 h2
      rw [List.inj_on_of_nodup_map hF.nodup hf hf' h2]
  clauses := by
    intro d hd cl h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hd
    cases h
  c1 := by
    refine ⟨fun n hn => ?_, fun d hd cl h => ?_, fun n hn => Or.inl fun l hl => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · obtain ⟨f, hf, rfl⟩ := FImp.mem_head.1 hl
        exact hasPred hF ha (List.mem_append_left _ hf)
      · obtain ⟨f, hf, rfl⟩ := FImp.mem_body.1 hl
        exact hasPred hF ha (List.mem_append_right _ hf)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hd
      cases h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      obtain ⟨f, hf, rfl⟩ := FImp.mem_head.1 hl
      have h := hF.preds a ha f (List.mem_append_left _ hf)
      simp only [List.mem_cons, List.mem_map] at h
      rcases h with h | h | ⟨d, hd, h⟩
      · exact absurd h (hF.c4 a ha f hf).1
      · exact Or.inr (by simp [h, toPred])
      · exact Or.inl ⟨_, List.mem_map_of_mem hd, by rw [FLit.lit_pred, ← h, toPred_decl hF hd]; rfl⟩
  c2 := by
    refine ⟨fun d hd h => ?_, Or.inr ⟨?_, by simp [contract]⟩⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hd
      cases h
    · rintro ⟨d, hd, h⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hd
      cases h
  c3 := by
    refine ⟨fun n hn => ?_, fun n hn h => ?_, ?_, fun d hd _ => ?_, fun T T' name h h' =>
      (names_eq (mem_set.2 (Or.inr rfl)) h).trans (names_eq (mem_set.2 (Or.inr rfl)) h').symm,
      fun n hn m hm e => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF.origin a ha
      refine ⟨⟨fun l hl => ?_, fun l hl => ?_, h3, fun x hx => ?_⟩, fun v => ⟨h5 v, h6 v⟩⟩
      · obtain ⟨f, hf, rfl⟩ := FImp.mem_head.1 hl
        exact FImp.lit_mem_head.2 (h1 f hf)
      · obtain ⟨f, hf, rfl⟩ := FImp.mem_body.1 hl
        exact FImp.lit_mem_body.2 (h2 f hf)
      · exact (FImp.creates_iff.trans (h4 x (FImp.mem_agents.1 hx))).trans FImp.creates_iff.symm
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      have := hF.intro a ha (h.imp FImp.introductory_iff.1 FImp.introductory_iff.1)
      show (a.originImp.imp F.text).Same (a.imp.imp F.text)
      rw [this]
      exact .refl _
    · refine Contract.oneNamed_of_names fun n hn m hm hs => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      rw [List.inj_on_of_nodup_map hF.acts ha hb (Prod.ext hs.1 hs.2)]
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hd
      exact ⟨⟨f.origin, f.origin, [⟨Pred.decl f.origin f.pred, false, false, false, false, f.origin, false, none⟩],
        [], []⟩, rfl, f.pred, ⟨_, List.mem_singleton_self _, rfl⟩, F.text, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      have inj : ∀ l l' : List FLit, {k | k ∈ l.map (FLit.lit F.text)} = {k | k ∈ l'.map (FLit.lit F.text)} →
          (∀ f ∈ l, f ∈ l') ∧ ∀ f ∈ l', f ∈ l := fun l l' h => by
        have h' := fun k => Set.ext_iff.1 h k
        simp only [Set.mem_setOf_eq] at h'
        exact ⟨fun f hf => (List.mem_map_of_injective FLit.lit_inj).1 ((h' _).1 (List.mem_map_of_mem hf)),
          fun f hf => (List.mem_map_of_injective FLit.lit_inj).1 ((h' _).2 (List.mem_map_of_mem hf))⟩
      have h3 := fun x => Set.ext_iff.1 (congrArg Parts.guards e) x
      exact hF.once a ha b hb ⟨inj _ _ (congrArg Parts.head e), inj _ _ (congrArg Parts.body e),
        fun x => (h3 x).1, fun x => (h3 x).2⟩
  c4 := by
    intro n hn l hl
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
    obtain ⟨f, hf, rfl⟩ := FImp.mem_head.1 hl
    obtain ⟨h1, h2⟩ := hF.c4 a ha f hf
    refine ⟨fun e => h1 (toPred_inj (e.trans (by simp [toPred]))), fun hn e => ?_⟩
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h2 hn (toPred_inj (e.trans (by simp [toPred])))
    refine ⟨?_, h5, h6⟩
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 h3
    obtain ⟨h7, h8⟩ := h4 u (by simp [hu])
    cases u with
    | var v => exact ⟨Tm.leaf (some v), by simp [hu, FArg.tm], Or.inr ⟨v, rfl, h8⟩⟩
    | any => cases h7
    | str s => cases h7

/-- The contract with Identity is a set of contracts of Definition (Syntax). -/
theorem Ok.wellFormed : ContractSet.WellFormed F.set where
  wf := by
    intro G hG
    rcases mem_set.1 hG with rfl | rfl
    · exact wf_identity hF
    · exact wf_contract hF
  s1 := by
    intro G hG K hK h
    rcases mem_set.1 hG with rfl | rfl <;> rcases mem_set.1 hK with rfl | rfl
    · rfl
    · exact absurd h.symm hF.text
    · exact absurd h hF.text
    · rfl
  s2 := by
    intro G hG T hT
    rcases mem_set.1 hG with rfl | rfl
    · simp [identity] at hT
    · obtain rfl := List.mem_singleton.1 hT
      exact ⟨identity, mem_set.2 (Or.inl rfl), rfl, by simp [identity]⟩
  irrefl := by
    intro G hG
    rcases mem_set.1 hG with rfl | rfl
    · simp [identity]
    · intro h
      exact hF.text (List.mem_singleton.1 h)

omit hF in
/-- The contract is syntactically grassroots if one of its implications is introductory. -/
theorem syntacticallyGrassroots (h : ∃ a ∈ F.acts, a.imp.Introductory) :
    F.contract.SyntacticallyGrassroots F.set := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨F.contract, mem_set.2 (Or.inr rfl), Or.inl rfl, _, List.mem_map_of_mem ha,
    FImp.introductory_iff.2 h⟩

end FContract

end Grassroots.CSSN
