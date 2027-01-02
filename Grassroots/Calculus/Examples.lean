/-
Grassroots Contracts Calculus: the examples of the paper, as theorems.
Identity, Acquaintance and Friendship (Section 1.1 and Appendix A), the implications of
Section 3.1, and a type system and a world for them.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 06c348d1, main.tex,
sections/01b-contract-object.tex, sections/appendix-languages.tex, sections/01f-implementation.tex.
-/
import Grassroots.Calculus.Wards
import Grassroots.Calculus.NoGuard

namespace Grassroots.Calculus.Examples

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Grassroots.Calculus

/-! ## A type system -/

/-- Three types: of the agents, of the contracts, and of the strings. -/
inductive ExTy
  | agent
  | contract
  | data
  deriving DecidableEq

/-- The type system of the examples.  Each of its types has no recursion or parameters, so each
is an answer type. -/
def TS : TypeSystem where
  Ty := ExTy
  overAgents τ := τ = ExTy.agent
  includesAgent τ := τ = ExTy.agent
  answer _ := True
  contract τ := τ = ExTy.contract
  agent := ExTy.agent
  agent_over := rfl
  agent_answer := trivial
  over_includes _ h := h
  count _ := False

/-! ## Identity, Acquaintance and Friendship -/

/-- "with canonical texts `T`, `T'` and `T''`": here three strings stand for them. -/
def TI : String := "Identity"
def TA : String := "Acquaintance"
def TF : String := "Friendship"

/-- "Vocabulary: `x` knows `y` = `knows(x,y)`", of Acquaintance. -/
def knows : Pred := Pred.decl TA "knows"
/-- "Vocabulary: `x` counts `y` as a friend = `friend(x,y)`", of Friendship. -/
def friend : Pred := Pred.decl TF "friend"

/-- The negated body literal `¬x:φ(y)`. -/
def nbAtom (φ : Pred) (x y : Var) : BLit := ⟨true, x, ⟨φ, [Tm.leaf (some y)]⟩⟩
/-- The negated head literal `¬x:φ(y)`. -/
def nhAtom (φ : Pred) (x y : Var) : HLit := ⟨true, x, ⟨φ, [Tm.leaf (some y)]⟩⟩

/-- Acquaint of Acquaintance:1:
"`Alice:knows(Bob), Bob:knows(Alice) ← Alice:person, Bob:person` guarded by `Alice, Bob`." -/
def acquaintI : Imp TS := acquaint TS knows []

/-- Introduce of Acquaintance:2: "Alice may introduce Carol to Bob, with the consent of Bob,
provided Alice is a person, Bob is a person, Carol is a person, Alice and Bob know each other and
Alice knows Carol."  "After `x` introduces `z` to `y`: `y` knows `z`."  By Definition
(Implication of an act) its implication is
`Bob:knows(Carol) ← Alice:person, Bob:person, Carol:person, Alice:knows(Bob), Bob:knows(Alice),
Alice:knows(Carol)` guarded by `Alice, Bob`. -/
def introduce : Imp TS where
  head := [aAtom knows "Bob" "Carol"]
  body := [Imp.personLit "Alice", Imp.personLit "Bob", Imp.personLit "Carol",
    aAtom knows "Alice" "Bob", aAtom knows "Bob" "Alice", aAtom knows "Alice" "Carol"]
  guards := ["Alice", "Bob"]
  ty := fun _ => ExTy.agent

/-- Befriend of Friendship:1: "Alice and Bob may jointly become friends, provided Alice is a
person, Bob is a person and Alice and Bob know each other."  "After `x` and `y` become friends,
which requires that `x` and `y` are not friends: `x` and `y` are friends."  Its implication is
`Alice:friend(Bob), Bob:friend(Alice) ← ¬Alice:friend(Bob), ¬Bob:friend(Alice), Alice:person,
Bob:person, Alice:knows(Bob), Bob:knows(Alice)` guarded by `Alice, Bob`. -/
def befriend : Imp TS where
  head := [aAtom friend "Alice" "Bob", aAtom friend "Bob" "Alice"]
  body := [nbAtom friend "Alice" "Bob", nbAtom friend "Bob" "Alice", Imp.personLit "Alice",
    Imp.personLit "Bob", aAtom knows "Alice" "Bob", aAtom knows "Bob" "Alice"]
  guards := ["Alice", "Bob"]
  ty := fun _ => ExTy.agent

/-- Unfriend of Friendship:2:
"`¬Alice:friend(Bob), ¬Bob:friend(Alice) ← Alice:person, Bob:person, Alice:friend(Bob),
Bob:friend(Alice)` guarded by `Alice`." -/
def unfriend : Imp TS where
  head := [nhAtom friend "Alice" "Bob", nhAtom friend "Bob" "Alice"]
  body := [Imp.personLit "Alice", Imp.personLit "Bob", aAtom friend "Alice" "Bob",
    aAtom friend "Bob" "Alice"]
  guards := ["Alice"]
  ty := fun _ => ExTy.agent

/-- An implication of a contract that is its origin. -/
def own (G name : String) (C : Imp TS) : NamedImp TS := ⟨name, C, G, name, C⟩

/-- Identity.  "Vocabulary: `x` is a person = `person(x)`."  Its one term, Accountability, is an
undertaking, in the natural language, so Identity has no implication. -/
def identity : Contract TS where
  name := "Identity"
  text := TI
  decls := [⟨Pred.person, false, false, false, false, TI, false, none⟩]
  imps := []
  supers := []

/-- Acquaintance.  "Acquaintance is a subcontract of Identity."  "Reflexive: `x` knows `y`." -/
def acquaintance : Contract TS where
  name := "Acquaintance"
  text := TA
  decls := [⟨knows, false, true, false, false, TA, false, none⟩]
  imps := [own "Acquaintance" "Acquaint" acquaintI, own "Acquaintance" "Introduce" introduce]
  supers := [TI]

/-- Friendship.  "Friendship is a subcontract of Acquaintance."  By S2 it is a subcontract of
Identity. -/
def friendship : Contract TS where
  name := "Friendship"
  text := TF
  decls := [⟨friend, false, false, false, false, TF, false, none⟩]
  imps := [own "Friendship" "Befriend" befriend, own "Friendship" "Unfriend" unfriend]
  supers := [TA, TI]

/-- "Let `𝒢` be Identity, Acquaintance and Friendship." -/
def 𝒢 : Set (Contract TS) := {identity, acquaintance, friendship}

/-! ## The declarations of `𝒢` -/

theorem mem_𝒢 {G : Contract TS} : G ∈ 𝒢 ↔ G = identity ∨ G = acquaintance ∨ G = friendship := by
  simp [𝒢]

theorem prim_iff (φ : Pred) : (sig 𝒢).primitive φ ↔
    φ = Pred.person ∨ φ = Pred.undertake ∨ φ = knows ∨ φ = friend := by
  simp only [sig, mem_𝒢]
  constructor
  · rintro (h | h | ⟨G, rfl | rfl | rfl, d, hd, rfl, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals simp [identity, acquaintance, friendship] at hd; subst hd; simp
  · rintro (h | h | rfl | rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨acquaintance, Or.inr (Or.inl rfl), _, List.mem_singleton_self _, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨friendship, Or.inr (Or.inr rfl), _, List.mem_singleton_self _, rfl, rfl, rfl⟩)

theorem not_comp (φ : Pred) : ¬ (sig 𝒢).computable φ := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, acquaintance, friendship] at hd <;> subst hd <;> simp at hc

theorem not_func (φ : Pred) : ¬ (sig 𝒢).functional φ := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, acquaintance, friendship] at hd <;> subst hd <;> simp at hc

theorem not_counted (φ : Pred) : ¬ (sig 𝒢).counted φ := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, acquaintance, friendship] at hd <;> subst hd <;> simp at hc

theorem no_clause (φ : Pred) (cl : Clause TS) : ¬ (sig 𝒢).clause φ cl := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, acquaintance, friendship] at hd <;> subst hd <;> simp at hc

theorem refl_iff (φ : Pred) : (sig 𝒢).reflexive φ ↔ φ = knows := by
  simp only [sig, mem_𝒢]
  constructor
  · rintro ⟨G, rfl | rfl | rfl, d, hd, rfl, hc⟩ <;>
      simp [identity, acquaintance, friendship] at hd <;> subst hd <;> simp at hc ⊢
  · rintro rfl
    exact ⟨acquaintance, Or.inr (Or.inl rfl), _, List.mem_singleton_self _, rfl, rfl⟩

theorem pers_iff (φ : Pred) : (sig 𝒢).persistent φ ↔ φ = Pred.undertake := by
  simp only [sig, mem_𝒢]
  constructor
  · rintro (h | ⟨G, rfl | rfl | rfl, d, hd, rfl, hc⟩)
    · exact h
    all_goals simp [identity, acquaintance, friendship] at hd; subst hd; simp at hc
  · intro h; exact Or.inl h

theorem prim_knows : (sig 𝒢).primitive knows := (prim_iff _).2 (by simp)
theorem prim_friend : (sig 𝒢).primitive friend := (prim_iff _).2 (by simp)
theorem prim_person : (sig 𝒢).primitive Pred.person := Or.inl rfl


/-! ## The implications are well-formed -/

theorem agents_acquaintI {x : Var} : x ∈ acquaintI.agents ↔ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, acquaintI, acquaint, knImp, aAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

theorem agents_introduce {x : Var} :
    x ∈ introduce.agents ↔ x = "Alice" ∨ x = "Bob" ∨ x = "Carol" := by
  simp only [Imp.agents, introduce, aAtom, aAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem agents_befriend {x : Var} : x ∈ befriend.agents ↔ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, befriend, aAtom, aAtom, nbAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

theorem agents_unfriend {x : Var} : x ∈ unfriend.agents ↔ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, unfriend, nhAtom, aAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp


theorem vars_acquaintI {v : Var} (h : v ∈ acquaintI.vars) : v = "Alice" ∨ v = "Bob" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, acquaintI, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit] at h
  tauto

theorem headVars_acquaintI {v : Var} (h : v = "Alice" ∨ v = "Bob") (hne : v ≠ "Alice") : v ∈ acquaintI.headVars := by
  simp [Imp.headVars, acquaintI, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem not_creates_acquaintI (x : Var) : ¬ acquaintI.Creates x := by
  rintro ⟨-, ha, -, hb⟩
  apply hb
  rw [agents_acquaintI] at ha
  simp [Imp.bodyVars, acquaintI, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem vars_introduce {v : Var} (h : v ∈ introduce.vars) : v = "Alice" ∨ v = "Bob" ∨ v = "Carol" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, introduce, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit] at h
  tauto

theorem headVars_introduce {v : Var} (h : v = "Alice" ∨ v = "Bob" ∨ v = "Carol") (hne : v ≠ "Alice") : v ∈ introduce.headVars := by
  simp [Imp.headVars, introduce, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem not_creates_introduce (x : Var) : ¬ introduce.Creates x := by
  rintro ⟨-, ha, -, hb⟩
  apply hb
  rw [agents_introduce] at ha
  simp [Imp.bodyVars, introduce, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem vars_befriend {v : Var} (h : v ∈ befriend.vars) : v = "Alice" ∨ v = "Bob" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, befriend, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit] at h
  tauto

theorem headVars_befriend {v : Var} (h : v = "Alice" ∨ v = "Bob") (hne : v ≠ "Alice") : v ∈ befriend.headVars := by
  simp [Imp.headVars, befriend, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem not_creates_befriend (x : Var) : ¬ befriend.Creates x := by
  rintro ⟨-, ha, -, hb⟩
  apply hb
  rw [agents_befriend] at ha
  simp [Imp.bodyVars, befriend, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem vars_unfriend {v : Var} (h : v ∈ unfriend.vars) : v = "Alice" ∨ v = "Bob" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, unfriend, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit] at h
  tauto

theorem headVars_unfriend {v : Var} (h : v = "Alice" ∨ v = "Bob") (hne : v ≠ "Alice") : v ∈ unfriend.headVars := by
  simp [Imp.headVars, unfriend, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem not_creates_unfriend (x : Var) : ¬ unfriend.Creates x := by
  rintro ⟨-, ha, -, hb⟩
  apply hb
  rw [agents_unfriend] at ha
  simp [Imp.bodyVars, unfriend, acquaintI, acquaint, knImp, aAtom, aAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem _root_.Grassroots.Calculus.Imp.Augments.refl (C : Imp TS) : C.Augments C :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ => Iff.rfl⟩

theorem initiator_acquaintI : acquaintI.Initiator (sig 𝒢) "Alice" := by
  refine ⟨agents_acquaintI.2 (by simp), fun v hv hne => ?_⟩
  exact .head (by simp [acquaintI, acquaint, knImp]) (headVars_acquaintI (vars_acquaintI hv) hne)
    (Or.inr (Or.inr ⟨acquaintI, ⟨_, _, acquaint_introductory knows []⟩, Imp.Augments.refl _,
      agents_acquaintI.2 (by simp), agents_acquaintI.2 (vars_acquaintI hv)⟩))

theorem initiator_introduce : introduce.Initiator (sig 𝒢) "Alice" := by
  refine ⟨agents_introduce.2 (by simp), fun v hv hne => ?_⟩
  rcases vars_introduce hv with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact .body (l := aAtom knows "Alice" "Bob") ⟨by simp [introduce], rfl, rfl, prim_knows⟩
      List.mem_cons_self Tm.Occurs.leaf
  · exact .body (l := aAtom knows "Alice" "Carol") ⟨by simp [introduce], rfl, rfl, prim_knows⟩
      List.mem_cons_self Tm.Occurs.leaf

theorem initiator_befriend : befriend.Initiator (sig 𝒢) "Alice" := by
  refine ⟨agents_befriend.2 (by simp), fun v hv hne => ?_⟩
  obtain rfl := (vars_befriend hv).resolve_left hne
  exact .body (l := aAtom knows "Alice" "Bob") ⟨by simp [befriend], rfl, rfl, prim_knows⟩
      List.mem_cons_self Tm.Occurs.leaf

theorem initiator_unfriend : unfriend.Initiator (sig 𝒢) "Alice" := by
  refine ⟨agents_unfriend.2 (by simp), fun v hv hne => ?_⟩
  obtain rfl := (vars_unfriend hv).resolve_left hne
  exact .body (l := aAtom friend "Alice" "Bob") ⟨by simp [unfriend], rfl, rfl, prim_friend⟩
      List.mem_cons_self Tm.Occurs.leaf

/-- An implication of 𝒢 is typed: no predicate is counted, and `knows` has one argument, a variable
over agents. -/
theorem typed_of {C : Imp TS} (h : ∀ l, l ∈ C.head ∨ l ∈ C.body → l.atom.pred = knows →
    ∃ v, l.atom.args = [Tm.leaf (some v)] ∧ C.ty v = ExTy.agent) : C.Typed (sig 𝒢) := by
  refine fun l hl => ⟨fun hc => absurd hc (not_counted _), fun hr => ?_⟩
  obtain ⟨v, h1, h2⟩ := h l hl ((refl_iff _).1 hr)
  refine ⟨_, h1, fun w hw => ?_⟩
  cases hw
  exact h2

theorem wf_acquaintI : acquaintI.WellFormed (sig 𝒢) where
  form := ⟨by simp [acquaintI, acquaint, knImp], by
    intro x hx; simp [acquaintI, acquaint, knImp] at hx; rw [agents_acquaintI]; exact hx, fun _ _ => rfl, by
    intro l hl _ t ht; simp [acquaintI, acquaint, knImp, aAtom, nhAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp⟩
  typed := typed_of (by
    intro l hl hp
    simp [acquaintI, acquaint, knImp, aAtom, nhAtom, aAtom, nbAtom, Imp.personLit] at hl
    rcases hl with hl | hl <;> (try rcases hl with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨_, rfl, rfl⟩ | (simp [knows, friend] at hp))
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [acquaintI, acquaint, knImp, aAtom] at hl <;>
      rcases hl with rfl | rfl <;> simp [prim_iff, refl_iff, pers_iff, knows]
  w2 := by
    intro l hl hn _; simp [acquaintI, acquaint, knImp, aAtom] at hl; rcases hl with rfl | rfl <;> simp at hn
  w3 := ⟨fun _ _ _ hf => absurd hf (not_func _), fun _ _ _ _ _ _ _ hc => absurd hc (not_counted _)⟩
  w4 := ⟨fun _ _ hc => absurd hc (not_comp _), fun _ _ _ hc => absurd hc (no_clause _ _)⟩
  w5 := fun h => by simp [acquaintI, acquaint, knImp] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨"Alice", initiator_acquaintI, fun _ => by simp [acquaintI, acquaint, knImp]⟩
  w8 := by
    intro l hl _ t ht v hv _
    left
    simp [acquaintI, acquaint, knImp, aAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp at hv <;> subst hv <;>
      rw [agents_acquaintI] <;> simp
  w9 := by
    right
    intro u hu
    rw [agents_acquaintI] at hu
    exact ⟨u, .refl, Or.inl (by simpa [acquaintI, acquaint, knImp] using hu)⟩

theorem wf_introduce : introduce.WellFormed (sig 𝒢) where
  form := ⟨by simp [introduce], by
    intro x hx; simp [introduce] at hx; rw [agents_introduce]; tauto, fun _ _ => rfl, by
    intro l hl _ t ht; simp [introduce, acquaint, knImp, aAtom, nhAtom] at hl
    subst hl; simp at ht; subst ht; simp⟩
  typed := typed_of (by
    intro l hl hp
    simp [introduce, acquaint, knImp, aAtom, nhAtom, aAtom, nbAtom, Imp.personLit] at hl
    rcases hl with hl | hl <;> (try rcases hl with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨_, rfl, rfl⟩ | (simp [knows, friend] at hp))
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [introduce, aAtom] at hl <;>
      subst hl <;> simp [prim_iff, refl_iff, pers_iff, knows]
  w2 := by
    intro l hl hn; simp [introduce, aAtom] at hl; subst hl; simp at hn
  w3 := ⟨fun _ _ _ hf => absurd hf (not_func _), fun _ _ _ _ _ _ _ hc => absurd hc (not_counted _)⟩
  w4 := ⟨fun _ _ hc => absurd hc (not_comp _), fun _ _ _ hc => absurd hc (no_clause _ _)⟩
  w5 := fun h => by simp [introduce] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨"Alice", initiator_introduce, fun _ => by simp [introduce]⟩
  w8 := by
    intro l hl _ t ht v hv _
    left
    simp [introduce, aAtom] at hl
    subst hl
    simp at ht; subst ht; simp at hv; subst hv
    rw [agents_introduce]; simp
  w9 := by
    right
    intro u hu
    rw [agents_introduce] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨_, .refl, Or.inl (by simp [introduce])⟩
    · exact ⟨_, .refl, Or.inl (by simp [introduce])⟩
    · refine ⟨"Alice", .single (Or.inr ⟨agents_introduce.2 (by simp), agents_introduce.2 (by simp),
        by decide, aAtom knows "Alice" "Carol", ⟨by simp [introduce], rfl, rfl, prim_knows⟩, _,
        List.mem_singleton_self _, Tm.Occurs.leaf⟩), Or.inl (by simp [introduce])⟩

theorem wf_befriend : befriend.WellFormed (sig 𝒢) where
  form := ⟨by simp [befriend], by
    intro x hx; simp [befriend] at hx; rw [agents_befriend]; exact hx, fun _ _ => rfl, by
    intro l hl _ t ht; simp [befriend, acquaint, knImp, aAtom, nhAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp⟩
  typed := typed_of (by
    intro l hl hp
    simp [befriend, acquaint, knImp, aAtom, nhAtom, aAtom, nbAtom, Imp.personLit] at hl
    rcases hl with hl | hl <;> (try rcases hl with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨_, rfl, rfl⟩ | (simp [knows, friend] at hp))
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [befriend, aAtom] at hl <;>
      rcases hl with rfl | rfl <;> simp [prim_iff, refl_iff, pers_iff, knows, friend, TA, TF]
  w2 := by
    intro l hl hn; simp [befriend, aAtom] at hl; rcases hl with rfl | rfl <;> simp at hn
  w3 := ⟨fun _ _ _ hf => absurd hf (not_func _), fun _ _ _ _ _ _ _ hc => absurd hc (not_counted _)⟩
  w4 := ⟨fun _ _ hc => absurd hc (not_comp _), fun _ _ _ hc => absurd hc (no_clause _ _)⟩
  w5 := fun h => by simp [befriend] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨"Alice", initiator_befriend, fun _ => by simp [befriend]⟩
  w8 := by
    intro l hl _ t ht v hv _
    left
    simp [befriend, aAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp at hv <;> subst hv <;>
      rw [agents_befriend] <;> simp
  w9 := by
    right
    intro u hu
    rw [agents_befriend] at hu
    exact ⟨u, .refl, Or.inl (by simpa [befriend] using hu)⟩

/-- Unfriend of Friendship:2 is well-formed. -/
theorem wf_unfriend : unfriend.WellFormed (sig 𝒢) where
  form := ⟨by simp [unfriend], by
    intro x hx; simp [unfriend] at hx; rw [agents_unfriend]; exact Or.inl hx, fun _ _ => rfl, by
    intro l hl _ t ht; simp [unfriend, acquaint, knImp, aAtom, nhAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp⟩
  typed := typed_of (by
    intro l hl hp
    simp [unfriend, acquaint, knImp, aAtom, nhAtom, aAtom, nbAtom, Imp.personLit] at hl
    rcases hl with hl | hl <;> (try rcases hl with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact ⟨_, rfl, rfl⟩ | (simp [knows, friend] at hp))
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [unfriend, nhAtom] at hl <;>
      rcases hl with rfl | rfl <;> simp [prim_iff, refl_iff, pers_iff, knows, friend, TA, TF]
  w2 := by
    intro l hl _ _; simp [unfriend, nhAtom] at hl
    rcases hl with rfl | rfl <;> simp [unfriend, aAtom]
  w3 := ⟨fun _ _ _ hf => absurd hf (not_func _), fun _ _ _ _ _ _ _ hc => absurd hc (not_counted _)⟩
  w4 := ⟨fun _ _ hc => absurd hc (not_comp _), fun _ _ _ hc => absurd hc (no_clause _ _)⟩
  w5 := fun h => by simp [unfriend] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨"Alice", initiator_unfriend, fun _ => by simp [unfriend]⟩
  w8 := by
    intro l hl hn
    simp [unfriend, nhAtom] at hl
    rcases hl with rfl | rfl <;> simp at hn
  w9 := by
    right
    intro u hu
    rw [agents_unfriend] at hu
    rcases hu with rfl | rfl
    · exact ⟨_, .refl, Or.inl (by simp [unfriend])⟩
    · refine ⟨"Alice", .single (Or.inr ⟨agents_unfriend.2 (by simp), agents_unfriend.2 (by simp),
        by decide, aAtom friend "Alice" "Bob", ⟨by simp [unfriend], rfl, rfl, prim_friend⟩, _,
        List.mem_singleton_self _, Tm.Occurs.leaf⟩), Or.inl (by simp [unfriend])⟩

/-! ## Introductory implications -/

/-- Acquaint is introductory. -/
theorem acquaintI_introductory : acquaintI.Introductory :=
  ⟨_, _, acquaint_introductory knows []⟩

theorem not_introductory_of_body {C : Imp TS} {l : BLit} (hl : l ∈ C.body)
    (hp : l.atom.pred ≠ Pred.person) : ¬ C.Introductory := by
  rintro ⟨x, y, -, -, -, -, hb, -⟩
  rcases (hb l).1 hl with rfl | rfl <;> exact hp rfl

/-- Introduce is not introductory: its body has `Alice:knows(Bob)`. -/
theorem introduce_not_introductory : ¬ introduce.Introductory :=
  not_introductory_of_body (l := aAtom knows "Alice" "Bob") (by simp [introduce]) (by simp [aAtom, knows])

theorem befriend_not_introductory : ¬ befriend.Introductory :=
  not_introductory_of_body (l := aAtom knows "Alice" "Bob") (by simp [befriend]) (by simp [aAtom, knows])

theorem unfriend_not_introductory : ¬ unfriend.Introductory :=
  not_introductory_of_body (l := aAtom friend "Alice" "Bob") (by simp [unfriend]) (by simp [aAtom, friend])

/-! ## The three contracts are well-formed -/

theorem head_acquaintI {l : HLit} (h : l ∈ acquaintI.head) : l.atom.pred = knows ∧ l.neg = false := by
  simp [acquaintI, acquaint, knImp, aAtom] at h; rcases h with rfl | rfl <;> simp
theorem head_introduce {l : HLit} (h : l ∈ introduce.head) : l.atom.pred = knows ∧ l.neg = false := by
  simp [introduce, aAtom] at h; subst h; simp
theorem head_befriend {l : HLit} (h : l ∈ befriend.head) : l.atom.pred = friend ∧ l.neg = false := by
  simp [befriend, aAtom] at h; rcases h with rfl | rfl <;> simp
theorem head_unfriend {l : HLit} (h : l ∈ unfriend.head) : l.atom.pred = friend ∧ l.neg = true := by
  simp [unfriend, nhAtom] at h; rcases h with rfl | rfl <;> simp

theorem body_acquaintI {l : BLit} (h : l ∈ acquaintI.body) : l.atom.pred = Pred.person := by
  simp [acquaintI, acquaint, knImp, Imp.personLit] at h; rcases h with rfl | rfl <;> simp
theorem body_introduce {l : BLit} (h : l ∈ introduce.body) :
    l.atom.pred = Pred.person ∨ l.atom.pred = knows := by
  simp [introduce, aAtom, Imp.personLit] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem body_befriend {l : BLit} (h : l ∈ befriend.body) :
    l.atom.pred = Pred.person ∨ l.atom.pred = knows ∨ l.atom.pred = friend := by
  simp [befriend, aAtom, nbAtom, Imp.personLit] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem body_unfriend {l : BLit} (h : l ∈ unfriend.body) :
    l.atom.pred = Pred.person ∨ l.atom.pred = friend := by
  simp [unfriend, aAtom, Imp.personLit] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

theorem acq_person : acquaintance.HasPred 𝒢 Pred.person :=
  Or.inr ⟨identity, ⟨mem_𝒢.2 (Or.inl rfl), by simp [acquaintance, identity]⟩, _,
    List.mem_singleton_self _, rfl⟩
theorem acq_knows : acquaintance.Declares knows := ⟨_, List.mem_singleton_self _, rfl⟩
theorem fr_person : friendship.HasPred 𝒢 Pred.person :=
  Or.inr ⟨identity, ⟨mem_𝒢.2 (Or.inl rfl), by simp [friendship, identity]⟩, _,
    List.mem_singleton_self _, rfl⟩
theorem fr_knows : friendship.HasPred 𝒢 knows :=
  Or.inr ⟨acquaintance, ⟨mem_𝒢.2 (Or.inr (Or.inl rfl)), by simp [friendship, acquaintance]⟩, _,
    List.mem_singleton_self _, rfl⟩
theorem fr_friend : friendship.Declares friend := ⟨_, List.mem_singleton_self _, rfl⟩

theorem acquaintI_ne_introduce : introduce ≠ acquaintI := by
  intro h
  have := congrArg (fun C : Imp TS => C.head.length) h
  simp [introduce, acquaintI, acquaint, knImp] at this

/-- The two predicates that are pairs have different names. -/
theorem distinct_names (G : Contract TS) (hG : G ∈ 𝒢) (T T' name : String) (h : G.HasPred 𝒢 (Pred.decl T name))
    (h' : G.HasPred 𝒢 (Pred.decl T' name)) : T = T' := by
  have key : ∀ K ∈ 𝒢, ∀ T name, K.Declares (Pred.decl T name) →
      (T = TA ∧ name = "knows") ∨ (T = TF ∧ name = "friend") := by
    intro K hK T name h
    obtain ⟨d, hd, hp⟩ := h
    rcases mem_𝒢.1 hK with rfl | rfl | rfl
    · simp [identity] at hd; subst hd; simp at hp
    · simp [acquaintance] at hd; subst hd; simp [knows] at hp; exact Or.inl ⟨hp.1.symm, hp.2.symm⟩
    · simp [friendship] at hd; subst hd; simp [friend] at hp; exact Or.inr ⟨hp.1.symm, hp.2.symm⟩
  have key' : ∀ T name, G.HasPred 𝒢 (Pred.decl T name) →
      (T = TA ∧ name = "knows") ∨ (T = TF ∧ name = "friend") := by
    rintro T name (h | ⟨K, hK, h⟩)
    · exact key G hG T name h
    · exact key K hK.1 T name h
  rcases key' _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases key' _ _ h' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    simp_all

/-- Identity is well-formed. -/
theorem wf_identity : identity.WellFormed 𝒢 where
  imps := by intro n hn; simp [identity] at hn
  decls := by simp [Contract.DeclForm, identity]
  clauses := by simp [identity]
  c1 := by simp [Contract.C1, identity]
  c2 := by simp [Contract.C2, identity, Contract.Declares]
  c3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp [identity]⟩
    · intro n hn; simp [identity] at hn
    · intro n hn; simp [identity] at hn
    · intro n hn; simp [identity] at hn
    · intro d hd hp; simp [identity] at hd; subst hd; simp at hp
    · exact distinct_names identity (mem_𝒢.2 (Or.inl rfl))
  c4 := by intro n hn; simp [identity] at hn

theorem wf_acquaintance : acquaintance.WellFormed 𝒢 where
  imps := by
    intro n hn; simp [acquaintance, own] at hn
    rcases hn with rfl | rfl
    · exact wf_acquaintI
    · exact wf_introduce
  decls := by simp [Contract.DeclForm, acquaintance, knows]
  clauses := by simp [acquaintance]
  c1 := by
    refine ⟨?_, by simp [acquaintance], ?_⟩
    · intro n hn; simp [acquaintance, own] at hn
      rcases hn with rfl | rfl
      · exact ⟨fun l hl => Or.inl (Or.inl ((head_acquaintI hl).1 ▸ acq_knows)),
          fun l hl => Or.inl (body_acquaintI hl ▸ acq_person)⟩
      · refine ⟨fun l hl => Or.inl (Or.inl ((head_introduce hl).1 ▸ acq_knows)), fun l hl => ?_⟩
        rcases body_introduce hl with h | h
        · exact Or.inl (h ▸ acq_person)
        · exact Or.inl (Or.inl (h ▸ acq_knows))
    · intro n hn; simp [acquaintance, own] at hn
      rcases hn with rfl | rfl
      · exact Or.inl fun l hl => Or.inl ((head_acquaintI hl).1 ▸ acq_knows)
      · exact Or.inl fun l hl => Or.inl ((head_introduce hl).1 ▸ acq_knows)
  c2 := by simp [Contract.C2, acquaintance, Contract.Declares, knows]
  c3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn; simp [acquaintance, own] at hn
      rcases hn with rfl | rfl <;> exact ⟨Imp.Augments.refl _, fun _ => Iff.rfl⟩
    · intro n hn hi; simp [acquaintance, own] at hn
      rcases hn with rfl | rfl <;> exact .refl _
    · refine Contract.oneNamed_of_names fun n hn m hm hs => ?_
      simp only [acquaintance, own, List.mem_cons, List.not_mem_nil, or_false] at hn hm
      rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;>
        first | rfl | exact absurd hs.2 (by decide)
    · intro d hd _; simp [acquaintance] at hd; subst hd
      exact ⟨acquaintance, rfl, "knows", acq_knows, TA, rfl⟩
    · exact distinct_names acquaintance (mem_𝒢.2 (Or.inr (Or.inl rfl)))
    · intro n hn m hm e
      simp only [acquaintance, own, List.mem_cons, List.not_mem_nil, or_false] at hn hm
      have e := Set.ext_iff.1 (congrArg Parts.head e) (aAtom knows "Bob" "Carol")
      rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | (exact absurd e (by simp [Imp.parts, acquaintI, acquaint, knImp, introduce, aAtom]))
  c4 := by
    intro n hn l hl; simp [acquaintance, own] at hn
    rcases hn with rfl | rfl
    · rw [(head_acquaintI hl).1]; simp [knows]
    · rw [(head_introduce hl).1]; simp [knows]

theorem wf_friendship : friendship.WellFormed 𝒢 where
  imps := by
    intro n hn; simp [friendship, own] at hn
    rcases hn with rfl | rfl
    · exact wf_befriend
    · exact wf_unfriend
  decls := by simp [Contract.DeclForm, friendship, friend]
  clauses := by simp [friendship]
  c1 := by
    refine ⟨?_, by simp [friendship], ?_⟩
    · intro n hn; simp [friendship, own] at hn
      rcases hn with rfl | rfl
      · refine ⟨fun l hl => Or.inl (Or.inl ((head_befriend hl).1 ▸ fr_friend)), fun l hl => ?_⟩
        rcases body_befriend hl with h | h | h
        · exact Or.inl (h ▸ fr_person)
        · exact Or.inl (h ▸ fr_knows)
        · exact Or.inl (Or.inl (h ▸ fr_friend))
      · refine ⟨fun l hl => Or.inl (Or.inl ((head_unfriend hl).1 ▸ fr_friend)), fun l hl => ?_⟩
        rcases body_unfriend hl with h | h
        · exact Or.inl (h ▸ fr_person)
        · exact Or.inl (Or.inl (h ▸ fr_friend))
    · intro n hn; simp [friendship, own] at hn
      rcases hn with rfl | rfl
      · exact Or.inl fun l hl => Or.inl ((head_befriend hl).1 ▸ fr_friend)
      · exact Or.inl fun l hl => Or.inl ((head_unfriend hl).1 ▸ fr_friend)
  c2 := by simp [Contract.C2, friendship, Contract.Declares, friend]
  c3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn; simp [friendship, own] at hn
      rcases hn with rfl | rfl <;> exact ⟨Imp.Augments.refl _, fun _ => Iff.rfl⟩
    · intro n hn hi; simp [friendship, own] at hn
      rcases hn with rfl | rfl <;> exact .refl _
    · refine Contract.oneNamed_of_names fun n hn m hm hs => ?_
      simp only [friendship, own, List.mem_cons, List.not_mem_nil, or_false] at hn hm
      rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;>
        first | rfl | exact absurd hs.2 (by decide)
    · intro d hd _; simp [friendship] at hd; subst hd
      exact ⟨friendship, rfl, "friend", fr_friend, TF, rfl⟩
    · exact distinct_names friendship (mem_𝒢.2 (Or.inr (Or.inr rfl)))
    · intro n hn m hm e
      simp only [friendship, own, List.mem_cons, List.not_mem_nil, or_false] at hn hm
      have e := Set.ext_iff.1 (congrArg Parts.head e) (aAtom friend "Alice" "Bob")
      rcases hn with rfl | rfl <;> rcases hm with rfl | rfl <;>
        first | exact ⟨rfl, rfl⟩ | (exact absurd e (by simp [Imp.parts, befriend, unfriend, aAtom, nhAtom]))
  c4 := by
    intro n hn l hl; simp [friendship, own] at hn
    rcases hn with rfl | rfl
    · rw [(head_befriend hl).1]; simp [friend]
    · rw [(head_unfriend hl).1]; simp [friend]

/-- Identity, Acquaintance and Friendship are a set of contracts of Definition (Syntax). -/
theorem wf_𝒢 : ContractSet.WellFormed 𝒢 where
  wf := by
    intro G hG
    rcases mem_𝒢.1 hG with rfl | rfl | rfl
    · exact wf_identity
    · exact wf_acquaintance
    · exact wf_friendship
  s1 := by
    intro G hG K hK h
    rcases mem_𝒢.1 hG with rfl | rfl | rfl <;> rcases mem_𝒢.1 hK with rfl | rfl | rfl <;>
      first | rfl | (simp [identity, acquaintance, friendship, TI, TA, TF] at h)
  s2 := by
    intro G hG T hT
    rcases mem_𝒢.1 hG with rfl | rfl | rfl
    · simp [identity] at hT
    · simp [acquaintance] at hT; subst hT
      exact ⟨identity, mem_𝒢.2 (Or.inl rfl), rfl, by simp [identity]⟩
    · simp [friendship] at hT
      rcases hT with rfl | rfl
      · exact ⟨acquaintance, mem_𝒢.2 (Or.inr (Or.inl rfl)), rfl, by simp [acquaintance, friendship]⟩
      · exact ⟨identity, mem_𝒢.2 (Or.inl rfl), rfl, by simp [identity]⟩
  irrefl := by
    intro G hG
    rcases mem_𝒢.1 hG with rfl | rfl | rfl <;> simp [identity, acquaintance, friendship, TI, TA, TF]

/-! ## Syntactically grassroots -/

/-- Acquaintance is syntactically grassroots: Acquaint is introductory. -/
theorem acquaintance_grassroots : acquaintance.SyntacticallyGrassroots 𝒢 :=
  ⟨acquaintance, mem_𝒢.2 (Or.inr (Or.inl rfl)), Or.inl rfl, _, List.mem_cons_self, acquaintI_introductory⟩

/-- Friendship is syntactically grassroots: its supercontract Acquaintance has Acquaint. -/
theorem friendship_grassroots : friendship.SyntacticallyGrassroots 𝒢 :=
  ⟨acquaintance, mem_𝒢.2 (Or.inr (Or.inl rfl)), Or.inr (by simp [friendship, acquaintance]), _,
    List.mem_cons_self, acquaintI_introductory⟩

/-- Identity has no introductory implication, so it is not syntactically
grassroots. -/
theorem identity_not_grassroots : ¬ identity.SyntacticallyGrassroots 𝒢 := by
  rintro ⟨K, -, hK | hK, n, hn, -⟩
  · subst hK; simp [identity] at hn
  · simp [identity] at hK

/-! ## The implication with no guard of Section 3.1 -/

/-- "The implication `Alice:knows(Bob), Bob:knows(Alice) ← Alice:person, Bob:person`, with no
guard." -/
def noGuard : Imp TS := { acquaintI with guards := [] }

theorem noGuard_no_atom {u v : Var} : ¬ noGuard.InPrimBodyAtomOf (sig 𝒢) u v := by
  rintro ⟨l, ⟨hl, -⟩, t, ht, -⟩
  simp [noGuard, acquaintI, acquaint, knImp, Imp.personLit] at hl
  rcases hl with rfl | rfl <;> simp at ht

theorem noGuard_connected {u v : Var} (h : noGuard.Connected (sig 𝒢) u v) : u = v := by
  induction h with
  | refl => rfl
  | tail _ h _ => rcases h with h | h <;> exact absurd h.2.2.2 noGuard_no_atom

theorem noGuard_agents {x : Var} : x ∈ noGuard.agents ↔ x = "Alice" ∨ x = "Bob" :=
  agents_acquaintI

/-- The implication with no guard "fails W7 and W9": its graph has no edge, so `Alice` and `Bob` are two
connected components, and neither has a guard. -/
theorem noGuard_not_w9 : ¬ noGuard.W9 (sig 𝒢) := by
  rintro (h | h)
  · have := noGuard_connected (h "Alice" (noGuard_agents.2 (Or.inl rfl)) "Bob"
      (noGuard_agents.2 (Or.inr rfl)))
    simp at this
  · obtain ⟨w, -, hw | hw⟩ := h "Alice" (noGuard_agents.2 (Or.inl rfl))
    · simp [noGuard] at hw
    · exact hw.1 rfl

theorem noGuard_not_given {x v : Var} : ¬ noGuard.GivenBy (sig 𝒢) x v := by
  intro h
  cases h with
  | body hp ht ho => exact noGuard_no_atom ⟨_, hp, _, ht, ho⟩
  | head hg _ => simp [noGuard] at hg
  | comp _ _ _ hc => exact not_comp _ hc

/-- It has no initiator, so it fails W7. -/
theorem noGuard_no_initiator (x : Var) : ¬ noGuard.Initiator (sig 𝒢) x := by
  rintro ⟨hx, h⟩
  have hA : "Alice" ∈ noGuard.vars := Or.inl (Or.inl ⟨_, List.mem_cons_self, Or.inl rfl⟩)
  have hB : "Bob" ∈ noGuard.vars :=
    Or.inl (Or.inl ⟨aAtom knows "Bob" "Alice", by simp [noGuard, acquaintI, acquaint, knImp], Or.inl rfl⟩)
  rcases noGuard_agents.1 hx with rfl | rfl
  · exact noGuard_not_given (h "Bob" hB (by decide))
  · exact noGuard_not_given (h "Alice" hA (by decide))

theorem noGuard_not_w7 : ¬ noGuard.W7 (sig 𝒢) := fun ⟨x, h, _⟩ => noGuard_no_initiator x h

/-! ## Deliver proposal of DAO:3 -/

def steward : Pred := Pred.decl "DAO" "steward"
def proposal : Pred := Pred.decl "DAO" "proposal"
def listed : Pred := Pred.decl "DAO" "listed"
def delivered : Pred := Pred.decl "DAO" "delivered"

/-- The declarations of the four predicates of Deliver proposal, each primitive. -/
def daoSig : Sig TS where
  primitive φ := φ = steward ∨ φ = proposal ∨ φ = listed ∨ φ = delivered
  computable _ := False
  reflexive _ := False
  persistent _ := False
  functional _ := False
  counted _ := False
  clause _ _ := False

/-- "The implications of the two parametric acts of Section 2.1 are:"
`Alice:delivered(Prop, Delos, Bob), Bob:proposal(Prop, Delos, Alice) ← Alice:steward(Delos),
Alice:proposal(Prop, Delos, Alice), Alice:listed(Bob, Delos), ¬Alice:delivered(Prop, Delos, Bob),
¬Bob:proposal(Prop, Delos, Alice)`, with no guard. -/
def deliver : Imp TS where
  head := [⟨false, "Alice", ⟨delivered, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
      Tm.leaf (some "Bob")]⟩⟩,
    ⟨false, "Bob", ⟨proposal, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
      Tm.leaf (some "Alice")]⟩⟩]
  body := [⟨false, "Alice", ⟨steward, [Tm.leaf (some "Delos")]⟩⟩,
    ⟨false, "Alice", ⟨proposal, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
      Tm.leaf (some "Alice")]⟩⟩,
    ⟨false, "Alice", ⟨listed, [Tm.leaf (some "Bob"), Tm.leaf (some "Delos")]⟩⟩,
    ⟨true, "Alice", ⟨delivered, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
      Tm.leaf (some "Bob")]⟩⟩,
    ⟨true, "Bob", ⟨proposal, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
      Tm.leaf (some "Alice")]⟩⟩]
  guards := []
  ty := fun v => if v = "Alice" ∨ v = "Bob" then ExTy.agent else ExTy.data

theorem agents_deliver {x : Var} : x ∈ deliver.agents ↔ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, deliver, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;>
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

theorem vars_deliver {v : Var} (h : v ∈ deliver.vars) :
    v = "Alice" ∨ v = "Bob" ∨ v = "Prop" ∨ v = "Delos" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, deliver] at h
  tauto

theorem deliver_listed : deliver.PrimBodyAtom daoSig "Alice"
    ⟨false, "Alice", ⟨listed, [Tm.leaf (some "Bob"), Tm.leaf (some "Delos")]⟩⟩ :=
  ⟨by simp [deliver], rfl, rfl, by simp [daoSig]⟩

theorem deliver_proposal : deliver.PrimBodyAtom daoSig "Alice"
    ⟨false, "Alice", ⟨proposal, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
      Tm.leaf (some "Alice")]⟩⟩ :=
  ⟨by simp [deliver], rfl, rfl, by simp [daoSig]⟩

theorem deliver_edge : deliver.Edge daoSig "Alice" "Bob" :=
  ⟨agents_deliver.2 (by simp), agents_deliver.2 (by simp), by decide, _, deliver_listed, _,
    List.mem_cons_self, Tm.Occurs.leaf⟩

/-- Deliver proposal of DAO:3 is well-formed. -/
theorem wf_deliver : deliver.WellFormed daoSig where
  form := ⟨by simp [deliver], by intro x hx; simp [deliver] at hx, by
    intro x hx; rw [agents_deliver] at hx
    show (if x = "Alice" ∨ x = "Bob" then ExTy.agent else ExTy.data) = ExTy.agent
    simp [hx], by
    intro l hl _ t ht; simp [deliver] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> rcases ht with rfl | rfl | rfl <;> simp⟩
  typed := fun _ _ => ⟨fun h => h.elim, fun h => h.elim⟩
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [deliver] at hl <;>
      rcases hl with rfl | rfl <;> simp [daoSig]
  w2 := by
    intro l hl hn _; simp [deliver] at hl; rcases hl with rfl | rfl <;> simp at hn
  w3 := ⟨fun _ _ _ hf => hf.elim, fun _ _ _ _ _ _ _ hc => hc.elim⟩
  w4 := ⟨fun _ _ hc => hc.elim, fun _ _ _ hc => hc.elim⟩
  w5 := by
    refine fun _ => ⟨fun x hx => ?_, Or.inl ⟨_, List.mem_cons_self, rfl,
      ⟨true, "Alice", ⟨delivered, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
        Tm.leaf (some "Bob")]⟩⟩, by simp [deliver], rfl, rfl, rfl,
      [Tm.leaf "Prop", Tm.leaf "Delos", Tm.leaf "Bob"], by simp [Tm.map],
      by simpa [Tm.map] using forall₂_instance_up [Tm.leaf "Prop", Tm.leaf "Delos",
        (Tm.leaf "Bob" : Tm Var)]⟩⟩
    rw [agents_deliver] at hx
    rcases hx with rfl | rfl <;> simp [deliver]
  w6 := fun h => absurd rfl h
  w7 := by
    refine ⟨"Alice", ⟨agents_deliver.2 (by simp), ?_⟩, fun h => absurd rfl h⟩
    intro v hv hne
    rcases vars_deliver hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact .body deliver_listed List.mem_cons_self Tm.Occurs.leaf
    · exact .body deliver_proposal List.mem_cons_self Tm.Occurs.leaf
    · exact .body deliver_proposal (by simp) Tm.Occurs.leaf
  w8 := by
    intro l hl _ t ht v hv hty
    left
    rw [agents_deliver]
    have hty' : (if v = "Alice" ∨ v = "Bob" then ExTy.agent else ExTy.data) = ExTy.agent := hty
    by_contra hc
    simp [hc] at hty'
  w9 := by
    left
    intro u hu v hv
    rw [agents_deliver] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .refl
    · exact .single (Or.inl deliver_edge)
    · exact .single (Or.inr deliver_edge)
    · exact .refl

/-! ## A world -/

/-- The agents are the natural numbers, and the persons the even numbers.
The agents 1, 5, 9, … are operated.  No predicate is
computable. -/
def W : World TS ℕ where
  person n := n % 2 = 0
  countable := inferInstance
  operated n := n % 4 = 1
  disjoint p h h' := by omega
  persons_infinite := Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
    (fun a b h => by have : 2 * a = 2 * b := h; omega) (fun n => by simp)
  operated_infinite := Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 4 * n + 1)
    (fun a b h => by have : 4 * a + 1 = 4 * b + 1 := h; omega)
    (fun n => by show (4 * n + 1) % 4 = 1; omega)
  others_infinite := Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 4 * n + 3)
    (fun a b h => by have : 4 * a + 3 = 4 * b + 3 := h; omega)
    (fun n => by
      show ¬ (4 * n + 3) % 2 = 0 ∧ ¬ (4 * n + 3) % 4 = 1
      omega)
  hasType t τ := match τ with
    | ExTy.agent => ∃ p, t = Tm.leaf p
    | ExTy.contract => ∃ G ∈ 𝒢, t = textTm G.text
    | ExTy.data => ∃ s, t = Tm.const (Const.str s)
  over_iff := by rintro τ rfl t; rfl
  no_agent := by
    intro τ hτ t ht p hp
    cases τ with
    | agent => exact hτ rfl
    | contract => obtain ⟨G, -, rfl⟩ := ht; simp [textTm] at hp
    | data => obtain ⟨s, rfl⟩ := ht; simp at hp
  inhabited := by
    intro τ
    cases τ with
    | agent => exact ⟨Tm.leaf 0, 0, rfl⟩
    | contract => exact ⟨textTm identity.text, identity, mem_𝒢.2 (Or.inl rfl), rfl⟩
    | data => exact ⟨Tm.const (Const.str ""), "", rfl⟩
  count_val _ h := h.elim
  compTrue _ _ _ := False

/-- The assumptions of Definition (Operational semantics) hold of the world and of Identity,
Acquaintance and Friendship. -/
theorem setting : Setting W 𝒢 where
  wf := wf_𝒢
  contract_values := by rintro τ rfl t; rfl
  comp_local := fun _ _ _ _ _ _ _ _ => Iff.rfl
  comp_functional := fun _ _ _ _ hc => absurd hc (not_comp _)

/-! ## A defined predicate -/

/-- "let `points` be primitive and `further` computable, and let `beyond` be defined, with the clause
`x:beyond(y) ← x:points(z), x:further(z, y)`." -/
def beyondClause {TS : TypeSystem} : Clause TS where
  self := "x"
  params := ["y"]
  body := [⟨Pred.decl "" "points", [Tm.leaf (some "z")]⟩,
    ⟨Pred.decl "" "further", [Tm.leaf (some "z"), Tm.leaf (some "y")]⟩]
  ty := fun _ => TS.agent

/-- The clause is well-formed. -/
theorem beyondClause_wf {TS : TypeSystem} {S : Sig TS} (h1 : S.primitive (Pred.decl "" "points"))
    (h2 : ¬ S.computable (Pred.decl "" "points")) (h3 : S.computable (Pred.decl "" "further")) :
    (beyondClause : Clause TS).WellFormed S where
  nonempty := by simp [beyondClause]
  distinct := by simp [beyondClause]
  over := TS.agent_over
  atoms := by
    intro s hs; simp [beyondClause] at hs
    rcases hs with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr h3
  computable := by
    intro s hs hc t ht; simp [beyondClause] at hs
    rcases hs with rfl | rfl
    · exact absurd hc h2
    · simp at ht; rcases ht with rfl | rfl <;> simp
  bound := by
    intro s hs t ht v hv
    have hv' : v = "z" ∨ v = "y" := by
      simp [beyondClause] at hs
      rcases hs with rfl | rfl <;> simp at ht
      · subst ht; simp at hv; exact Or.inl hv
      · rcases ht with rfl | rfl <;> simp at hv
        · exact Or.inl hv
        · exact Or.inr hv
    rcases hv' with rfl | rfl
    · exact Or.inr (Or.inr ⟨_, List.mem_cons_self, h1, _, List.mem_cons_self, by simp⟩)
    · exact Or.inr (Or.inl (by simp [beyondClause]))

/-- "Then `¬Alice:beyond(Bob)` holds if Alice points to no agent that is further from her than Bob",
with `p` for Alice and `q` for Bob. -/
theorem not_beyond {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {S : Sig TS}
    (h1 : ¬ S.computable (Pred.decl "" "points")) (h2 : ¬ S.primitive (Pred.decl "" "further"))
    (h3 : ¬ S.primitive (Pred.decl "" "beyond")) (h4 : ¬ S.computable (Pred.decl "" "beyond"))
    (h5 : ∀ cl, S.clause (Pred.decl "" "beyond") cl → cl = beyondClause)
    (h6 : ∀ φ, S.reflexive φ → S.primitive φ)
    {c : Config Ag} {p q : Ag} (h7 : ∀ a ∈ c p, S.primitive a.pred)
    (h : ∀ z : Ag, TrueAt W S c p ⟨Pred.decl "" "points", [Tm.leaf (some z)]⟩ →
      ¬ W.compTrue p (c p) ⟨Pred.decl "" "further", [Tm.leaf z, Tm.leaf q]⟩) :
    ¬ TrueAt W S c p ⟨Pred.decl "" "beyond", [Tm.leaf (some q)]⟩ := by
  have hbase : ∀ n, ¬ S.primitive (Pred.decl "" n) → ∀ a ∈ base W S c p, a.pred = Pred.decl "" n →
      S.computable a.pred ∧ W.compTrue p (c p) a := by
    rintro n hn a ((h8 | ⟨h8, -⟩ | ⟨-, h8, -⟩) | ⟨-, b, h8, h9, -⟩ | h8) ha
    · exact absurd (ha ▸ h7 a h8) hn
    · exact absurd (ha ▸ h6 _ h8) hn
    · rw [ha] at h8; cases h8
    · exact absurd (ha ▸ h9 ▸ h7 b h8) hn
    · exact h8
  rw [trueAt_iff]
  rintro (⟨a, ha, hp, -⟩ | ⟨cl, hcl, g, hg, -, hi, hb⟩)
  · have h8 := (hbase _ h3 a ha hp.symm).1; rw [← hp] at h8; exact h4 h8
  · obtain rfl := h5 cl hcl
    obtain ⟨z, hz⟩ := (W.over_iff _ TS.agent_over _).1 (hg "z")
    have hy : g "y" = Tm.leaf q := by
      cases hi with
      | cons h _ =>
        exact Tm.IsInstance.eq_of_some (t := Tm.leaf q) (by simpa [Tm.map] using h)
    have b1 := hb _ List.mem_cons_self
    obtain ⟨a, ha, hi2⟩ := hb _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Atom.at, List.map_cons, List.map_nil, Tm.bind_leaf, bodyVal, hz, hy] at b1 hi2
    refine h z (trueAt_iff.2 (Or.inl (by simpa [Tm.map] using b1))) ?_
    have : a = ⟨Pred.decl "" "further", [Tm.leaf z, Tm.leaf q]⟩ :=
      Atom.IsInstance.eq_of_up (by simpa [Atom.up, Tm.map] using hi2)
    exact this ▸ (hbase _ h2 a ha hi2.1.symm).2

end Grassroots.Calculus.Examples
