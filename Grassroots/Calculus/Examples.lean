/-
Grassroots Contracts Calculus: the examples of the paper, as theorems.
Identity, Acquaintance and Friendship (Section 1.1 and Appendix A), the implications of
Section 3.1, and a type system and a world for them.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5, main.tex,
sections/01b-contract-object.tex, sections/appendix-languages.tex, sections/01f-implementation.tex.
-/
import Grassroots.Calculus.Wards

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
  over_includes _ h := h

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
def nhAtom (φ : Pred) (x y : Var) : HLit := ⟨true, x, ⟨φ, [Tm.leaf y]⟩⟩

/-- Acquaint of Acquaintance:1:
"`Alice:knows(Bob), Bob:knows(Alice) ← Alice:person, Bob:person` guarded by `Alice, Bob`." -/
def acquaintI : Imp TS := acquaint TS knows

/-- Introduce of Acquaintance:2: "Alice may introduce Carol to Bob, with the consent of Bob,
provided Alice is a person, Bob is a person, Carol is a person, Alice and Bob know each other and
Alice knows Carol."  "After `x` introduces `z` to `y`: `y` knows `z`."  By Definition
(Implication of an act) its implication is
`Bob:knows(Carol) ← Alice:person, Bob:person, Carol:person, Alice:knows(Bob), Bob:knows(Alice),
Alice:knows(Carol)` guarded by `Alice, Bob`. -/
def introduce : Imp TS where
  head := [hAtom knows "Bob" "Carol"]
  body := [Imp.personLit "Alice", Imp.personLit "Bob", Imp.personLit "Carol",
    bAtom knows "Alice" "Bob", bAtom knows "Bob" "Alice", bAtom knows "Alice" "Carol"]
  guards := ["Alice", "Bob"]
  ty := fun _ => ExTy.agent

/-- Befriend of Friendship:1: "Alice and Bob may jointly become friends, provided Alice is a
person, Bob is a person and Alice and Bob know each other."  "After `x` and `y` become friends,
which requires that `x` and `y` are not friends: `x` and `y` are friends."  Its implication is
`Alice:friend(Bob), Bob:friend(Alice) ← ¬Alice:friend(Bob), ¬Bob:friend(Alice), Alice:person,
Bob:person, Alice:knows(Bob), Bob:knows(Alice)` guarded by `Alice, Bob`. -/
def befriend : Imp TS where
  head := [hAtom friend "Alice" "Bob", hAtom friend "Bob" "Alice"]
  body := [nbAtom friend "Alice" "Bob", nbAtom friend "Bob" "Alice", Imp.personLit "Alice",
    Imp.personLit "Bob", bAtom knows "Alice" "Bob", bAtom knows "Bob" "Alice"]
  guards := ["Alice", "Bob"]
  ty := fun _ => ExTy.agent

/-- Unfriend of Friendship:2:
"`¬Alice:friend(Bob), ¬Bob:friend(Alice) ← Alice:person, Bob:person, Alice:friend(Bob),
Bob:friend(Alice)` guarded by `Alice`." -/
def unfriend : Imp TS where
  head := [nhAtom friend "Alice" "Bob", nhAtom friend "Bob" "Alice"]
  body := [Imp.personLit "Alice", Imp.personLit "Bob", bAtom friend "Alice" "Bob",
    bAtom friend "Bob" "Alice"]
  guards := ["Alice"]
  ty := fun _ => ExTy.agent

/-- An implication of a contract that is its origin. -/
def own (G name : String) (C : Imp TS) : NamedImp TS := ⟨name, C, G, C⟩

/-- Identity.  "Vocabulary: `x` is a person = `person(x)`."  Its one term, Accountability, is an
undertaking, "in the natural language only", so Identity has no implication. -/
def identity : Contract TS where
  name := "Identity"
  text := TI
  decls := [⟨Pred.person, false, false, false, false, TI⟩]
  imps := []
  supers := []

/-- Acquaintance.  "Acquaintance is a subcontract of Identity."  "Reflexive: `x` knows `y`." -/
def acquaintance : Contract TS where
  name := "Acquaintance"
  text := TA
  decls := [⟨knows, false, true, false, false, TA⟩]
  imps := [own "Acquaintance" "Acquaint" acquaintI, own "Acquaintance" "Introduce" introduce]
  supers := [TI]

/-- Friendship.  "Friendship is a subcontract of Acquaintance."  By S2 it is a subcontract of
Identity. -/
def friendship : Contract TS where
  name := "Friendship"
  text := TF
  decls := [⟨friend, false, false, false, false, TF⟩]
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
    · exact Or.inr (Or.inr ⟨acquaintance, Or.inr (Or.inl rfl), _, List.mem_singleton_self _, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨friendship, Or.inr (Or.inr rfl), _, List.mem_singleton_self _, rfl, rfl⟩)

theorem not_comp (φ : Pred) : ¬ (sig 𝒢).computable φ := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, acquaintance, friendship] at hd <;> subst hd <;> simp at hc

theorem not_func (φ : Pred) : ¬ (sig 𝒢).functional φ := by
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
  simp only [Imp.agents, acquaintI, acquaint, hAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

theorem agents_introduce {x : Var} :
    x ∈ introduce.agents ↔ x = "Alice" ∨ x = "Bob" ∨ x = "Carol" := by
  simp only [Imp.agents, introduce, hAtom, bAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem agents_befriend {x : Var} : x ∈ befriend.agents ↔ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, befriend, hAtom, bAtom, nbAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

theorem agents_unfriend {x : Var} : x ∈ unfriend.agents ↔ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, unfriend, nhAtom, bAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp


theorem vars_acquaintI {v : Var} (h : v ∈ acquaintI.vars) : v = "Alice" ∨ v = "Bob" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, acquaintI, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit] at h
  tauto

theorem headVars_acquaintI {v : Var} (h : v = "Alice" ∨ v = "Bob") (hne : v ≠ "Alice") : v ∈ acquaintI.headVars := by
  simp [Imp.headVars, acquaintI, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem not_creates_acquaintI (x : Var) : ¬ acquaintI.Creates x := by
  rintro ⟨-, ha, -, hb⟩
  apply hb
  rw [agents_acquaintI] at ha
  simp [Imp.bodyVars, acquaintI, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem initiator_acquaintI : acquaintI.Initiator (sig 𝒢) "Alice" :=
  ⟨agents_acquaintI.2 (by simp), fun _ hv hne =>
    .head (by simp [acquaintI, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]) (headVars_acquaintI (vars_acquaintI hv) hne)⟩

theorem vars_introduce {v : Var} (h : v ∈ introduce.vars) : v = "Alice" ∨ v = "Bob" ∨ v = "Carol" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, introduce, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit] at h
  tauto

theorem headVars_introduce {v : Var} (h : v = "Alice" ∨ v = "Bob" ∨ v = "Carol") (hne : v ≠ "Alice") : v ∈ introduce.headVars := by
  simp [Imp.headVars, introduce, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem not_creates_introduce (x : Var) : ¬ introduce.Creates x := by
  rintro ⟨-, ha, -, hb⟩
  apply hb
  rw [agents_introduce] at ha
  simp [Imp.bodyVars, introduce, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem initiator_introduce : introduce.Initiator (sig 𝒢) "Alice" :=
  ⟨agents_introduce.2 (by simp), fun _ hv hne =>
    .head (by simp [introduce, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]) (headVars_introduce (vars_introduce hv) hne)⟩

theorem vars_befriend {v : Var} (h : v ∈ befriend.vars) : v = "Alice" ∨ v = "Bob" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, befriend, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit] at h
  tauto

theorem headVars_befriend {v : Var} (h : v = "Alice" ∨ v = "Bob") (hne : v ≠ "Alice") : v ∈ befriend.headVars := by
  simp [Imp.headVars, befriend, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem not_creates_befriend (x : Var) : ¬ befriend.Creates x := by
  rintro ⟨-, ha, -, hb⟩
  apply hb
  rw [agents_befriend] at ha
  simp [Imp.bodyVars, befriend, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem initiator_befriend : befriend.Initiator (sig 𝒢) "Alice" :=
  ⟨agents_befriend.2 (by simp), fun _ hv hne =>
    .head (by simp [befriend, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]) (headVars_befriend (vars_befriend hv) hne)⟩

theorem vars_unfriend {v : Var} (h : v ∈ unfriend.vars) : v = "Alice" ∨ v = "Bob" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, unfriend, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit] at h
  tauto

theorem headVars_unfriend {v : Var} (h : v = "Alice" ∨ v = "Bob") (hne : v ≠ "Alice") : v ∈ unfriend.headVars := by
  simp [Imp.headVars, unfriend, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem not_creates_unfriend (x : Var) : ¬ unfriend.Creates x := by
  rintro ⟨-, ha, -, hb⟩
  apply hb
  rw [agents_unfriend] at ha
  simp [Imp.bodyVars, unfriend, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]
  tauto

theorem initiator_unfriend : unfriend.Initiator (sig 𝒢) "Alice" :=
  ⟨agents_unfriend.2 (by simp), fun _ hv hne =>
    .head (by simp [unfriend, acquaintI, acquaint, hAtom, bAtom, nbAtom, nhAtom, Imp.personLit]) (headVars_unfriend (vars_unfriend hv) hne)⟩

theorem wf_acquaintI : acquaintI.WellFormed (sig 𝒢) where
  form := ⟨by simp [acquaintI, acquaint], by
    intro x hx; simp [acquaintI, acquaint] at hx; rw [agents_acquaintI]; exact hx, fun _ _ => rfl⟩
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [acquaintI, acquaint, hAtom] at hl <;>
      rcases hl with rfl | rfl <;> simp [prim_iff, refl_iff, pers_iff, knows]
  w2 := by
    intro l hl hn; simp [acquaintI, acquaint, hAtom] at hl; rcases hl with rfl | rfl <;> simp at hn
  w3 := fun _ _ _ hf => absurd hf (not_func _)
  w4 := fun _ _ hc => absurd hc (not_comp _)
  w5 := fun h => by simp [acquaintI, acquaint] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨⟨_, initiator_acquaintI⟩, fun _ => ⟨"Alice", by simp [acquaintI, acquaint],
    initiator_acquaintI⟩⟩
  w8 := by
    intro l hl _ t ht v hv _
    left
    simp [acquaintI, acquaint, hAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp at hv <;> subst hv <;>
      rw [agents_acquaintI] <;> simp
  w9 := by
    right
    intro u hu
    rw [agents_acquaintI] at hu
    exact ⟨u, .refl, Or.inl (by simpa [acquaintI, acquaint] using hu)⟩

theorem wf_introduce : introduce.WellFormed (sig 𝒢) where
  form := ⟨by simp [introduce], by
    intro x hx; simp [introduce] at hx; rw [agents_introduce]; tauto, fun _ _ => rfl⟩
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [introduce, hAtom] at hl <;>
      subst hl <;> simp [prim_iff, refl_iff, pers_iff, knows]
  w2 := by
    intro l hl hn; simp [introduce, hAtom] at hl; subst hl; simp at hn
  w3 := fun _ _ _ hf => absurd hf (not_func _)
  w4 := fun _ _ hc => absurd hc (not_comp _)
  w5 := fun h => by simp [introduce] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨⟨_, initiator_introduce⟩, fun _ => ⟨"Alice", by simp [introduce], initiator_introduce⟩⟩
  w8 := by
    intro l hl _ t ht v hv _
    left
    simp [introduce, hAtom] at hl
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
        by decide, bAtom knows "Alice" "Carol", ⟨by simp [introduce], rfl, rfl, prim_knows⟩, _,
        List.mem_singleton_self _, Tm.Occurs.leaf⟩), Or.inl (by simp [introduce])⟩

theorem wf_befriend : befriend.WellFormed (sig 𝒢) where
  form := ⟨by simp [befriend], by
    intro x hx; simp [befriend] at hx; rw [agents_befriend]; exact hx, fun _ _ => rfl⟩
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [befriend, hAtom] at hl <;>
      rcases hl with rfl | rfl <;> simp [prim_iff, refl_iff, pers_iff, knows, friend, TA, TF]
  w2 := by
    intro l hl hn; simp [befriend, hAtom] at hl; rcases hl with rfl | rfl <;> simp at hn
  w3 := fun _ _ _ hf => absurd hf (not_func _)
  w4 := fun _ _ hc => absurd hc (not_comp _)
  w5 := fun h => by simp [befriend] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨⟨_, initiator_befriend⟩, fun _ => ⟨"Alice", by simp [befriend], initiator_befriend⟩⟩
  w8 := by
    intro l hl _ t ht v hv _
    left
    simp [befriend, hAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp at hv <;> subst hv <;>
      rw [agents_befriend] <;> simp
  w9 := by
    right
    intro u hu
    rw [agents_befriend] at hu
    exact ⟨u, .refl, Or.inl (by simpa [befriend] using hu)⟩

/-- "The typed implication that specifies these acts is Unfriend of Friendship:2": it is
well-formed. -/
theorem wf_unfriend : unfriend.WellFormed (sig 𝒢) where
  form := ⟨by simp [unfriend], by
    intro x hx; simp [unfriend] at hx; rw [agents_unfriend]; exact Or.inl hx, fun _ _ => rfl⟩
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [unfriend, nhAtom] at hl <;>
      rcases hl with rfl | rfl <;> simp [prim_iff, refl_iff, pers_iff, knows, friend, TA, TF]
  w2 := by
    intro l hl _; simp [unfriend, nhAtom] at hl
    rcases hl with rfl | rfl <;> simp [unfriend, Lit.toBody, Tm.map, bAtom]
  w3 := fun _ _ _ hf => absurd hf (not_func _)
  w4 := fun _ _ hc => absurd hc (not_comp _)
  w5 := fun h => by simp [unfriend] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨⟨_, initiator_unfriend⟩, fun _ => ⟨"Alice", by simp [unfriend], initiator_unfriend⟩⟩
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
        by decide, bAtom friend "Alice" "Bob", ⟨by simp [unfriend], rfl, rfl, prim_friend⟩, _,
        List.mem_singleton_self _, Tm.Occurs.leaf⟩), Or.inl (by simp [unfriend])⟩

/-! ## Introductory implications -/

/-- "Acquaint is introductory." -/
theorem acquaintI_introductory : acquaintI.Introductory :=
  ⟨_, _, acquaint_introductory knows⟩

theorem not_introductory_of_body {C : Imp TS} {l : BLit} (hl : l ∈ C.body)
    (hp : l.atom.pred ≠ Pred.person) : ¬ C.Introductory := by
  rintro ⟨x, y, -, -, -, -, hb, -⟩
  rcases (hb l).1 hl with rfl | rfl <;> exact hp rfl

/-- Introduce is not introductory: its body has `Alice:knows(Bob)`. -/
theorem introduce_not_introductory : ¬ introduce.Introductory :=
  not_introductory_of_body (l := bAtom knows "Alice" "Bob") (by simp [introduce]) (by simp [bAtom, knows])

theorem befriend_not_introductory : ¬ befriend.Introductory :=
  not_introductory_of_body (l := bAtom knows "Alice" "Bob") (by simp [befriend]) (by simp [bAtom, knows])

theorem unfriend_not_introductory : ¬ unfriend.Introductory :=
  not_introductory_of_body (l := bAtom friend "Alice" "Bob") (by simp [unfriend]) (by simp [bAtom, friend])

/-! ## The three contracts are well-formed -/

theorem head_acquaintI {l : HLit} (h : l ∈ acquaintI.head) : l.atom.pred = knows ∧ l.neg = false := by
  simp [acquaintI, acquaint, hAtom] at h; rcases h with rfl | rfl <;> simp
theorem head_introduce {l : HLit} (h : l ∈ introduce.head) : l.atom.pred = knows ∧ l.neg = false := by
  simp [introduce, hAtom] at h; subst h; simp
theorem head_befriend {l : HLit} (h : l ∈ befriend.head) : l.atom.pred = friend ∧ l.neg = false := by
  simp [befriend, hAtom] at h; rcases h with rfl | rfl <;> simp
theorem head_unfriend {l : HLit} (h : l ∈ unfriend.head) : l.atom.pred = friend ∧ l.neg = true := by
  simp [unfriend, nhAtom] at h; rcases h with rfl | rfl <;> simp

theorem body_acquaintI {l : BLit} (h : l ∈ acquaintI.body) : l.atom.pred = Pred.person := by
  simp [acquaintI, acquaint, Imp.personLit] at h; rcases h with rfl | rfl <;> simp
theorem body_introduce {l : BLit} (h : l ∈ introduce.body) :
    l.atom.pred = Pred.person ∨ l.atom.pred = knows := by
  simp [introduce, bAtom, Imp.personLit] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem body_befriend {l : BLit} (h : l ∈ befriend.body) :
    l.atom.pred = Pred.person ∨ l.atom.pred = knows ∨ l.atom.pred = friend := by
  simp [befriend, bAtom, nbAtom, Imp.personLit] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem body_unfriend {l : BLit} (h : l ∈ unfriend.body) :
    l.atom.pred = Pred.person ∨ l.atom.pred = friend := by
  simp [unfriend, bAtom, Imp.personLit] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

theorem augments_refl (C : Imp TS) : C.Augments C :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ => Iff.rfl⟩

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
  simp [introduce, acquaintI, acquaint] at this

/-- "Identity is well-formed." -/
theorem wf_identity : identity.WellFormed 𝒢 where
  imps := by intro n hn; simp [identity] at hn
  decls := by simp [Contract.DeclForm, identity]
  c1 := by constructor <;> intro n hn <;> simp [identity] at hn
  c2 := by simp [Contract.C2, identity, Contract.Declares]
  c3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro n hn; simp [identity] at hn
    · intro n hn; simp [identity] at hn
    · intro d hd hp; simp [identity] at hd; subst hd; simp at hp
  c4 := by intro n hn; simp [identity] at hn

theorem wf_acquaintance : acquaintance.WellFormed 𝒢 where
  imps := by
    intro n hn; simp [acquaintance, own] at hn
    rcases hn with rfl | rfl
    · exact wf_acquaintI
    · exact wf_introduce
  decls := by simp [Contract.DeclForm, acquaintance, knows]
  c1 := by
    constructor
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
    refine ⟨?_, ?_, ?_⟩
    · intro n hn; simp [acquaintance, own] at hn
      rcases hn with rfl | rfl <;> exact augments_refl _
    · intro n hn hi; simp [acquaintance, own] at hn
      rcases hn with rfl | rfl
      · refine ⟨rfl, rfl, ?_⟩
        intro n' hn' he; simp [acquaintance, own] at hn'
        rcases hn' with rfl | rfl
        · rfl
        · exact absurd he acquaintI_ne_introduce
      · exact absurd hi introduce_not_introductory
    · intro d hd _; simp [acquaintance] at hd; subst hd
      exact ⟨acquaintance, mem_𝒢.2 (Or.inr (Or.inl rfl)), rfl, "knows", acq_knows, TA, rfl⟩
  c4 := by
    intro n hn l hl _; simp [acquaintance, own] at hn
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
  c1 := by
    constructor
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
    refine ⟨?_, ?_, ?_⟩
    · intro n hn; simp [friendship, own] at hn
      rcases hn with rfl | rfl <;> exact augments_refl _
    · intro n hn hi; simp [friendship, own] at hn
      rcases hn with rfl | rfl
      · exact absurd hi befriend_not_introductory
      · exact absurd hi unfriend_not_introductory
    · intro d hd _; simp [friendship] at hd; subst hd
      exact ⟨friendship, mem_𝒢.2 (Or.inr (Or.inr rfl)), rfl, "friend", fr_friend, TF, rfl⟩
  c4 := by
    intro n hn l hl hneg; simp [friendship, own] at hn
    rcases hn with rfl | rfl
    · rw [(head_befriend hl).1]; simp [friend]
    · rw [(head_unfriend hl).2] at hneg; simp at hneg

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

/-- "Identity is well-formed and has no introductory implication": it is not syntactically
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
  simp [noGuard, acquaintI, acquaint, Imp.personLit] at hl
  rcases hl with rfl | rfl <;> simp at ht

theorem noGuard_connected {u v : Var} (h : noGuard.Connected (sig 𝒢) u v) : u = v := by
  induction h with
  | refl => rfl
  | tail _ h _ => rcases h with h | h <;> exact absurd h.2.2.2 noGuard_no_atom

theorem noGuard_agents {x : Var} : x ∈ noGuard.agents ↔ x = "Alice" ∨ x = "Bob" :=
  agents_acquaintI

/-- "fails Volition: its graph has no edge, so `Alice` and `Bob` are two connected components,
and neither has a guard." -/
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

/-- "It also has no initiator." -/
theorem noGuard_no_initiator (x : Var) : ¬ noGuard.Initiator (sig 𝒢) x := by
  rintro ⟨hx, h⟩
  have hA : "Alice" ∈ noGuard.vars := Or.inl (Or.inl ⟨_, List.mem_cons_self, Or.inl rfl⟩)
  have hB : "Bob" ∈ noGuard.vars :=
    Or.inl (Or.inl ⟨hAtom knows "Bob" "Alice", by simp [noGuard, acquaintI, acquaint], Or.inl rfl⟩)
  rcases noGuard_agents.1 hx with rfl | rfl
  · exact noGuard_not_given (h "Bob" hB (by decide))
  · exact noGuard_not_given (h "Alice" hA (by decide))

theorem noGuard_not_w7 : ¬ noGuard.W7 (sig 𝒢) := fun h => h.1.elim noGuard_no_initiator

/-! ## Deliver proposal of DAO:3 -/

def steward : Pred := Pred.decl "DAO" "steward"
def proposal : Pred := Pred.decl "DAO" "proposal"
def listed : Pred := Pred.decl "DAO" "listed"
def delivered : Pred := Pred.decl "DAO" "delivered"

/-- The declarations of the four predicates of Deliver proposal, each primitive. -/
def daoSig : Sig where
  primitive φ := φ = steward ∨ φ = proposal ∨ φ = listed ∨ φ = delivered
  computable _ := False
  reflexive _ := False
  persistent _ := False
  functional _ := False

/-- "Deliver proposal of DAO:3 is an implication with no guard":
`Alice:delivered(Prop, Delos, Bob), Bob:proposal(Prop, Delos) ← Alice:steward(Delos),
Alice:proposal(Prop, Delos), Alice:listed(Bob, Delos), ¬Alice:delivered(Prop, Delos, Bob),
¬Bob:proposal(Prop, Delos)`. -/
def deliver : Imp TS where
  head := [⟨false, "Alice", ⟨delivered, [Tm.leaf "Prop", Tm.leaf "Delos", Tm.leaf "Bob"]⟩⟩,
    ⟨false, "Bob", ⟨proposal, [Tm.leaf "Prop", Tm.leaf "Delos"]⟩⟩]
  body := [⟨false, "Alice", ⟨steward, [Tm.leaf (some "Delos")]⟩⟩,
    ⟨false, "Alice", ⟨proposal, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos")]⟩⟩,
    ⟨false, "Alice", ⟨listed, [Tm.leaf (some "Bob"), Tm.leaf (some "Delos")]⟩⟩,
    ⟨true, "Alice", ⟨delivered, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
      Tm.leaf (some "Bob")]⟩⟩,
    ⟨true, "Bob", ⟨proposal, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos")]⟩⟩]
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
    ⟨false, "Alice", ⟨proposal, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos")]⟩⟩ :=
  ⟨by simp [deliver], rfl, rfl, by simp [daoSig]⟩

theorem deliver_edge : deliver.Edge daoSig "Alice" "Bob" :=
  ⟨agents_deliver.2 (by simp), agents_deliver.2 (by simp), by decide, _, deliver_listed, _,
    List.mem_cons_self, Tm.Occurs.leaf⟩

theorem isInstance_leaf (v : Var) : Tm.IsInstance (Tm.leaf (some v)) (Tm.leaf v) := by
  simpa [Tm.map] using Tm.isInstance_map_some (Tm.leaf v)

/-- Deliver proposal of DAO:3 is well-formed. -/
theorem wf_deliver : deliver.WellFormed daoSig where
  form := ⟨by simp [deliver], by intro x hx; simp [deliver] at hx, by
    intro x hx; rw [agents_deliver] at hx
    show (if x = "Alice" ∨ x = "Bob" then ExTy.agent else ExTy.data) = ExTy.agent
    simp [hx]⟩
  w1 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [deliver] at hl <;>
      rcases hl with rfl | rfl <;> simp [daoSig]
  w2 := by
    intro l hl hn; simp [deliver] at hl; rcases hl with rfl | rfl <;> simp at hn
  w3 := fun _ _ _ hf => hf.elim
  w4 := fun _ _ hc => hc.elim
  w5 := by
    refine fun _ => ⟨fun x hx => ?_, Or.inl ⟨_, List.mem_cons_self, rfl,
      ⟨true, "Alice", ⟨delivered, [Tm.leaf (some "Prop"), Tm.leaf (some "Delos"),
        Tm.leaf (some "Bob")]⟩⟩, by simp [deliver], rfl, rfl, rfl,
      .cons (isInstance_leaf "Prop") (.cons (isInstance_leaf "Delos")
        (.cons (isInstance_leaf "Bob") .nil))⟩⟩
    rw [agents_deliver] at hx
    rcases hx with rfl | rfl <;> simp [deliver]
  w6 := fun h => absurd rfl h
  w7 := by
    refine ⟨⟨"Alice", agents_deliver.2 (by simp), ?_⟩, fun h => absurd rfl h⟩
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

/-- The agents are the natural numbers, and the persons the even numbers.  No predicate is
computable. -/
def W : World TS ℕ where
  person n := n % 2 = 0
  countable := inferInstance
  persons_infinite := Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n)
    (fun a b h => by have : 2 * a = 2 * b := h; omega) (fun n => by simp)
  others_infinite := Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n + 1)
    (fun a b h => by have : 2 * a + 1 = 2 * b + 1 := h; omega) (fun n => by simp)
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
  compTrue _ _ := False

/-- The assumptions of Definition (Operational semantics) hold of the world and of Identity,
Acquaintance and Friendship. -/
theorem setting : Setting W 𝒢 where
  wf := wf_𝒢
  contract_values := by rintro τ rfl t; rfl
  comp_functional := fun _ _ _ hc => absurd hc (not_comp _)

end Grassroots.Calculus.Examples
