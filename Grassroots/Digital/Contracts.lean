/-
Grassroots Contracts: The Digital Sphere, Section 3, Definition (Digital contracts).
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.

Here `𝒢` is any set of contracts, and `𝒢^D` is `𝒢` with Digital Proxy.  `DigitalG.lean` takes as
this `𝒢` the set of the contracts Digital `G` of the paper, and has the map `μ` on the terms.
-/
import Grassroots.Calculus.Meeting

namespace Grassroots.Digital

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-- What Section 3 takes: Identity, the canonical text of Digital Proxy, the proxy agents `D`,
the agents `P`, and the map `h` from the persons of `P` to `D`. -/
structure Sphere (TS : TypeSystem) (Ag : Type) where
  /-- Identity. -/
  ident : Contract TS
  /-- The canonical text of Digital Proxy. -/
  proxyText : String
  /-- "Let `D ⊂ Π` be a countably infinite set of agents that are not persons, the proxy
  agents." -/
  D : Set Ag
  /-- "Let `P ⊂ Π \ D` be finite and nonempty." -/
  P : Set Ag
  /-- "`h` a one-to-one map from the persons of `P` to `D`." -/
  h : Ag → Ag

namespace Sphere
variable (X : Sphere TS Ag)

/-- "`x` has `m` as a digital proxy `= proxy(x, m)`."
Difference: representation.  Decision 27. -/
def proxyPred : Pred := Pred.decl X.proxyText "proxy"

/-- "`m` is the digital proxy of `x` `= proxy_of(m, x)`."
Difference: representation.  Decision 27. -/
def proxyOfPred : Pred := Pred.decl X.proxyText "proxy_of"

/-- A predicate that Digital Proxy declares. -/
def IsProxyPred (φ : Pred) : Prop := φ = X.proxyPred ∨ φ = X.proxyOfPred

/-- The variable `m` of Appoint. -/
def proxyVar : Var := "m"

/-- "The one implication of Appoint, Digital Proxy:1, which creates `m`:
`x:proxy(m), m:proxy_of(x) ← x:person guarded by x`."
Difference: representation.  Decision 27. -/
def appointImp : Imp TS where
  head := [⟨false, Contract.undertaker, ⟨X.proxyPred, [Tm.leaf proxyVar]⟩⟩,
    ⟨false, proxyVar, ⟨X.proxyOfPred, [Tm.leaf Contract.undertaker]⟩⟩]
  body := [Imp.personLit Contract.undertaker]
  guards := [Contract.undertaker]
  ty := fun _ => TS.agent

/-- "Digital Proxy declares the primitive predicates `proxy` and `proxy_of`, the second
functional … Its supercontract is Digital Identity, and it has the one implication of Appoint."
Difference: none. -/
def proxyContract : Contract TS where
  name := "Digital Proxy"
  text := X.proxyText
  decls := [⟨X.proxyPred, false, false, false, false, X.proxyText⟩,
    ⟨X.proxyOfPred, false, false, false, true, X.proxyText⟩]
  imps := [⟨"Appoint", X.appointImp, "Digital Proxy", X.appointImp⟩]
  supers := [X.ident.text]

/-- "`𝒢^D` is the set of Digital Proxy and the contracts Digital `G` for `G ∈ 𝒢`."
Difference: representation.  Decision 25. -/
def digital (𝒢 : Set (Contract TS)) : Set (Contract TS) := insert X.proxyContract 𝒢

/-- The implication of Appoint in `𝒢^D`: its head has also `m:undertake(T_P)` and
`m:undertake(T)`, for the agent `m` that it creates. -/
noncomputable def appointIn : Imp TS := X.proxyContract.withUndertakings X.appointImp

/-- What Section 3 assumes.
Difference: reading.  Decision 26. -/
structure Valid (W : World TS Ag) (𝒢 : Set (Contract TS)) : Prop where
  /-- "Let `𝒢` be a set of contracts of the abstract sphere, as in Definition Syntax of the
  Calculus." -/
  setting : Setting W 𝒢
  /-- "With Identity in `𝒢`." -/
  ident_mem : X.ident ∈ 𝒢
  /-- Identity declares `person`. -/
  ident_person : X.ident.Declares Pred.person
  /-- "The canonical text of Digital Proxy is a term of the head of Appoint only." -/
  text_new : ∀ G ∈ 𝒢, G.text ≠ X.proxyText
  /-- The proxy agents "are not persons". -/
  proxy_not_person : ∀ d ∈ X.D, ¬ W.person d
  /-- "`P ⊂ Π \ D`." -/
  disjoint : ∀ p ∈ X.P, p ∉ X.D
  /-- `h` is "from the persons of `P` to `D`". -/
  h_mem : ∀ p ∈ X.P, W.person p → X.h p ∈ X.D
  /-- `h` is "one-to-one". -/
  h_inj : ∀ p ∈ X.P, W.person p → ∀ q ∈ X.P, W.person q → X.h p = X.h q → p = q

/-! ## The predicates of `𝒢^D` -/

variable {X} {W : World TS Ag} {𝒢 : Set (Contract TS)}

theorem proxyPred_ne : X.proxyPred ≠ X.proxyOfPred := by
  simp [proxyPred, proxyOfPred]

/-- A predicate of `𝒢`: `person`, `undertake`, or a pair of the canonical text of a contract of
`𝒢` and a name. -/
def OldPred (𝒢 : Set (Contract TS)) (φ : Pred) : Prop :=
  φ = Pred.person ∨ φ = Pred.undertake ∨ ∃ K ∈ 𝒢, ∃ name, φ = Pred.decl K.text name

theorem Valid.not_proxy_of_old (hX : X.Valid W 𝒢) {φ : Pred} (h : OldPred 𝒢 φ) :
    ¬ X.IsProxyPred φ := by
  rintro (h' | h') <;> rcases h with rfl | rfl | ⟨K, hK, name, rfl⟩
  · cases h'
  · cases h'
  · simp only [proxyPred, Pred.decl.injEq] at h'
    exact hX.text_new K hK h'.1
  · cases h'
  · cases h'
  · simp only [proxyOfPred, Pred.decl.injEq] at h'
    exact hX.text_new K hK h'.1

theorem Valid.wf (hX : X.Valid W 𝒢) : ContractSet.WellFormed 𝒢 := hX.setting.wf

theorem Valid.ident_supers (hX : X.Valid W 𝒢) : X.ident.supers = [] := by
  rcases (hX.wf.wf _ hX.ident_mem).c2.2 with h | h
  · exact h.2
  · exact absurd hX.ident_person h.1

theorem Valid.ident_text_ne (hX : X.Valid W 𝒢) : X.ident.text ≠ X.proxyText :=
  hX.text_new _ hX.ident_mem

/-- A predicate that a contract of `𝒢` declares is a predicate of `𝒢`. -/
theorem Valid.old_of_declares (hX : X.Valid W 𝒢) {G : Contract TS} (hG : G ∈ 𝒢) {φ : Pred}
    (h : G.Declares φ) : OldPred 𝒢 φ := by
  obtain ⟨d, hd, rfl⟩ := h
  rcases ((hX.wf.wf G hG).decls.1 d hd).2 with h | ⟨name, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨G, hG, name, h⟩)

theorem Valid.old_of_hasPred (hX : X.Valid W 𝒢) {G : Contract TS} (hG : G ∈ 𝒢) {φ : Pred}
    (h : G.HasPred 𝒢 φ) : OldPred 𝒢 φ := by
  rcases h with h | ⟨K, hK, h⟩
  · exact hX.old_of_declares hG h
  · exact hX.old_of_declares hK.1 h

/-- The predicates of the implications of a contract of `𝒢` in `𝒢` are predicates of `𝒢`. -/
theorem Valid.old_of_impIn (hX : X.Valid W 𝒢) {G : Contract TS} (hG : G ∈ 𝒢) {C : Imp TS}
    (h : G.ImpIn C) :
    (∀ l ∈ C.head, OldPred 𝒢 l.atom.pred) ∧ (∀ l ∈ C.body, OldPred 𝒢 l.atom.pred) := by
  have key : ∀ n ∈ G.imps, (∀ l ∈ n.imp.head, OldPred 𝒢 l.atom.pred) ∧
      (∀ l ∈ n.imp.body, OldPred 𝒢 l.atom.pred) := by
    intro n hn
    obtain ⟨h1, h2⟩ := (hX.wf.wf G hG).c1.1 n hn
    constructor
    · intro l hl
      rcases h1 l hl with h | h
      · exact hX.old_of_hasPred hG h
      · exact Or.inr (Or.inl h)
    · intro l hl
      rcases h2 l hl with h | h
      · exact hX.old_of_hasPred hG h
      · exact Or.inr (Or.inl h)
  rcases h with rfl | ⟨n, hn, rfl⟩
  · constructor
    · intro l hl
      simp only [Contract.impliedUndertaking, List.mem_singleton] at hl
      subst hl
      exact Or.inr (Or.inl rfl)
    · intro l hl
      simp only [Contract.impliedUndertaking, List.mem_cons, List.mem_map] at hl
      rcases hl with rfl | ⟨T, -, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · constructor
    · intro l hl
      rcases Contract.mem_withUndertakings_head.1 hl with h | ⟨x, -, -, T, -, rfl⟩
      · exact (key n hn).1 l h
      · exact Or.inr (Or.inl rfl)
    · exact (key n hn).2

/-! ## The declarations of `𝒢^D` -/

theorem sig_digital_reflexive (φ : Pred) :
    (sig (X.digital 𝒢)).reflexive φ ↔ (sig 𝒢).reflexive φ := by
  constructor
  · rintro ⟨G, hG, d, hd, hp, hr⟩
    rcases hG with rfl | hG
    · simp only [proxyContract, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> cases hr
    · exact ⟨G, hG, d, hd, hp, hr⟩
  · rintro ⟨G, hG, h⟩
    exact ⟨G, Or.inr hG, h⟩

theorem sig_digital_computable (φ : Pred) :
    (sig (X.digital 𝒢)).computable φ ↔ (sig 𝒢).computable φ := by
  constructor
  · rintro ⟨G, hG, d, hd, hp, hr⟩
    rcases hG with rfl | hG
    · simp only [proxyContract, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> cases hr
    · exact ⟨G, hG, d, hd, hp, hr⟩
  · rintro ⟨G, hG, h⟩
    exact ⟨G, Or.inr hG, h⟩

theorem sig_digital_primitive {φ : Pred} (h : ¬ X.IsProxyPred φ) :
    (sig (X.digital 𝒢)).primitive φ ↔ (sig 𝒢).primitive φ := by
  constructor
  · rintro (h1 | h1 | ⟨G, hG, d, hd, hp, hr⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · rcases hG with rfl | hG
      · simp only [proxyContract, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact absurd (Or.inl hp.symm) h
        · exact absurd (Or.inr hp.symm) h
      · exact Or.inr (Or.inr ⟨G, hG, d, hd, hp, hr⟩)
  · rintro (h1 | h1 | ⟨G, hG, h1⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨G, Or.inr hG, h1⟩)

/-- An atom of a predicate of `𝒢` is true at an agent by the declarations of `𝒢^D` if and only
if it is by those of `𝒢`. -/
theorem trueAt_digital {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (h : ¬ X.IsProxyPred s.pred) :
    TrueAt W (sig (X.digital 𝒢)) c p s ↔ TrueAt W (sig 𝒢) c p s := by
  have hm : model W (sig (X.digital 𝒢)) c p = model W (sig 𝒢) c p := by
    ext a
    simp only [model, Set.mem_ofPred_eq, sig_digital_reflexive]
  simp only [TrueAt, hm, sig_digital_computable, sig_digital_primitive h]

end Sphere

end Grassroots.Digital
