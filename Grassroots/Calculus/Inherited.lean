/-
Grassroots Contracts Calculus: a contract that inherits an introductory implication.
"If `C` or `C′` is introductory, then `C` is `C′`" (C3), of
a contract that inherits from Acquaintance, as Encounters does.  The set has Acquaintance and that
contract, each with Acquaint.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 05102100,
sections/01b-contract-object.tex and sections/01a-english.tex.
-/
import Grassroots.Calculus.Examples

namespace Grassroots.Calculus.Inherited

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Grassroots.Calculus Grassroots.Calculus.Examples

/-- The canonical text of the contract that inherits. -/
def TE : String := "Encounters"
/-- The canonical text of a contract that inherits from Acquaintance and from Encounters. -/
def TB : String := "Both"

/-- The predicate `knows` of the contract with canonical text `T` (S3). -/
def kn (T : String) : Pred := Pred.decl T "knows"

/-- A contract named `T` with `knows`, whose origin is Acquaintance, and with Acquaint, whose origin is
Acquaint of Acquaintance:1.  With `TA` for `T` it is Acquaintance with its first act, and with `TE` it
is what Encounters has of that by inheritance.  With `TB` it is what a contract has that inherits from the
two: Acquaint once, since "Acts of one origin are one act" (Definition Full text). -/
def withAcquaint (T : String) : Contract TS where
  name := T
  text := T
  decls := [⟨kn T, false, true, false, false, TA, false, none⟩]
  imps := [⟨"Acquaint", acquaint TS (kn T) [], TA, "Acquaint", acquaint TS (kn T) []⟩]
  supers := [TI]

/-- Identity, Acquaintance with its first act, Encounters with what it inherits of it, and a contract that
inherits it from the two. -/
def 𝒢 : Set (Contract TS) := {identity, withAcquaint TA, withAcquaint TE, withAcquaint TB}

theorem mem_𝒢 {G : Contract TS} : G ∈ 𝒢 ↔ G = identity ∨ G = withAcquaint TA ∨
    G = withAcquaint TE ∨ G = withAcquaint TB := by
  simp [𝒢]

theorem prim_iff (φ : Pred) : (sig 𝒢).primitive φ ↔
    φ = Pred.person ∨ φ = Pred.undertake ∨ φ = kn TA ∨ φ = kn TE ∨ φ = kn TB := by
  simp only [sig, mem_𝒢]
  constructor
  · rintro (h | h | ⟨G, rfl | rfl | rfl | rfl, d, hd, rfl, -⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    all_goals simp [identity, withAcquaint] at hd; subst hd; simp
  · rintro (h | h | rfl | rfl | rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨withAcquaint TA, Or.inr (Or.inl rfl), _, List.mem_singleton_self _, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨withAcquaint TE, Or.inr (Or.inr (Or.inl rfl)), _, List.mem_singleton_self _, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨withAcquaint TB, Or.inr (Or.inr (Or.inr rfl)), _, List.mem_singleton_self _, rfl, rfl, rfl⟩)

theorem not_comp (φ : Pred) : ¬ (sig 𝒢).computable φ := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, withAcquaint] at hd <;> subst hd <;> simp at hc

theorem not_func (φ : Pred) : ¬ (sig 𝒢).functional φ := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, withAcquaint] at hd <;> subst hd <;> simp at hc

theorem not_counted (φ : Pred) : ¬ (sig 𝒢).counted φ := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, withAcquaint] at hd <;> subst hd <;> simp at hc

theorem no_clause (φ : Pred) (cl : Clause TS) : ¬ (sig 𝒢).clause φ cl := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl | rfl, d, hd, -, hc⟩ <;>
    simp [identity, withAcquaint] at hd <;> subst hd <;> simp at hc

theorem pers_iff (φ : Pred) : (sig 𝒢).persistent φ ↔ φ = Pred.undertake := by
  simp only [sig, mem_𝒢]
  constructor
  · rintro (h | ⟨G, rfl | rfl | rfl | rfl, d, hd, rfl, hc⟩)
    · exact h
    all_goals simp [identity, withAcquaint] at hd; subst hd; simp at hc
  · intro h; exact Or.inl h

theorem not_refl_person : ¬ (sig 𝒢).reflexive Pred.person := by
  simp only [sig, mem_𝒢]
  rintro ⟨G, rfl | rfl | rfl | rfl, d, hd, h, hc⟩ <;>
    simp [identity, withAcquaint] at hd <;> subst hd <;> simp [kn] at h hc

theorem agents {T : String} {x : Var} :
    x ∈ (acquaint TS (kn T) []).agents ↔ x = "Alice" ∨ x = "Bob" := by
  simp only [Imp.agents, acquaint, knImp, aAtom, Imp.personLit, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simp at hl <;> rcases hl with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

theorem vars {T : String} {v : Var} (h : v ∈ (acquaint TS (kn T) []).vars) :
    v = "Alice" ∨ v = "Bob" := by
  simp [Imp.vars, Imp.headVars, Imp.bodyVars, acquaint, knImp, aAtom, Imp.personLit] at h
  tauto

theorem headVars {T : String} {v : Var} (h : v = "Alice" ∨ v = "Bob") :
    v ∈ (acquaint TS (kn T) []).headVars := by
  simp [Imp.headVars, acquaint, knImp, aAtom, Imp.personLit]
  tauto

theorem initiator (T : String) : (acquaint TS (kn T) []).Initiator (sig 𝒢) "Alice" := by
  refine ⟨agents.2 (by simp), fun v hv hne => ?_⟩
  exact .head (by simp [acquaint, knImp]) (headVars (vars hv))
    (Or.inr (Or.inr ⟨acquaint TS (kn T) [], ⟨_, _, acquaint_introductory (kn T) []⟩,
      Imp.Augments.refl _, agents.2 (by simp), agents.2 (vars hv)⟩))

theorem wf_acquaint {T : String} (hT : T = TA ∨ T = TE ∨ T = TB) :
    (acquaint TS (kn T) []).WellFormed (sig 𝒢) where
  form := ⟨by simp [acquaint, knImp], by
    intro x hx; simp [acquaint, knImp] at hx; rw [agents]; exact hx, fun _ _ => rfl, by
    intro l hl _ t ht; simp [acquaint, knImp, aAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp⟩
  typed := by
    refine fun l hl => ⟨fun hc => absurd hc (not_counted _), fun hr => ?_⟩
    simp [acquaint, knImp, aAtom, Imp.personLit] at hl
    rcases hl with (rfl | rfl) | (rfl | rfl)
    · exact ⟨_, rfl, fun w hw => rfl⟩
    · exact ⟨_, rfl, fun w hw => rfl⟩
    · exact absurd hr not_refl_person
    · exact absurd hr not_refl_person
  w1 := by
    have hp : (sig 𝒢).primitive (kn T) := (prim_iff _).2 (by rcases hT with rfl | rfl | rfl <;> simp)
    refine ⟨?_, ?_, ?_⟩ <;> intro l hl <;> simp [acquaint, knImp, aAtom] at hl <;>
      rcases hl with rfl | rfl <;> simp [pers_iff, hp]
  w2 := by
    intro l hl hn _; simp [acquaint, knImp, aAtom] at hl; rcases hl with rfl | rfl <;> simp at hn
  w3 := ⟨fun _ _ _ hf => absurd hf (not_func _), fun _ _ _ _ _ _ _ hc => absurd hc (not_counted _)⟩
  w4 := ⟨fun _ _ hc => absurd hc (not_comp _), fun _ _ _ hc => absurd hc (no_clause _ _)⟩
  w5 := fun h => by simp [acquaint, knImp] at h
  w6 := fun _ _ _ => trivial
  w7 := ⟨"Alice", initiator T, fun _ => by simp [acquaint, knImp]⟩
  w8 := by
    intro l hl _ t ht v hv _
    left
    simp [acquaint, knImp, aAtom] at hl
    rcases hl with rfl | rfl <;> simp at ht <;> subst ht <;> simp at hv <;> subst hv <;>
      rw [agents] <;> simp
  w9 := by
    right
    intro u hu
    rw [agents] at hu
    exact ⟨u, .refl, Or.inl (by simpa [acquaint, knImp] using hu)⟩

theorem mem_of {T : String} (hT : T = TA ∨ T = TE ∨ T = TB) : withAcquaint T ∈ 𝒢 :=
  mem_𝒢.2 (Or.inr (by rcases hT with rfl | rfl | rfl <;> simp))

theorem has_person (T : String) : (withAcquaint T).HasPred 𝒢 Pred.person :=
  Or.inr ⟨identity, ⟨mem_𝒢.2 (Or.inl rfl), by simp [withAcquaint, identity]⟩, _,
    List.mem_singleton_self _, rfl⟩

theorem declares_kn (T : String) : (withAcquaint T).Declares (kn T) := ⟨_, List.mem_singleton_self _, rfl⟩

theorem distinct {T : String} (T₁ T₂ name : String)
    (h : (withAcquaint T).HasPred 𝒢 (Pred.decl T₁ name)) (h' : (withAcquaint T).HasPred 𝒢 (Pred.decl T₂ name))
    (hT : T = TA ∨ T = TE ∨ T = TB) : T₁ = T₂ := by
  have key : ∀ T₁ name, (withAcquaint T).HasPred 𝒢 (Pred.decl T₁ name) → T₁ = T := by
    rintro T₁ name (⟨d, hd, hp⟩ | ⟨K, ⟨hK, hs⟩, d, hd, hp⟩)
    · simp [withAcquaint] at hd; subst hd; simp [kn] at hp; exact hp.1.symm
    · rcases mem_𝒢.1 hK with rfl | rfl | rfl | rfl
      · simp [identity] at hd; subst hd; simp at hp
      · simp [withAcquaint, TA, TI] at hs
      · simp [withAcquaint, TE, TI] at hs
      · simp [withAcquaint, TB, TI] at hs
  rw [key _ _ h, key _ _ h']

theorem wf_withAcquaint {T : String} (hT : T = TA ∨ T = TE ∨ T = TB) : (withAcquaint T).WellFormed 𝒢 where
  imps := by intro n hn; simp [withAcquaint] at hn; subst hn; exact wf_acquaint hT
  decls := by simp [Contract.DeclForm, withAcquaint, kn]
  clauses := by simp [withAcquaint]
  c1 := by
    have hh : ∀ l ∈ (acquaint TS (kn T) []).head, (withAcquaint T).Declares l.atom.pred := by
      intro l hl; simp [acquaint, knImp, aAtom] at hl
      rcases hl with rfl | rfl <;> exact declares_kn T
    refine ⟨?_, by simp [withAcquaint], ?_⟩
    · intro n hn; simp [withAcquaint] at hn; subst hn
      refine ⟨fun l hl => Or.inl (Or.inl (hh l hl)), fun l hl => Or.inl ?_⟩
      simp [acquaint, knImp, Imp.personLit] at hl
      rcases hl with rfl | rfl <;> exact has_person T
    · intro n hn; simp [withAcquaint] at hn; subst hn
      exact Or.inl fun l hl => Or.inl (hh l hl)
  c2 := by simp [Contract.C2, withAcquaint, Contract.Declares, kn]
  c3 := by
    refine ⟨?_, ?_, ?_, ?_, fun T₁ T₂ name h h' => distinct T₁ T₂ name h h' hT, ?_⟩
    · intro n hn; simp [withAcquaint] at hn; subst hn
      exact ⟨Imp.Augments.refl _, fun _ => Iff.rfl⟩
    · intro n hn _; simp [withAcquaint] at hn; subst hn
      exact .refl _
    · refine Contract.oneNamed_of_names fun n hn m hm _ => ?_
      simp only [withAcquaint, List.mem_cons, List.not_mem_nil, or_false] at hn hm
      rw [hn, hm]
    · intro d hd _; simp [withAcquaint] at hd; subst hd
      exact ⟨withAcquaint TA, rfl, "knows", declares_kn TA, T, rfl⟩
    · intro n hn m hm _
      simp only [withAcquaint, List.mem_cons, List.not_mem_nil, or_false] at hn hm
      rw [hn, hm]
      exact ⟨rfl, rfl⟩
  c4 := by
    intro n hn l hl; simp [withAcquaint] at hn; subst hn
    simp [acquaint, knImp, aAtom] at hl
    rcases hl with rfl | rfl <;> simp [kn]

/-- Acquaintance with its first act, the contract that inherits that act, and the contract that inherits it
from these two are, with Identity, a set of contracts of Definition (Syntax). -/
theorem wf_inherited : ContractSet.WellFormed 𝒢 where
  wf := by
    intro G hG
    rcases mem_𝒢.1 hG with rfl | rfl | rfl | rfl
    · exact {
        imps := by intro n hn; simp [identity] at hn
        decls := by simp [Contract.DeclForm, identity]
        clauses := by simp [identity]
        c1 := by simp [Contract.C1, identity]
        c2 := by simp [Contract.C2, identity, Contract.Declares]
        c3 := by
          refine ⟨by simp [identity], by simp [identity], by simp [identity], ?_, ?_, by simp [identity]⟩
          · intro d hd hp; simp [identity] at hd; subst hd; simp at hp
          · rintro T T' name (⟨d, hd, hp⟩ | ⟨K, ⟨-, hs⟩, -⟩)
            · simp [identity] at hd; subst hd; simp at hp
            · simp [identity] at hs
        c4 := by intro n hn; simp [identity] at hn }
    · exact wf_withAcquaint (Or.inl rfl)
    · exact wf_withAcquaint (Or.inr (Or.inl rfl))
    · exact wf_withAcquaint (Or.inr (Or.inr rfl))
  s1 := by
    intro G hG K hK h
    rcases mem_𝒢.1 hG with rfl | rfl | rfl | rfl <;> rcases mem_𝒢.1 hK with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [identity, withAcquaint, TI, TA, TE, TB] at h)
  s2 := by
    intro G hG T hT
    rcases mem_𝒢.1 hG with rfl | rfl | rfl | rfl
    · simp [identity] at hT
    all_goals
      simp [withAcquaint] at hT; subst hT
      exact ⟨identity, mem_𝒢.2 (Or.inl rfl), rfl, by simp [identity]⟩
  irrefl := by
    intro G hG
    rcases mem_𝒢.1 hG with rfl | rfl | rfl | rfl <;> simp [identity, withAcquaint, TI, TA, TE, TB]

/-- The contract that inherits Acquaint is syntactically grassroots by it. -/
theorem inherited_grassroots : (withAcquaint TE).SyntacticallyGrassroots 𝒢 :=
  ⟨withAcquaint TE, mem_of (Or.inr (Or.inl rfl)), Or.inl rfl, _, List.mem_cons_self, _, _,
    acquaint_introductory (kn TE) []⟩

end Grassroots.Calculus.Inherited
