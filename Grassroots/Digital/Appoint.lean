/-
Grassroots Contracts: The Digital Sphere, Section 3: facts of the Appoint of a person, and of the
implied undertaking of Identity that corresponds to it.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.
-/
import Grassroots.Digital.Facts

namespace Grassroots.Digital

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

set_option linter.unusedSectionVars false

/-! ## An implied undertaking, with `p` for `x` -/

section Undertaking
variable {W : World TS Ag} {𝒢 : Set (Contract TS)} {b : Act TS Ag} {K : Contract TS} {p : Ag}
  (hc : b.contract = K) (himp : b.imp = K.impliedUndertaking)
  (hv : b.val Contract.undertaker = Tm.leaf p)
include himp hv

theorem undertaking_head : b.head W = [⟨false, p, undertakeAtom K.text⟩] := by
  simp [Act.head, himp, Act.headLit, Contract.impliedUndertaking, Contract.undLit, undertakeAtom,
    textTm, hv]

theorem undertaking_body : b.body W = (undertakeAct K p).body W := by
  rw [undertakeAct_body]
  simp [Act.body, himp, Act.bodyLit, Contract.impliedUndertaking, Contract.undLit,
    undertakeAtom, textTm, Imp.personLit, Lit.toBody, Tm.map, Function.comp_def, hv]

theorem undertaking_participants : b.participants W = {p} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [himp] at hx
    rw [Contract.impliedUndertaking_agents hx, hv]
    rfl
  · rintro rfl
    refine ⟨Contract.undertaker, ?_, by rw [hv]; rfl⟩
    rw [himp]
    exact Or.inl ⟨_, List.mem_singleton_self _, rfl⟩

theorem undertaking_guards : b.guards W = {p} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [himp] at hx
    simp only [Contract.impliedUndertaking, List.mem_singleton] at hx
    rw [hx, hv]
    rfl
  · rintro rfl
    refine ⟨Contract.undertaker, ?_, by rw [hv]; rfl⟩
    rw [himp]
    exact List.mem_singleton_self _

omit hv in
theorem undertaking_created : b.created W = ∅ := by
  ext q
  constructor
  · rintro ⟨x, hx, -⟩
    rw [himp] at hx
    exact absurd hx Contract.impliedUndertaking_not_creates
  · intro h
    exact absurd h (Set.notMem_empty q)

include hc in
/-- An implied undertaking with `p` for `x` is ready where the one with `p` for each variable
is. -/
theorem undertaking_ready_iff {c : Config Ag} :
    Ready W 𝒢 c b ↔ Ready W 𝒢 c (undertakeAct K p) := by
  rw [ready_iff, ready_iff, undertaking_head himp hv, undertaking_body himp hv,
    undertaking_participants himp hv, undertaking_guards himp hv, undertaking_created himp, hc,
    undertakeAct_head, undertakeAct_participants, undertakeAct_guards,
    undertaking_created (b := undertakeAct K p) (K := K) rfl]
  exact Iff.rfl

end Undertaking

namespace Sphere
variable {X : Sphere TS Ag} {W : World TS Ag} {𝒢 : Set (Contract TS)}

/-! ## The implication of Appoint -/

theorem proxyVar_ne : proxyVar ≠ Contract.undertaker := by decide

theorem appointImp_agents {x : Var} :
    x ∈ (X.appointImp : Imp TS).agents ↔ x = Contract.undertaker ∨ x = proxyVar := by
  constructor
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
    · simp only [appointImp, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [appointImp, List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨_, List.mem_cons_self, rfl⟩
    · exact Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-- Appoint "creates `m`". -/
theorem appointImp_creates {x : Var} : (X.appointImp : Imp TS).Creates x ↔ x = proxyVar := by
  constructor
  · rintro ⟨-, hag, hng, -⟩
    rcases appointImp_agents.1 hag with rfl | rfl
    · exact absurd (List.mem_singleton_self _) hng
    · rfl
  · rintro rfl
    refine ⟨by simp [appointImp], appointImp_agents.2 (Or.inr rfl), ?_, ?_⟩
    · intro h
      simp only [appointImp, List.mem_cons, List.not_mem_nil, or_false] at h
      exact proxyVar_ne h
    · rintro ⟨l, hl, h⟩
      simp only [appointImp, List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      rcases h with h | ⟨t, ht, -⟩
      · exact proxyVar_ne h.symm
      · simp [Imp.personLit] at ht

theorem appointIn_mem_head {l : HLit} : l ∈ (X.appointIn : Imp TS).head ↔
    l = ⟨false, Contract.undertaker, ⟨X.proxyPred, [Tm.leaf proxyVar]⟩⟩ ∨
    l = ⟨false, proxyVar, ⟨X.proxyOfPred, [Tm.leaf Contract.undertaker]⟩⟩ ∨
    l = Contract.undLit proxyVar X.proxyText ∨ l = Contract.undLit proxyVar X.ident.text := by
  unfold appointIn
  rw [Contract.mem_withUndertakings_head]
  constructor
  · rintro (h | ⟨x, hx, -, T, hT, rfl⟩)
    · simp only [appointImp, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have := appointImp_creates.1 hx
      subst this
      simp only [proxyContract, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl List.mem_cons_self
    · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact Or.inr ⟨proxyVar, appointImp_creates.2 rfl,
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, X.proxyText, List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨proxyVar, appointImp_creates.2 rfl,
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, X.ident.text,
        List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-! ## The Appoint of a person -/

namespace IsAppointOf
variable {a : Act TS Ag} {p : Ag} (ha : X.IsAppointOf W a p)
include ha

theorem agentX : W.agentOf (a.val Contract.undertaker) = p := by rw [ha.valX]; rfl

theorem agentM : W.agentOf (a.val proxyVar) = X.h p := by rw [ha.valM]; rfl

/-- The head of the Appoint of `p`. -/
theorem mem_head {l : GLit Ag} : l ∈ a.head W ↔
    l = ⟨false, p, X.proxyAtom (X.h p)⟩ ∨ l = ⟨false, X.h p, X.proxyOfAtom p⟩ ∨
    l = ⟨false, X.h p, undertakeAtom X.proxyText⟩ ∨
    l = ⟨false, X.h p, undertakeAtom X.ident.text⟩ := by
  have e1 : a.headLit W ⟨false, Contract.undertaker, ⟨X.proxyPred, [Tm.leaf proxyVar]⟩⟩ =
      ⟨false, p, X.proxyAtom (X.h p)⟩ := by
    simp [Act.headLit, ha.valX, ha.valM, proxyAtom]
  have e2 : a.headLit W ⟨false, proxyVar, ⟨X.proxyOfPred, [Tm.leaf Contract.undertaker]⟩⟩ =
      ⟨false, X.h p, X.proxyOfAtom p⟩ := by
    simp [Act.headLit, ha.valX, ha.valM, proxyOfAtom]
  have e3 : ∀ T, a.headLit W (Contract.undLit proxyVar T) = ⟨false, X.h p, undertakeAtom T⟩ := by
    intro T
    simp [Act.headLit, Contract.undLit, ha.valM, undertakeAtom, textTm]
  rw [Act.mem_head, ha.imp]
  constructor
  · rintro ⟨l0, hl0, rfl⟩
    rcases appointIn_mem_head.1 hl0 with rfl | rfl | rfl | rfl
    · exact Or.inl e1
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr (Or.inl (e3 _)))
    · exact Or.inr (Or.inr (Or.inr (e3 _)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, appointIn_mem_head.2 (Or.inl rfl), e1⟩
    · exact ⟨_, appointIn_mem_head.2 (Or.inr (Or.inl rfl)), e2⟩
    · exact ⟨_, appointIn_mem_head.2 (Or.inr (Or.inr (Or.inl rfl))), e3 _⟩
    · exact ⟨_, appointIn_mem_head.2 (Or.inr (Or.inr (Or.inr rfl))), e3 _⟩

/-- The body of the Appoint of `p`. -/
theorem mem_body {l : PLit Ag} : l ∈ a.body W ↔ l = ⟨false, p, ⟨Pred.person, []⟩⟩ := by
  have e : a.bodyLit W (Imp.personLit Contract.undertaker) = ⟨false, p, ⟨Pred.person, []⟩⟩ := by
    simp [Act.bodyLit, Imp.personLit, ha.valX]
  have hb : (X.appointIn : Imp TS).body = [Imp.personLit Contract.undertaker] := rfl
  rw [Act.mem_body, ha.imp, hb]
  constructor
  · rintro ⟨l0, hl0, rfl⟩
    rw [List.mem_singleton] at hl0
    rw [hl0]
    exact e
  · rintro rfl
    exact ⟨_, List.mem_singleton_self _, e⟩

theorem imp_agents {x : Var} : x ∈ a.imp.agents ↔ x = Contract.undertaker ∨ x = proxyVar := by
  rw [ha.imp]
  unfold appointIn
  rw [Contract.withUndertakings_agents]
  exact appointImp_agents

/-- The Appoint of `p` has the "participants `p` and `h(p)`". -/
theorem mem_participants {q : Ag} : q ∈ a.participants W ↔ q = p ∨ q = X.h p := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases ha.imp_agents.1 hx with rfl | rfl
    · exact Or.inl ha.agentX
    · exact Or.inr ha.agentM
  · rintro (rfl | rfl)
    · exact ⟨_, ha.imp_agents.2 (Or.inl rfl), ha.agentX⟩
    · exact ⟨_, ha.imp_agents.2 (Or.inr rfl), ha.agentM⟩

theorem mem_guards {q : Ag} : q ∈ a.guards W ↔ q = p := by
  have hg : a.imp.guards = [Contract.undertaker] := by rw [ha.imp]; rfl
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hg, List.mem_singleton] at hx
    rw [hx]
    exact ha.agentX
  · rintro rfl
    exact ⟨Contract.undertaker, by rw [hg]; exact List.mem_singleton_self _, ha.agentX⟩

theorem mem_created {q : Ag} : q ∈ a.created W ↔ q = X.h p := by
  have hc : ∀ x, a.imp.Creates x ↔ x = proxyVar := by
    intro x
    rw [ha.imp]
    unfold appointIn
    rw [Contract.withUndertakings_creates]
    exact appointImp_creates
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(hc x).1 hx]
    exact ha.agentM
  · rintro rfl
    exact ⟨proxyVar, (hc _).2 rfl, ha.agentM⟩

/-- The volition of the Appoint of `p`. -/
theorem volition : a.volition W = X.appointVol p := by
  apply Volition.ext
  · ext q
    exact ha.mem_participants
  · ext l
    exact ha.mem_head

variable (hX : X.Valid W 𝒢) (hp : p ∈ X.P) (pers : W.person p)
include hX hp pers

omit hX in
/-- "Only the Appoint of `p` appoints `p`": the Appoint of `p` appoints `p` and no other
person. -/
theorem appoints_iff {q : Ag} : X.Appoints W a q ↔ q = p := by
  constructor
  · intro h
    rcases ha.mem_head.1 h.proxy with e | e | e | e
    · simp only [Lit.mk.injEq] at e
      exact e.2.1
    · simp [proxyAtom, proxyOfAtom, proxyPred, proxyOfPred] at e
    · simp [proxyAtom, undertakeAtom, proxyPred] at e
    · simp [proxyAtom, undertakeAtom, proxyPred] at e
  · intro e
    rw [e]
    exact ⟨hp, pers, ha.mem_created.2 rfl, ha.mem_head.2 (Or.inl rfl),
      ha.mem_head.2 (Or.inr (Or.inl rfl)), ha.mem_head.2 (Or.inr (Or.inr (Or.inr rfl)))⟩

omit hX in
theorem back_h : X.back W a (X.h p) = p := by
  unfold back
  split_ifs with h
  · exact (ha.appoints_iff hp pers).1 (Classical.choose_spec h).1
  · exact absurd ⟨p, (ha.appoints_iff hp pers).2 rfl, rfl⟩ h

omit hX in
theorem back_of_ne {q : Ag} (hq : q ≠ X.h p) : X.back W a q = q := by
  unfold back
  split_ifs with h
  · have h1 := (Classical.choose_spec h).2
    rw [(ha.appoints_iff hp pers).1 (Classical.choose_spec h).1] at h1
    exact absurd h1.symm hq
  · rfl

theorem back_p : X.back W a p = p := ha.back_of_ne hp pers (hX.h_ne hp pers hp).symm

/-- "Then `g̃` has the body `p:person` and the head `p:undertake(T_P)`, `p:undertake(T)`": its
head. -/
theorem mem_readHead {l : GLit Ag} : l ∈ X.readHead W a ↔
    l = ⟨false, p, undertakeAtom X.proxyText⟩ ∨ l = ⟨false, p, undertakeAtom X.ident.text⟩ := by
  have e : ∀ T, mapLit (X.back W a) ⟨false, X.h p, undertakeAtom T⟩ =
      ⟨false, p, undertakeAtom T⟩ := by
    intro T
    simp [mapLit, undertakeAtom, textTm, Tm.map, ha.back_h hp pers]
  have np : ∀ T, ¬ X.IsProxyPred (undertakeAtom T : GAtom Ag).pred := by
    intro T h
    rcases h with h | h <;> cases h
  constructor
  · rintro ⟨l0, hl0, hnp, rfl⟩
    rcases ha.mem_head.1 hl0 with rfl | rfl | rfl | rfl
    · exact absurd (Or.inl rfl) hnp
    · exact absurd (Or.inr rfl) hnp
    · exact Or.inl (e _)
    · exact Or.inr (e _)
  · rintro (rfl | rfl)
    · exact ⟨_, ha.mem_head.2 (Or.inr (Or.inr (Or.inl rfl))), np _, (e _).symm⟩
    · exact ⟨_, ha.mem_head.2 (Or.inr (Or.inr (Or.inr rfl))), np _, (e _).symm⟩

/-- The body of the reading of the Appoint of `p`. -/
theorem mem_readBody {l : PLit Ag} :
    l ∈ X.readBody W a ↔ l = ⟨false, p, ⟨Pred.person, []⟩⟩ := by
  have e : mapPLit (X.back W a) ⟨false, p, ⟨Pred.person, []⟩⟩ = ⟨false, p, ⟨Pred.person, []⟩⟩ := by
    simp [mapPLit, ha.back_p hX hp pers]
  have np : ¬ X.IsProxyPred Pred.person := by
    intro h
    rcases h with h | h <;> cases h
  constructor
  · rintro ⟨l0, hl0, -, rfl⟩
    rw [ha.mem_body.1 hl0]
    exact e
  · rintro rfl
    exact ⟨_, ha.mem_body.2 rfl, np, e.symm⟩

theorem mem_back_participants {q : Ag} : q ∈ X.back W a '' a.participants W ↔ q = p := by
  constructor
  · rintro ⟨q', hq', rfl⟩
    rcases ha.mem_participants.1 hq' with rfl | rfl
    · exact ha.back_p hX hp pers
    · exact ha.back_h hp pers
  · intro e
    rw [e]
    exact ⟨p, ha.mem_participants.2 (Or.inl rfl), ha.back_p hX hp pers⟩

theorem mem_back_guards {q : Ag} : q ∈ X.back W a '' a.guards W ↔ q = p := by
  constructor
  · rintro ⟨q', hq', rfl⟩
    rw [ha.mem_guards.1 hq']
    exact ha.back_p hX hp pers
  · intro e
    rw [e]
    exact ⟨p, ha.mem_guards.2 rfl, ha.back_p hX hp pers⟩

theorem not_mem_created_inter {q : Ag} : q ∉ a.created W ∩ X.P := by
  rintro ⟨h1, h2⟩
  rw [ha.mem_created.1 h1] at h2
  exact hX.h_not_mem hp pers h2

/-- "D1 holds of `g` in `c` if and only if `p` is not represented in `c`." -/
theorem d1_iff {c : Config Ag} : X.D1 W c a ↔ ¬ X.Represented c p := by
  constructor
  · intro h
    exact h.2 p ((ha.appoints_iff hp pers).2 rfl)
  · intro h
    refine ⟨fun q hq persq => Or.inr ?_, fun q hq => ?_⟩
    · rcases ha.mem_participants.1 hq with e | e
      · exact (ha.appoints_iff hp pers).2 e
      · rw [e] at persq
        exact absurd persq (hX.h_not_person hp pers)
    · rw [(ha.appoints_iff hp pers).1 hq]
      exact h

/-- D2 of the Appoint of `p`: R1 to R4 hold of its reading in `c̃` if and only if `c̃_p` has not
`undertake(T)`. -/
theorem d2_iff {c : Config Ag} :
    ReadyOf W (X.digital 𝒢) (X.read W c) a.contract.text (X.readHead W a) (X.readBody W a)
      (X.back W a '' a.participants W) (X.back W a '' a.guards W) (a.created W ∩ X.P) ↔
    undertakeAtom X.ident.text ∉ X.read W c p := by
  have hA := (ha.mem_readHead hX hp pers).2 (Or.inl rfl)
  have hB := (ha.mem_readHead hX hp pers).2 (Or.inr rfl)
  have htext : a.contract.text = X.proxyText := by rw [ha.contract]; rfl
  constructor
  · intro h
    exact (h.changes _ hB).1 rfl
  · intro hnot
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      rw [(ha.mem_readBody hX hp pers).1 hl]
      exact ⟨fun _ => Or.inl ⟨Or.inl rfl, ⟨Pred.person, []⟩, Or.inr (Or.inr ⟨pers, rfl, rfl⟩),
        rfl, List.Forall₂.nil⟩, fun h => by cases h⟩
    · intro l hl
      rcases (ha.mem_readHead hX hp pers).1 hl with rfl | rfl
      · refine ⟨fun _ h => ?_, fun h => by cases h⟩
        have h' : undertakeAtom X.proxyText ∈ X.read W c p := h
        rw [read_person c hp pers] at h'
        exact h'.2 (Or.inr rfl)
      · exact ⟨fun _ => hnot, fun h => by cases h⟩
    · intro q hq
      rw [(ha.mem_back_participants hX hp pers).1 hq, htext]
      exact Or.inr hA
    · intro q hq
      exact absurd hq (ha.not_mem_created_inter hX hp pers)
    · intro q T hm K hK hT
      have hq : q = p := by
        rcases (ha.mem_readHead hX hp pers).1 hm with e | e <;>
          exact congrArg (fun l : GLit Ag => l.agent) e
      subst hq
      refine ⟨?_, fun hng => absurd ((ha.mem_back_guards hX hp pers).2 rfl) hng⟩
      have hT' : T = X.proxyText ∨ T = X.ident.text := by
        rcases (ha.mem_readHead hX hp pers).1 hm with e | e
        · left
          simpa [undertakeAtom, textTm] using e
        · right
          simpa [undertakeAtom, textTm] using e
      rcases hK with rfl | hK
      · intro T'' hT''
        have : T'' = X.ident.text := by simpa [proxyContract] using hT''
        rw [this]
        exact Or.inr hB
      · rcases hT' with rfl | rfl
        · exact absurd hT (hX.text_new K hK)
        · have := hX.wf.s1 K hK _ hX.ident_mem hT
          rw [this, hX.ident_supers]
          intro T'' hT''
          cases hT''

/-- The Appoint of `p` is ready in `c` if and only if `p` is not represented in `c` and `c̃_p`
has not `undertake(T)`. -/
theorem dready_iff {c : Config Ag} :
    X.DReady W 𝒢 c a ↔ ¬ X.Represented c p ∧ undertakeAtom X.ident.text ∉ X.read W c p := by
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨(ha.d1_iff hX hp pers).1 h1, (ha.d2_iff hX hp pers).1 h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ?_, (ha.d1_iff hX hp pers).2 h1, (ha.d2_iff hX hp pers).2 h2⟩
    rcases ha.mem_participants.1 hq with e | e
    · exact Or.inl (e ▸ hp)
    · exact Or.inr ⟨p, (ha.appoints_iff hp pers).2 rfl, e⟩

/-! ### The act that corresponds to the Appoint of `p` -/

omit hX hp pers in
theorem bar_eq : X.bar a = ⟨X.ident, X.ident.impliedUndertaking, a.val⟩ := by
  unfold bar
  split_ifs with h
  · rfl
  · exact absurd ha.contract h

omit hX hp pers in
theorem bar_head : (X.bar a).head W = [⟨false, p, undertakeAtom X.ident.text⟩] := by
  rw [ha.bar_eq]
  exact undertaking_head rfl ha.valX

omit hX hp pers in
theorem bar_participants : (X.bar a).participants W = {p} := by
  rw [ha.bar_eq]
  exact undertaking_participants rfl ha.valX

omit hX hp pers in
theorem bar_guards : (X.bar a).guards W = {p} := by
  rw [ha.bar_eq]
  exact undertaking_guards rfl ha.valX

omit hX hp pers in
theorem bar_volition : (X.bar a).volition W = X.undVol p := by
  apply Volition.ext
  · exact ha.bar_participants
  · ext l
    show l ∈ (X.bar a).head W ↔ _
    rw [ha.bar_head, List.mem_singleton]
    exact Iff.rfl

omit hp pers in
/-- "The Appoint of `p` and the implied undertaking of Identity with `p` for `x`
correspond." -/
theorem bar_isAct : (X.bar a).IsAct W 𝒢 := by
  rw [ha.bar_eq]
  refine ⟨hX.ident_mem, Or.inl rfl, ?_, ?_⟩
  · intro x
    have := ha.wellTyped x
    rw [ha.imp] at this
    exact this
  · intro x hx y hy _ _ hne
    exact absurd ((impliedUndertaking_vars hx).trans (impliedUndertaking_vars hy).symm) hne

omit hp in
/-- The implied undertaking of Identity with `p` for `x` is ready in a configuration if and only
if `p` has not undertaken Identity in it. -/
theorem bar_ready_iff {c : Config Ag} :
    Ready W 𝒢 c (X.bar a) ↔ undertakeAtom X.ident.text ∉ c p := by
  rw [ha.bar_eq, undertaking_ready_iff (b := ⟨X.ident, X.ident.impliedUndertaking, a.val⟩)
    (K := X.ident) rfl rfl ha.valX]
  constructor
  · intro h
    refine (h.changes ⟨false, p, undertakeAtom X.ident.text⟩ ?_).1 rfl
    rw [undertakeAct_head]
    exact List.mem_singleton_self _
  · intro h
    refine undertakeAct_ready hX.wf hX.ident_mem pers ?_ h
    rw [hX.ident_supers]
    intro T hT
    cases hT

/-- Lemma (Projection) (2), of the Appoint of `p`: it is ready in `c` if and only if D1 holds of
it in `c` and the implied undertaking of Identity with `p` for `x` is ready in `α(c)`. -/
theorem dready_iff_bar {c : Config Ag} :
    X.DReady W 𝒢 c a ↔ X.D1 W c a ∧ Ready W 𝒢 (X.read W c) (X.bar a) := by
  rw [ha.dready_iff hX hp pers, ha.d1_iff hX hp pers, ha.bar_ready_iff hX pers]

/-! ### `c ⊙ g`, for the Appoint of `p` -/

/-- "The Appoint of `p` adds `undertake(T)` and `undertake(T_P)` at the place of `p`", and
`proxy(h(p))` to `c_p` and `proxy_of(p)` to `c_{h(p)}`. -/
theorem mem_dproduce {c : Config Ag} {q : Ag} {s : GAtom Ag} :
    s ∈ X.dproduce W c a q ↔ s ∈ c q ∨
      (q = X.h p ∧ (s = undertakeAtom X.proxyText ∨ s = undertakeAtom X.ident.text ∨
        s = X.proxyOfAtom p)) ∨ (q = p ∧ s = X.proxyAtom (X.h p)) := by
  have hpl : X.place W p = X.h p := by simp [place, pers]
  have hA := (ha.mem_readHead hX hp pers).2 (Or.inl rfl)
  have hB := (ha.mem_readHead hX hp pers).2 (Or.inr rfl)
  have happ := (ha.appoints_iff hp pers).2 rfl
  show (_ ∨ _ ∨ _) ↔ _
  constructor
  · rintro (⟨hs, -⟩ | ⟨l, hl, -, hplace, rfl⟩ | ⟨p', hp', h⟩)
    · exact Or.inl hs
    · rcases (ha.mem_readHead hX hp pers).1 hl with rfl | rfl
      · exact Or.inr (Or.inl ⟨hplace.symm.trans hpl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨hplace.symm.trans hpl, Or.inr (Or.inl rfl)⟩)
    · rw [(ha.appoints_iff hp pers).1 hp'] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, Or.inr (Or.inr h2)⟩)
  · rintro (hs | ⟨hq, hs | hs | hs⟩ | ⟨hq, hs⟩)
    · refine Or.inl ⟨hs, ?_⟩
      rintro ⟨l, hl, hneg, -⟩
      rcases (ha.mem_readHead hX hp pers).1 hl with rfl | rfl <;> cases hneg
    · exact Or.inr (Or.inl ⟨_, hA, rfl, hpl.trans hq.symm, hs.symm⟩)
    · exact Or.inr (Or.inl ⟨_, hB, rfl, hpl.trans hq.symm, hs.symm⟩)
    · exact Or.inr (Or.inr ⟨p, happ, Or.inr ⟨hq, hs⟩⟩)
    · exact Or.inr (Or.inr ⟨p, happ, Or.inl ⟨hq, hs⟩⟩)

/-- Lemma (Projection) (2), of the Appoint of `p`: "The Appoint of `p` adds `undertake(T)` and
`undertake(T_P)` at the place of `p`, and the reading has the first only, so
`α(c ⊙ g) = α(c) ⊕ h̄`." -/
theorem read_dproduce {c : Config Ag} :
    X.read W (X.dproduce W c a) = produce (X.read W c) ((X.bar a).head W) := by
  rw [ha.bar_head]
  have hne1 : (undertakeAtom X.ident.text : GAtom Ag) ≠ X.proxyOfAtom p := by
    simp [undertakeAtom, proxyOfAtom, proxyOfPred]
  have hne2 : (undertakeAtom X.ident.text : GAtom Ag) ≠ undertakeAtom X.proxyText := by
    simp [undertakeAtom, textTm, hX.ident_text_ne]
  funext q
  ext s
  rw [mem_produce_single]
  by_cases hq : q ∈ X.P
  · by_cases persq : W.person q
    · rw [read_person _ hq persq, read_person _ hq persq]
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
        ha.mem_dproduce hX hp pers]
      have hhq : X.h q ≠ p := hX.h_ne hq persq hp
      by_cases hqp : q = p
      · subst hqp
        constructor
        · rintro ⟨h1 | ⟨-, h1 | h1 | h1⟩ | ⟨h1, -⟩, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact absurd (Or.inr h1) h2
          · exact Or.inr ⟨rfl, h1⟩
          · exact absurd (Or.inl h1) h2
          · exact absurd h1 hhq
        · rintro (⟨h1, h2⟩ | ⟨-, h1⟩)
          · exact ⟨Or.inl h1, h2⟩
          · refine ⟨Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl h1)⟩), ?_⟩
            rw [h1]
            rintro (h | h)
            · exact hne1 h
            · exact hne2 h
      · have hhqp : X.h q ≠ X.h p := fun h => hqp (hX.h_inj q hq persq p hp pers h)
        constructor
        · rintro ⟨h1 | ⟨h1, -⟩ | ⟨h1, -⟩, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact absurd h1 hhqp
          · exact absurd h1 hhq
        · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
          · exact ⟨Or.inl h1, h2⟩
          · exact absurd h1 hqp
    · rw [read_other _ hq persq, read_other _ hq persq, ha.mem_dproduce hX hp pers]
      have hqp : q ≠ p := fun h => persq (h ▸ pers)
      have hqh : q ≠ X.h p := fun h => hX.h_not_mem hp pers (h ▸ hq)
      constructor
      · rintro (h1 | ⟨h1, -⟩ | ⟨h1, -⟩)
        · exact Or.inl h1
        · exact absurd h1 hqh
        · exact absurd h1 hqp
      · rintro (h1 | ⟨h1, -⟩)
        · exact Or.inl h1
        · exact absurd h1 hqp
  · rw [read_outside _ hq, read_outside _ hq]
    have hqp : q ≠ p := fun h => hq (h ▸ hp)
    constructor
    · intro h
      exact absurd h (Set.notMem_empty s)
    · rintro (h1 | ⟨h1, -⟩)
      · exact absurd h1 (Set.notMem_empty s)
      · exact absurd h1 hqp

/-- A person `q` of `P` is represented after the Appoint of `p` if and only if `q` was
represented or is `p`. -/
theorem represented_dproduce {c : Config Ag} {q : Ag} (hq : q ∈ X.P) :
    X.Represented (X.dproduce W c a) q ↔ X.Represented c q ∨ q = p := by
  unfold Represented
  rw [ha.mem_dproduce hX hp pers]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd (h ▸ hq) (hX.h_not_mem hp pers)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, by rw [h]⟩)

end IsAppointOf

end Sphere

end Grassroots.Digital
