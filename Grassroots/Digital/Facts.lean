/-
Grassroots Contracts: The Digital Sphere, Section 3: facts of the two kinds of acts of `𝒢^D` over
`P^h`, the acts of the contracts Digital `G` and the Appoint of a person.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.
-/
import Grassroots.Digital.Acts

namespace Grassroots.Digital

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

theorem tm_map_id {α : Type} (t : Tm α) : Tm.map id t = t := Tm.bind_leaf_eq t

theorem tm_map_id_fun {α : Type} : (Tm.map id : Tm α → Tm α) = id := funext tm_map_id

theorem mapLit_id (l : GLit Ag) : mapLit id l = l := by
  show (⟨l.neg, l.agent, ⟨l.atom.pred, l.atom.args.map (Tm.map id)⟩⟩ : GLit Ag) = l
  rw [tm_map_id_fun, List.map_id]

theorem mapPLit_id (l : PLit Ag) : mapPLit id l = l := by
  show (⟨l.neg, l.agent, ⟨l.atom.pred, l.atom.args.map (Tm.map (Option.map id))⟩⟩ : PLit Ag) = l
  rw [Option.map_id, tm_map_id_fun, List.map_id]

theorem mem_produce_single {c : Config Ag} {p q : Ag} {A s : GAtom Ag} :
    s ∈ produce c [⟨false, p, A⟩] q ↔ s ∈ c q ∨ (q = p ∧ s = A) := by
  simp only [produce, Set.mem_ofPred_eq, List.mem_singleton, Lit.mk.injEq]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl ⟨h, fun h' => by cases h'.1⟩
    · exact Or.inr ⟨trivial, h1, h2⟩

namespace Sphere
variable {X : Sphere TS Ag} {W : World TS Ag} {𝒢 : Set (Contract TS)}

/-! ## The agents -/

theorem Valid.h_not_mem (hX : X.Valid W 𝒢) {p : Ag} (hp : p ∈ X.P) (pers : W.person p) :
    X.h p ∉ X.P := fun h => hX.disjoint _ h (hX.h_mem p hp pers)

theorem Valid.h_not_person (hX : X.Valid W 𝒢) {p : Ag} (hp : p ∈ X.P) (pers : W.person p) :
    ¬ W.person (X.h p) := hX.proxy_not_person _ (hX.h_mem p hp pers)

theorem Valid.h_ne (hX : X.Valid W 𝒢) {p q : Ag} (hp : p ∈ X.P) (pers : W.person p) (hq : q ∈ X.P) :
    X.h p ≠ q := fun h => hX.h_not_mem hp pers (h ▸ hq)

/-- No agent of `P` has its place at a person of `P`. -/
theorem Valid.place_ne_person (hX : X.Valid W 𝒢) {p q : Ag} (hp : p ∈ X.P) (hq : q ∈ X.P)
    (pers : W.person q) : X.place W p ≠ q := by
  unfold place
  split_ifs with h
  · exact hX.h_ne hp h hq
  · rintro rfl
    exact h pers

/-- Two agents of `P` have different places. -/
theorem Valid.place_inj (hX : X.Valid W 𝒢) {p q : Ag} (hp : p ∈ X.P) (hq : q ∈ X.P)
    (h : X.place W p = X.place W q) : p = q := by
  unfold place at h
  split_ifs at h with h1 h2 h2
  · exact hX.h_inj p hp h1 q hq h2 h
  · exact absurd h (hX.h_ne hp h1 hq)
  · exact absurd h.symm (hX.h_ne hq h2 hp)
  · exact h

/-! ## The reading of a configuration -/

theorem read_person (c : Config Ag) {q : Ag} (hq : q ∈ X.P) (pers : W.person q) :
    X.read W c q = c (X.h q) \ {X.proxyOfAtom q, undertakeAtom X.proxyText} := by
  simp only [read, hq, pers, ite_true]

theorem read_other (c : Config Ag) {q : Ag} (hq : q ∈ X.P) (pers : ¬ W.person q) :
    X.read W c q = c q := by
  simp only [read, hq, pers, ite_true, ite_false]

theorem read_outside (c : Config Ag) {q : Ag} (hq : q ∉ X.P) : X.read W c q = ∅ := by
  simp only [read, hq, ite_false]

/-- The reading of a configuration is of the local states at the places. -/
theorem read_congr {c d : Config Ag} {q : Ag} (h : c (X.place W q) = d (X.place W q)) :
    X.read W c q = X.read W d q := by
  unfold place at h
  unfold read
  split_ifs with h1 h2
  · simp only [h2, ite_true] at h; rw [h]
  · simp only [h2, ite_false] at h; exact h
  · rfl

/-! ## The acts of the contracts Digital `G` -/

section Old
variable (hX : X.Valid W 𝒢) {a : Act TS Ag} (ha : a.IsAct W 𝒢)
include hX ha

theorem head_not_proxy {l : GLit Ag} (hl : l ∈ a.head W) : ¬ X.IsProxyPred l.atom.pred := by
  obtain ⟨l0, hl0, rfl⟩ := Act.mem_head.1 hl
  exact hX.not_proxy_of_old ((hX.old_of_impIn ha.mem ha.impIn).1 l0 hl0)

theorem body_not_proxy {l : PLit Ag} (hl : l ∈ a.body W) : ¬ X.IsProxyPred l.atom.pred := by
  obtain ⟨l0, hl0, rfl⟩ := Act.mem_body.1 hl
  exact hX.not_proxy_of_old ((hX.old_of_impIn ha.mem ha.impIn).2 l0 hl0)

/-- An act of Digital `G` appoints nobody. -/
theorem not_appoints (p : Ag) : ¬ X.Appoints W a p :=
  fun h => head_not_proxy hX ha h.proxy (Or.inl rfl)

theorem back_eq : X.back W a = id := by
  funext q
  unfold back
  split_ifs with h
  · obtain ⟨p, hp, -⟩ := h
    exact absurd hp (not_appoints hX ha p)
  · rfl

/-- "Then `g̃` is `g`." -/
theorem readHead_eq : X.readHead W a = {l | l ∈ a.head W} := by
  ext l'
  simp only [readHead, Set.mem_ofPred_eq, back_eq hX ha, mapLit_id]
  constructor
  · rintro ⟨l, hl, -, rfl⟩
    exact hl
  · intro hl
    exact ⟨l', hl, head_not_proxy hX ha hl, rfl⟩

theorem readBody_eq : X.readBody W a = {l | l ∈ a.body W} := by
  ext l'
  simp only [readBody, Set.mem_ofPred_eq, back_eq hX ha, mapPLit_id]
  constructor
  · rintro ⟨l, hl, -, rfl⟩
    exact hl
  · intro hl
    exact ⟨l', hl, body_not_proxy hX ha hl, rfl⟩

/-- An atom of `undertake` in the head of an act of a contract of `𝒢` is of the canonical text of
a contract of `𝒢`. -/
theorem undertake_text {l0 : HLit} (hl0 : l0 ∈ a.imp.head) (hneg : l0.neg = false)
    (hpred : l0.atom.pred = Pred.undertake) :
    ∃ K ∈ 𝒢, l0.atom.args.map (Tm.bind a.val) = [textTm K.text] := by
  have hG := ha.mem
  rcases ha.impIn with himp | ⟨n, hn, himp⟩
  · rw [himp] at hl0
    simp only [Contract.impliedUndertaking, List.mem_singleton] at hl0
    subst hl0
    exact ⟨_, hG, by simp [Contract.undLit, undertakeAtom, textTm]⟩
  · rw [himp] at hl0
    rcases Contract.mem_withUndertakings_head.1 hl0 with hin | ⟨x, -, -, T, hT, rfl⟩
    · obtain ⟨⟨t, hargs, ht⟩, -⟩ := ((hX.wf.wf _ hG).c4 n hn l0 hin hneg).2 hpred
      rcases ht with ⟨K, hK, rfl⟩ | ⟨v, rfl, hv⟩
      · exact ⟨K, hK, by rw [hargs]; simp [textTm]⟩
      · have hty : W.hasType (a.val v) (n.imp.ty v) := by
          have := ha.wellTyped v
          rw [himp] at this
          exact this
        obtain ⟨K, hK, hval⟩ := (hX.setting.contract_values _ hv _).1 hty
        exact ⟨K, hK, by rw [hargs]; simp [hval]⟩
    · rcases List.mem_cons.1 hT with rfl | hT
      · exact ⟨_, hG, by simp [Contract.undLit, undertakeAtom, textTm]⟩
      · obtain ⟨K, hK, rfl, -⟩ := hX.wf.s2 _ hG T hT
        exact ⟨K, hK, by simp [Contract.undLit, undertakeAtom, textTm]⟩

/-- No agent undertakes the terms of Digital Proxy by an act of Digital `G`. -/
theorem not_undertakes_proxy (p : Ag) : ¬ a.Undertakes W p X.proxyText := by
  intro hu
  obtain ⟨l0, hl0, e⟩ := Act.mem_head.1 hu
  simp only [Act.headLit, undertakeAtom, Lit.mk.injEq, Atom.mk.injEq] at e
  obtain ⟨hneg, -, hpred, hargs⟩ := e
  obtain ⟨K, hK, hk⟩ := undertake_text hX ha hl0 hneg hpred
  rw [hk] at hargs
  simp only [textTm, List.cons.injEq, Tm.const.injEq, Const.text.injEq, and_true] at hargs
  exact hX.text_new K hK hargs

/-- "`undertake` is persistent." -/
theorem no_neg_undertake {l : GLit Ag} (hl : l ∈ a.head W) (hn : l.neg = true) :
    l.atom.pred ≠ Pred.undertake := by
  obtain ⟨l0, hl0, rfl⟩ := Act.mem_head.1 hl
  rcases ha.impIn.head_cases hl0 with ⟨n, hn', -, hl0n⟩ | ⟨x, T, rfl⟩
  · intro hp
    exact ((hX.wf.wf _ ha.mem).imps n hn').w1.2.2 l0 hl0n hn (Or.inl hp)
  · cases hn

/-- An act of a contract of `𝒢` is ready by the declarations of `𝒢^D` if and only if it is ready
by those of `𝒢`. -/
theorem ready_digital_iff {c : Config Ag} : Ready W (X.digital 𝒢) c a ↔ Ready W 𝒢 c a := by
  have hund : ∀ p T, a.Undertakes W p T → ∀ K ∈ X.digital 𝒢, K.text = T → K ∈ 𝒢 := by
    intro p T hu K hK hT
    rcases hK with rfl | hK
    · subst hT
      exact absurd hu (not_undertakes_proxy hX ha p)
    · exact hK
  have ht : ∀ l ∈ a.body W, (TrueAt W (sig (X.digital 𝒢)) c l.agent l.atom ↔
      TrueAt W (sig 𝒢) c l.agent l.atom) :=
    fun l hl => trueAt_digital (body_not_proxy hX ha hl)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun l hl => ⟨fun hn => (ht l hl).1 ((h1 l hl).1 hn),
      fun hn h => (h1 l hl).2 hn ((ht l hl).2 h)⟩, h2, h3, h4,
      fun p T hu K hK hT => h5 p T hu K (Or.inr hK) hT⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun l hl => ⟨fun hn => (ht l hl).2 ((h1 l hl).1 hn),
      fun hn h => (h1 l hl).2 hn ((ht l hl).1 h)⟩, h2, h3, h4,
      fun p T hu K hK hT => h5 p T hu K (hund p T hu K hK hT) hT⟩

/-- D2 of an act of Digital `G` with participants in `P`: it is ready in the reading. -/
theorem d2_iff_old {c : Config Ag} (hp : a.participants W ⊆ X.P) :
    ReadyOf W (X.digital 𝒢) c a.contract.text (X.readHead W a) (X.readBody W a)
      (X.back W a '' a.participants W) (X.back W a '' a.guards W) (a.created W ∩ X.P) ↔
    Ready W 𝒢 c a := by
  rw [readHead_eq hX ha, readBody_eq hX ha, back_eq hX ha, Set.image_id, Set.image_id,
    Set.inter_eq_left.2 (fun q hq => hp (Act.created_subset hq)), ← ready_iff]
  exact ready_digital_iff hX ha

theorem d1_iff_old {c : Config Ag} :
    X.D1 W c a ↔ ∀ q ∈ a.participants W, W.person q → X.Represented c q := by
  constructor
  · intro h q hq pers
    exact (h.1 q hq pers).resolve_right (not_appoints hX ha q)
  · intro h
    exact ⟨fun q hq pers => Or.inl (h q hq pers), fun q hq => absurd hq (not_appoints hX ha q)⟩

theorem bar_old : X.bar a = a := by
  unfold bar
  split_ifs with h
  · exact absurd (by rw [h]; rfl) (hX.text_new _ ha.mem)
  · rfl

/-- Lemma (Projection) (2), of an act of Digital `G`: "R1 to R4 hold of `g` in `c̃` if and only if
they hold of `ḡ` in `α(c)`." -/
theorem dready_iff_old {c : Config Ag} (hp : a.participants W ⊆ X.P) :
    X.DReady W 𝒢 c a ↔ X.D1 W c a ∧ Ready W 𝒢 (X.read W c) a := by
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, (d2_iff_old hX ha hp).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun q hq => Or.inl (hp hq), h1, (d2_iff_old hX ha hp).2 h2⟩

theorem mem_dproduce_old {c : Config Ag} {q : Ag} {s : GAtom Ag} :
    s ∈ X.dproduce W c a q ↔
      (s ∈ c q ∧ ¬ ∃ l ∈ a.head W, l.neg = true ∧ X.place W l.agent = q ∧ l.atom = s) ∨
      ∃ l ∈ a.head W, l.neg = false ∧ X.place W l.agent = q ∧ l.atom = s := by
  simp only [dproduce, Set.mem_ofPred_eq, readHead_eq hX ha]
  constructor
  · rintro (h | h | ⟨p, hp, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hp (not_appoints hX ha p)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- An act of Digital `G` changes the local state of no person of `P`. -/
theorem dproduce_person_old {c : Config Ag} (hp : a.participants W ⊆ X.P) {q : Ag}
    (hq : q ∈ X.P) (pers : W.person q) : X.dproduce W c a q = c q := by
  ext s
  rw [mem_dproduce_old hX ha]
  constructor
  · rintro (⟨h, -⟩ | ⟨l, hl, -, hpl, -⟩)
    · exact h
    · exact absurd hpl (hX.place_ne_person (hp (Act.head_agent_mem hl)) hq pers)
  · intro h
    refine Or.inl ⟨h, ?_⟩
    rintro ⟨l, hl, -, hpl, -⟩
    exact hX.place_ne_person (hp (Act.head_agent_mem hl)) hq pers hpl

theorem mem_dproduce_place_old {c : Config Ag} (hp : a.participants W ⊆ X.P) {q : Ag}
    (hq : q ∈ X.P) {s : GAtom Ag} :
    s ∈ X.dproduce W c a (X.place W q) ↔
      (s ∈ c (X.place W q) ∧ (⟨true, q, s⟩ : GLit Ag) ∉ a.head W) ∨
        (⟨false, q, s⟩ : GLit Ag) ∈ a.head W := by
  have key : ∀ b : Bool, (∃ l ∈ a.head W, l.neg = b ∧ X.place W l.agent = X.place W q ∧
      l.atom = s) ↔ (⟨b, q, s⟩ : GLit Ag) ∈ a.head W := by
    intro b
    constructor
    · rintro ⟨l, hl, hneg, hpl, rfl⟩
      have := hX.place_inj (hp (Act.head_agent_mem hl)) hq hpl
      subst this
      subst hneg
      exact hl
    · intro hl
      exact ⟨_, hl, rfl, rfl, rfl⟩
  rw [mem_dproduce_old hX ha, key true, key false]

/-- Lemma (Projection) (2), of an act of Digital `G`: "The act `g` adds or removes `s` at the
place of `p` where `ḡ` adds or removes `μ(s)` at `p`, so `α(c ⊙ g) = α(c) ⊕ h̄`." -/
theorem read_dproduce_old {c : Config Ag} (hp : a.participants W ⊆ X.P) :
    X.read W (X.dproduce W c a) = produce (X.read W c) (a.head W) := by
  funext q
  by_cases hq : q ∈ X.P
  · by_cases pers : W.person q
    · have hpl : X.place W q = X.h q := by simp [place, pers]
      have hm := fun s => mem_dproduce_place_old hX ha (c := c) hp hq (s := s)
      rw [hpl] at hm
      ext s
      rw [read_person _ hq pers]
      simp only [produce, Set.mem_ofPred_eq, read_person c hq pers, Set.mem_sdiff, hm]
      constructor
      · rintro ⟨⟨h1, h2⟩ | h1, h3⟩
        · exact Or.inl ⟨⟨h1, h3⟩, h2⟩
        · exact Or.inr h1
      · rintro (⟨⟨h1, h3⟩, h2⟩ | h1)
        · exact ⟨Or.inl ⟨h1, h2⟩, h3⟩
        · refine ⟨Or.inr h1, ?_⟩
          rintro (rfl | rfl)
          · exact head_not_proxy hX ha h1 (Or.inr rfl)
          · exact not_undertakes_proxy hX ha q h1
    · have hpl : X.place W q = q := by simp [place, pers]
      have hm := fun s => mem_dproduce_place_old hX ha (c := c) hp hq (s := s)
      rw [hpl] at hm
      ext s
      rw [read_other _ hq pers]
      simp only [produce, Set.mem_ofPred_eq, read_other c hq pers, hm]
  · rw [read_outside _ hq]
    ext s
    simp only [produce, Set.mem_ofPred_eq, read_outside c hq]
    constructor
    · intro h; exact absurd h (Set.notMem_empty s)
    · rintro (⟨h, -⟩ | h)
      · exact absurd h (Set.notMem_empty s)
      · exact absurd (hp (Act.head_agent_mem h)) hq

end Old

end Sphere

end Grassroots.Digital
