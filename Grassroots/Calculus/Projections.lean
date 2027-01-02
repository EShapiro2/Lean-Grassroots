/-
Grassroots Contracts Calculus, Section 5, Proposition (Runs and activities), with its proof of
Appendix A.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 081d6300,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Activity
import Grassroots.Calculus.Persons

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-! ## The part of a configuration at a contract -/

/-- "The part of a configuration at `G` has, for each agent `p`, the atoms of `c_p` of the
predicates of `G`, and its atoms of `undertake`."  The two configurations have the same part at
`G`. -/
def PartEq (𝒢 : Set (Contract TS)) (G : Contract TS) (c c' : Config Ag) : Prop :=
  ∀ p (A : GAtom Ag), G.HasPred 𝒢 A.pred ∨ A.pred = Pred.undertake → (A ∈ c p ↔ A ∈ c' p)

theorem PartEq.refl (G : Contract TS) (c : Config Ag) : PartEq 𝒢 G c c := fun _ _ _ => Iff.rfl

theorem PartEq.symm {G : Contract TS} {c c' : Config Ag} (h : PartEq 𝒢 G c c') :
    PartEq 𝒢 G c' c := fun p A hA => (h p A hA).symm

theorem PartEq.trans {G : Contract TS} {c c' c'' : Config Ag} (h : PartEq 𝒢 G c c')
    (h' : PartEq 𝒢 G c' c'') : PartEq 𝒢 G c c'' := fun p A hA => (h p A hA).trans (h' p A hA)

/-- An act changes the two parts alike. -/
theorem PartEq.produce {G : Contract TS} {c c' : Config Ag} (h : PartEq 𝒢 G c c')
    (hd : List (GLit Ag)) :
    PartEq 𝒢 G (produce (sig 𝒢) c hd) (produce (sig 𝒢) c' hd) := fun p A hA =>
  produce_congr_pred hd (fun B hB => h p B (hB ▸ hA))

theorem PartEq.undertaken {G : Contract TS} {c c' : Config Ag} (h : PartEq 𝒢 G c c') {p : Ag}
    {T : String} (hu : Undertaken c p T) : Undertaken c' p T :=
  (h p (undertakeAtom T) (Or.inr rfl)).1 hu

/-- No local state has an atom of `person`. -/
def NoPerson (c : Config Ag) : Prop := ∀ p, ∀ A ∈ c p, A.pred ≠ Pred.person

/-- Whether an atom is true in a set of ground atoms depends on the atoms of its predicate. -/
theorem TrueIn.congr {M M' : Set (GAtom Ag)} {s : Atom (Tm (Option Ag))}
    (h : ∀ A ∈ M, A.pred = s.pred → A ∈ M') (ht : TrueIn M s) : TrueIn M' s := by
  obtain ⟨a, ha, hi⟩ := ht
  exact ⟨a, h a ha hi.1.symm, hi⟩

/-! ## The heads and the bodies of the acts of a contract -/

section
variable (hS : Setting W 𝒢)
include hS

/-- The predicates of a supercontract of `G` are predicates of `G`. -/
theorem Contract.HasPred.of_super {G K : Contract TS} (hG : G ∈ 𝒢) (hK : G.IsSuper 𝒢 K) {φ : Pred}
    (h : K.HasPred 𝒢 φ) : G.HasPred 𝒢 φ := by
  rcases h with h | ⟨K', ⟨hK', hT⟩, h⟩
  · exact Or.inr ⟨K, hK, h⟩
  · obtain ⟨K1, hK1, he, hsub⟩ := hS.wf.s2 G hG _ hK.2
    have := hS.wf.s1 K1 hK1 K hK.1 he
    subst this
    exact Or.inr ⟨K', ⟨hK', hsub _ hT⟩, h⟩

/-- A contract that declares a predicate of `G`, other than `person`, has only predicates of `G`. -/
theorem Contract.HasPred.of_declares {G K : Contract TS} (hG : G ∈ 𝒢) (hK : K ∈ 𝒢) {d : Decl TS}
    (hd : d ∈ K.decls) (hne : d.pred ≠ Pred.person) (h : G.HasPred 𝒢 d.pred) {φ : Pred}
    (hφ : K.HasPred 𝒢 φ) : G.HasPred 𝒢 φ := by
  have key : ∀ G' ∈ 𝒢, G'.Declares d.pred → G' = K := by
    rintro G' hG' ⟨d', hd', he⟩
    rcases ((hS.wf.wf K hK).decls.1 d hd).2.2.2 with h1 | ⟨n, h1⟩
    · exact absurd h1 hne
    · rcases ((hS.wf.wf G' hG').decls.1 d' hd').2.2.2 with h2 | ⟨n', h2⟩
      · exact absurd (he.symm.trans h2) hne
      · refine hS.wf.s1 _ hG' _ hK ?_
        rw [he, h1] at h2
        injection h2 with h2; exact h2.symm
  rcases h with h | ⟨K', hK', h⟩
  · rw [key G hG h]; exact hφ
  · have := key K' hK'.1 h
    subst this
    exact Contract.HasPred.of_super hS hG hK' hφ

/-- "The atom `φ(p)` of a reflexive predicate `φ` is true at `p` in each configuration, and a computable atom depends on the atoms of the
predicates of `G` only.  By C1 a defined atom of a predicate of `G` is true by atoms of these
predicates." -/
theorem TrueAt.partEq {G : Contract TS} (hG : G ∈ 𝒢) {c c' : Config Ag} (hpe : PartEq 𝒢 G c c')
    (hc : NoPerson c) (hc' : NoPerson c') {p : Ag} {s : Atom (Tm (Option Ag))}
    (hs : G.HasPred 𝒢 s.pred ∨ s.pred = Pred.undertake ∨ s.pred = Pred.person)
    (ht : TrueAt W (sig 𝒢) c p s) : TrueAt W (sig 𝒢) c' p s := by
  have hbase : ∀ s : Atom (Tm (Option Ag)),
      (G.HasPred 𝒢 s.pred ∨ s.pred = Pred.undertake ∨ s.pred = Pred.person) →
      TrueIn (base W (sig 𝒢) c p) s → TrueIn (base W (sig 𝒢) c' p) s := by
    intro s hs
    refine TrueIn.congr fun a ha hp => ?_
    rw [← hp] at hs
    have hloc : ∀ A : GAtom Ag, A.pred = a.pred → (A ∈ c p ↔ A ∈ c' p) := by
      intro A hA
      rcases hs with hs | hs | hs
      · exact hpe p A (Or.inl (hA ▸ hs))
      · exact hpe p A (Or.inr (hA.trans hs))
      · exact ⟨fun h1 => absurd (hA.trans hs) (hc p A h1),
          fun h1 => absurd (hA.trans hs) (hc' p A h1)⟩
    rcases ha with ha | ⟨h1, b, hb, hbp, h2⟩ | ⟨hcomp, h⟩
    · exact Or.inl (ha.imp (hloc a rfl).1 id)
    · exact Or.inr (Or.inl ⟨h1, b, (hloc b hbp).1 hb, hbp, h2⟩)
    · refine Or.inr (Or.inr ⟨hcomp, ?_⟩)
      have hs' : G.HasPred 𝒢 a.pred ∧ a.pred ≠ Pred.person := by
        have hne : a.pred ≠ Pred.person := fun h =>
          sig_primitive_not_computable hS.wf (Or.inl h) hcomp
        rcases hs with hs | hs | hs
        · exact ⟨hs, hne⟩
        · exact absurd hcomp (sig_primitive_not_computable hS.wf (Or.inr (Or.inl hs)))
        · exact absurd hs hne
      obtain ⟨K, hK, d, hd, hdp, hdc⟩ := hcomp
      refine (hS.comp_local K hK p a (c p) (c' p) ⟨d, hd, hdp, hdc⟩ (fun b hb => ?_)).1 h
      exact hpe p b (Or.inl (Contract.HasPred.of_declares hS hG hK hd (hdp ▸ hs'.2)
        (hdp ▸ hs'.1) hb))
  rw [trueAt_iff] at ht ⊢
  rcases ht with ht | ⟨cl, hcl, g, h1, h2, h3, h4⟩
  · exact Or.inl (hbase s hs ht)
  · refine Or.inr ⟨cl, hcl, g, h1, h2, h3, fun b hb => hbase _ ?_ (h4 b hb)⟩
    obtain ⟨K, hK, d, hd, hdp, hdc⟩ := id hcl
    have hs' : G.HasPred 𝒢 s.pred := by
      rcases hs with hs | hs | hs
      · exact hs
      · exact absurd hcl (sig_primitive_no_clause hS.wf (Or.inr (Or.inl hs)) cl)
      · exact absurd hcl (sig_primitive_no_clause hS.wf (Or.inl hs) cl)
    have hne : d.pred ≠ Pred.person := fun h =>
      sig_primitive_no_clause hS.wf (Or.inl (hdp ▸ h)) cl hcl
    rcases (hS.wf.wf K hK).c1.2.1 d hd cl hdc b hb with h | h
    · exact Or.inl (Contract.HasPred.of_declares hS hG hK hd hne (hdp ▸ hs') h)
    · exact Or.inr (Or.inl h)

/-- A head literal of `undertake` of an act is `p:undertake(T)`, with `T` the canonical text of a
contract of `𝒢`: by W1 and C4, and since "the canonical texts of the contracts of `𝒢` are the
values of the type contract". -/
theorem Act.head_undertake {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag} (hl : l ∈ a.head W (sig 𝒢))
    (hp : l.atom.pred = Pred.undertake) :
    l.neg = false ∧ ∃ K ∈ 𝒢, l.atom = undertakeAtom K.text := by
  obtain ⟨h, hh, rfl, -⟩ := Act.mem_head.1 hl
  have hund : ∀ x T, T ∈ a.contract.text :: a.contract.supers → h = Contract.undLit x T →
      (a.bodyLit W h).neg = false ∧ ∃ K ∈ 𝒢, (a.bodyLit W h).atom = undertakeAtom K.text := by
    rintro x T hT rfl
    refine ⟨rfl, ?_⟩
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨_, ha.mem, by simp [Act.bodyLit, Contract.undLit, undertakeAtom, textTm]⟩
    · obtain ⟨K, hK, rfl, -⟩ := hS.wf.s2 _ ha.mem T hT
      exact ⟨K, hK, by simp [Act.bodyLit, Contract.undLit, undertakeAtom, textTm]⟩
  rcases ha.impIn with himp | ⟨n, hn, himp⟩
  · rw [himp] at hh
    simp only [Contract.impliedUndertaking, List.mem_singleton] at hh
    exact hund _ _ List.mem_cons_self hh
  · rw [himp] at hh
    rcases Contract.mem_withUndertakings_head.1 hh with hin | ⟨x, -, -, T, hT, rfl⟩
    · have hpred : h.atom.pred = Pred.undertake := hp
      have hneg : h.neg = false := by
        by_contra hne
        have : h.neg = true := by simpa using hne
        exact ((hS.wf.wf _ ha.mem).imps n hn).w1.2.2 h hin this (by rw [hpred]; exact Or.inl rfl)
      refine ⟨hneg, ?_⟩
      obtain ⟨⟨t, hargs, ht⟩, -⟩ := ((hS.wf.wf _ ha.mem).c4 n hn h hin).2 hneg hpred
      rcases ht with ⟨K, hK, rfl⟩ | ⟨v, rfl, hv⟩
      · refine ⟨K, hK, ?_⟩
        simp [Act.bodyLit, hargs, hpred, undertakeAtom, textTm]
      · have hty := ha.wellTyped v (himp ▸ Act.occurs_vars (Or.inl hh) (t := Tm.leaf (some v)) (by simp [hargs])
          (v := v) (by simp))
        rw [himp] at hty
        obtain ⟨K, hK, hval⟩ := (hS.contract_values _ hv _).1 hty
        refine ⟨K, hK, ?_⟩
        simp [Act.bodyLit, hargs, hpred, undertakeAtom, hval, bodyVal, textTm, Tm.map]
    · exact hund x T hT rfl

/-- A head literal of `undertake` of an act, as the act's undertaking. -/
theorem Act.undertakes_of_head {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag}
    (hl : l ∈ a.head W (sig 𝒢)) (hp : l.atom.pred = Pred.undertake) {b : Act TS Ag}
    (hb : l ∈ b.head W (sig 𝒢)) : ∃ K ∈ 𝒢, b.Undertakes W (sig 𝒢) l.agent K.text := by
  obtain ⟨hneg, K, hK, hat⟩ := Act.head_undertake hS ha hl hp
  refine ⟨K, hK, ?_⟩
  have : l = ⟨false, l.agent, undertakeAtom K.text⟩ := by
    cases l
    simp only at hneg hat
    subst hneg hat
    rfl
  rw [Act.Undertakes, ← this]
  exact hb

/-- By C1, a head literal of an act of `G` has a predicate of `G`, or `undertake`. -/
theorem Act.head_pred {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag} (hl : l ∈ a.head W (sig 𝒢)) :
    a.contract.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake := by
  obtain ⟨h, hh, rfl, -⟩ := Act.mem_head.1 hl
  rcases ha.impIn.head_cases hh with ⟨n, hn, -, hin⟩ | ⟨x, T, rfl⟩
  · exact ((hS.wf.wf _ ha.mem).c1.1 n hn).1 h hin
  · exact Or.inr rfl

/-- By C1, a body literal of an act of `G` has a predicate of `G`, `undertake` or `person`. -/
theorem Act.body_pred {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : PLit Ag} (hl : l ∈ a.body W) :
    a.contract.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake ∨
      l.atom.pred = Pred.person := by
  obtain ⟨b, hb, rfl⟩ := Act.mem_body.1 hl
  rcases ha.impIn with himp | ⟨n, hn, himp⟩
  · rw [himp] at hb
    simp only [Contract.impliedUndertaking, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨T, -, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · rw [himp] at hb
    rcases ((hS.wf.wf _ ha.mem).c1.1 n hn).2 b hb with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- "An act that is not in the projection on `G` does not change the part of a configuration at
`G`.  It changes atoms of the predicates of its head, none a predicate of `G` or `undertake`." -/
theorem PartEq.of_not_inProjection {G : Contract TS} {a : Act TS Ag} (ha : a.IsAct W 𝒢)
    (hn : ¬ InProjection W 𝒢 G a) (c : Config Ag) :
    PartEq 𝒢 G c (Calculus.produce (sig 𝒢) c (a.head W (sig 𝒢))) := by
  have key : ∀ (l : GLit Ag), l ∈ a.head W (sig 𝒢) →
      ¬ (G.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) := by
    intro l hl hA
    apply hn
    rcases hA with hA | hA
    · exact Or.inr (Or.inl ⟨l, hl, hA⟩)
    · obtain ⟨hneg, K, hK, hat⟩ := Act.head_undertake hS ha hl hA
      refine Or.inr (Or.inr (Or.inr ⟨l.agent, K, hK, ?_⟩))
      have : l = ⟨false, l.agent, undertakeAtom K.text⟩ := by
        cases l
        simp only at hneg hat
        subst hneg hat
        rfl
      rw [Act.Undertakes, ← this]
      exact hl
  intro p A hA
  rw [mem_produce_iff (fun l hl _ hp => absurd (hp ▸ hA) (key l hl))]
  constructor
  · exact fun h => Or.inl ⟨h, fun l hl _ _ hi => key l hl (hi.1 ▸ hA)⟩
  · rintro (⟨h, -⟩ | hl)
    · exact h
    · exact absurd hA (key _ hl)

omit hS in
/-- "`undertake` is persistent": no act removes an undertaking. -/
theorem Act.undertaken_persists (hW : ContractSet.WellFormed 𝒢) {a : Act TS Ag}
    (ha : a.IsAct W 𝒢) {c : Config Ag} {p : Ag} {T : String} (hu : Undertaken c p T) :
    Undertaken (Calculus.produce (sig 𝒢) c (a.head W (sig 𝒢))) p T := by
  refine (mem_produce_iff (fun _ _ _ _ => sig_not_counted_undertake hW)).2
    (Or.inl ⟨hu, fun l hl hn _ hi => ?_⟩)
  obtain ⟨h, hh, rfl, -⟩ := Act.mem_head.1 hl
  exact (ha.impIn.wf hW ha.mem).w1.2.2 h hh hn (Or.inl hi.1)

omit hS in
/-- An agent whose local state is not empty after an act has undertaken a contract, if this holds
before the act. -/
theorem Act.undertakes_of_nonempty (hW : ContractSet.WellFormed 𝒢) {a : Act TS Ag}
    (ha : a.IsAct W 𝒢) {c : Config Ag} (hr : Ready W 𝒢 c a) {p : Ag}
    (ih : (c p).Nonempty → ∃ T, Undertaken c p T)
    (hne : (Calculus.produce (sig 𝒢) c (a.head W (sig 𝒢)) p).Nonempty) :
    ∃ T, Undertaken (Calculus.produce (sig 𝒢) c (a.head W (sig 𝒢))) p T := by
  by_cases h : (c p).Nonempty
  · obtain ⟨T, hT⟩ := ih h
    exact ⟨T, Act.undertaken_persists hW ha hT⟩
  · have hp : p ∈ a.participants W := by
      by_contra hp
      rw [produce_of_not_participant hp] at hne
      exact h hne
    rcases hr.r2 p hp with hu | hu
    · exact absurd ⟨_, hu⟩ h
    · refine ⟨a.contract.text, (mem_produce_iff (fun _ _ _ _ => sig_not_counted_undertake hW)).2 (Or.inr ?_)⟩
      simpa [Act.Undertakes, Atom.up, undertakeAtom, textTm, Tm.map] using hu

omit hS in
/-- In a run, an agent with a local state that is not empty has undertaken a contract, and an agent
for which a volition is willed is a person or has undertaken a contract. -/
theorem Run.undertakes (hW : ContractSet.WellFormed 𝒢) (r : Run W 𝒢 P) (n : ℕ) :
    (∀ p, ((r.state n).conf p).Nonempty → ∃ T, Undertaken (r.state n).conf p T) ∧
    ∀ x ∈ (r.state n).wills, W.person x.1 ∨
      W.operated x.1 ∧ ∃ T, Undertaken (r.state n).conf x.1 T := by
  refine r.induction (Inv := fun s => (∀ p, (s.conf p).Nonempty → ∃ T, Undertaken s.conf p T) ∧
    ∀ x ∈ s.wills, W.person x.1 ∨ W.operated x.1 ∧ ∃ T, Undertaken s.conf x.1 T) ?_ ?_ n
  · exact ⟨fun p ⟨A, hA⟩ => absurd hA (by simp [State.initial]),
      fun x hx => absurd hx (by simp [State.initial])⟩
  · intro n l hl ih
    have hstep := r.step n l hl
    generalize r.state n = s at ih hstep
    generalize r.state (n + 1) = s' at hstep
    cases hstep with
    | will _ _ hq _ =>
      refine ⟨ih.1, fun x hx => ?_⟩
      rcases hx with rfl | hx
      · exact hq.imp id (And.imp id fun h => ih.1 _ (Set.ne_empty_iff_nonempty.1 h))
      · exact ih.2 x hx
    | unwill _ => exact ⟨ih.1, fun x hx => ih.2 x hx.1⟩
    | act hm =>
      refine ⟨fun p hp => Act.undertakes_of_nonempty hW hm.isAct hm.ready (ih.1 p) hp,
        fun x hx => (ih.2 x hx.1).imp id (And.imp id ?_)⟩
      rintro ⟨T, hT⟩
      exact ⟨T, Act.undertaken_persists hW hm.isAct hT⟩

/-- "Whether R1, R2 and R4 hold of an act of `G` in a configuration depends on the part of the
configuration at `G` only."  The act is ready in a configuration with the same part at its
contract, if each agent that it creates has the empty local state there. -/
theorem Ready.of_partEq {a : Act TS Ag} (ha : a.IsAct W 𝒢) {c c' : Config Ag}
    (hpe : PartEq 𝒢 a.contract c c') (hc : NoPerson c) (hc' : NoPerson c')
    (hr : Ready W 𝒢 c a) (h3 : ∀ p ∈ a.created W, c' p = ∅) : Ready W 𝒢 c' a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    have hp := Act.body_pred hS ha hl
    refine ⟨fun hneg => TrueAt.partEq hS ha.mem hpe hc hc' hp ((hr.body l hl).1 hneg),
      fun hneg ht => ?_⟩
    exact (hr.body l hl).2 hneg (TrueAt.partEq hS ha.mem hpe.symm hc' hc hp ht)
  · intro p hp
    exact (hr.r2 p hp).imp hpe.undertaken id
  · intro p hp
    exact ⟨(hr.r3 p hp).1, h3 p hp⟩
  · intro p T hu K hK hT
    obtain ⟨h1, h2⟩ := hr.r4 p T hu K hK hT
    refine ⟨fun T' hT' => (h1 T' hT').imp hpe.undertaken id, fun hg hcr => ?_⟩
    exact ⟨(h2 hg hcr).1, hpe.undertaken (h2 hg hcr).2⟩

/-- Between two acts of the projection on `G`, a run does not change the part at `G`. -/
theorem Run.partEq_of_cnt_eq (r : Run W 𝒢 P) (G : Contract TS) {n n' : ℕ} (hle : n ≤ n')
    (h : cnt (actSel W 𝒢 G) r.label n = cnt (actSel W 𝒢 G) r.label n') :
    PartEq 𝒢 G (r.state n).conf (r.state n').conf := by
  induction n', hle using Nat.le_induction with
  | base => exact PartEq.refl _ _
  | succ m hm ih =>
    have h1 := cnt_mono (sel := actSel W 𝒢 G) (l := r.label) hm
    have h2 := cnt_le_succ (sel := actSel W 𝒢 G) (l := r.label) m
    have hnk : ¬ Kept (actSel W 𝒢 G) r.label m := by
      intro hk
      rw [cnt_succ_of_kept hk] at h
      omega
    refine (ih (by omega)).trans ?_
    cases hl : r.label m with
    | none => rw [(r.stop m hl).1]; exact PartEq.refl _ _
    | some l =>
      have hstep := r.step m l hl
      cases l with
      | will p i =>
        rw [show (r.state (m + 1)).conf = (r.state m).conf from
          funext fun q => hstep.conf_eq (fun a h => by cases h)]
        exact PartEq.refl _ _
      | unwill p i =>
        rw [show (r.state (m + 1)).conf = (r.state m).conf from
          funext fun q => hstep.conf_eq (fun a h => by cases h)]
        exact PartEq.refl _ _
      | act a =>
        obtain ⟨hmt, hst⟩ := hstep.mayBeTaken
        rw [hst]
        apply PartEq.of_not_inProjection hS hmt.isAct
        intro hin
        exact hnk ⟨_, hl, by rw [actSel_act hin]; simp⟩

theorem Run.partEq_of_cnt_eq' (r : Run W 𝒢 P) (G : Contract TS) {n n' : ℕ}
    (h : cnt (actSel W 𝒢 G) r.label n = cnt (actSel W 𝒢 G) r.label n') :
    PartEq 𝒢 G (r.state n).conf (r.state n').conf := by
  rcases Nat.le_total n n' with hle | hle
  · exact r.partEq_of_cnt_eq hS G hle h
  · exact (r.partEq_of_cnt_eq hS G hle h.symm).symm

omit hS in
/-- No local state of a run has an atom of `person`, by C4. -/
theorem Run.noPerson (hW : ContractSet.WellFormed 𝒢) (r : Run W 𝒢 P) (n : ℕ) :
    NoPerson (r.state n).conf := by
  refine r.induction (Inv := fun s => NoPerson s.conf) (fun p A hA => absurd hA (by simp [State.initial])) ?_ n
  intro n l hl ih
  have hstep := r.step n l hl
  cases l with
  | will p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih
  | unwill p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih
  | act a =>
    obtain ⟨hmt, hst⟩ := hstep.mayBeTaken
    rw [hst]
    intro p A hA
    rcases mem_produce hA with ⟨B, h1, rfl | ⟨-, m, rfl⟩⟩ | h1
    · exact ih p A h1
    · exact ih p B h1
    · exact Act.head_not_person hW hmt.isAct h1 rfl

omit hS in
/-- Each atom of a local state of a run is of a primitive predicate, by W1. -/
theorem Run.primitive (hW : ContractSet.WellFormed 𝒢) (r : Run W 𝒢 P) (n : ℕ) :
    ∀ p, ∀ A ∈ (r.state n).conf p, (sig 𝒢).primitive A.pred := by
  refine r.induction (Inv := fun s => ∀ p, ∀ A ∈ s.conf p, (sig 𝒢).primitive A.pred) (fun p A hA => absurd hA (by simp [State.initial])) ?_ n
  intro n l hl ih
  have hstep := r.step n l hl
  cases l with
  | will p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih
  | unwill p i =>
    rw [show (r.state (n + 1)).conf = (r.state n).conf from
      funext fun q => hstep.conf_eq (fun a h => by cases h)]
    exact ih
  | act a =>
    obtain ⟨hmt, hst⟩ := hstep.mayBeTaken
    rw [hst]
    intro p A hA
    rcases mem_produce hA with ⟨B, h1, rfl | ⟨-, m, rfl⟩⟩ | h1
    · exact ih p A h1
    · exact ih p B h1
    · exact Act.head_primitive hW hmt.isAct h1

end

/-! ## The configurations of the sequence -/

/-- The configuration after the first `k` acts of the sequence `s`. -/
noncomputable def confSeq (W : World TS Ag) (S : Sig TS) (s : ℕ → Option (Act TS Ag)) : ℕ → Config Ag
  | 0 => fun _ => ∅
  | k + 1 => match s k with
    | some a => produce S (confSeq W S s k) (a.head W S)
    | none => confSeq W S s k

theorem confSeq_some {S : Sig TS} {s : ℕ → Option (Act TS Ag)} {k : ℕ} {a : Act TS Ag} (h : s k = some a) :
    confSeq W S s (k + 1) = produce S (confSeq W S s k) (a.head W S) := by
  simp [confSeq, h]

theorem confSeq_none {S : Sig TS} {s : ℕ → Option (Act TS Ag)} {k : ℕ} (h : s k = none) :
    confSeq W S s (k + 1) = confSeq W S s k := by
  simp [confSeq, h]

section
variable (hS : Setting W 𝒢) {s : ℕ → Option (Act TS Ag)}
  (hacts : ∀ k a, s k = some a → a.IsAct W 𝒢)
include hS hacts

theorem confSeq_noPerson (k : ℕ) : NoPerson (confSeq W (sig 𝒢) s k) := by
  induction k with
  | zero => intro p A hA; exact absurd hA (by simp [confSeq])
  | succ k ih =>
    cases hk : s k with
    | none => rw [confSeq_none hk]; exact ih
    | some a =>
      rw [confSeq_some hk]
      intro p A hA
      rcases mem_produce hA with ⟨B, h1, rfl | ⟨-, m, rfl⟩⟩ | h1
      · exact ih p A h1
      · exact ih p B h1
      · exact Act.head_not_person hS.wf (hacts k a hk) h1 rfl

/-- "`undertake` is persistent." -/
theorem confSeq_undertaken {k k' : ℕ} (hle : k ≤ k') {p : Ag} {T : String}
    (hu : Undertaken (confSeq W (sig 𝒢) s k) p T) : Undertaken (confSeq W (sig 𝒢) s k') p T := by
  induction k', hle using Nat.le_induction with
  | base => exact hu
  | succ m _ ih =>
    cases hk : s m with
    | none => rw [confSeq_none hk]; exact ih
    | some a =>
      rw [confSeq_some hk]
      exact Act.undertaken_persists hS.wf (hacts m a hk) ih

variable {G : Contract TS} (r : Run W 𝒢 P)
  (hproj : projection W 𝒢 G s = projection W 𝒢 G r.speechActs)
include hproj

omit hacts in
/-- The run takes the next act of the sequence, if the projection on `G` has it, in a
configuration with the same part at `G`. -/
theorem exists_takes_of_part {k : ℕ} {x : Act TS Ag} (hk : s k = some x)
    (hin : InProjection W 𝒢 G x)
    (ih : ∃ n, cnt (actSel W 𝒢 G) r.label n = cnt (projSel W 𝒢 G) s k ∧
      PartEq 𝒢 G (confSeq W (sig 𝒢) s k) (r.state n).conf) :
    ∃ n, r.Takes n x ∧ cnt (actSel W 𝒢 G) r.label n = cnt (projSel W 𝒢 G) s k ∧
      PartEq 𝒢 G (confSeq W (sig 𝒢) s k) (r.state n).conf := by
  obtain ⟨n, hn, hpe⟩ := ih
  have hsel : projSel W 𝒢 G x = some x := by simp [projSel, hin]
  have h1 : projection W 𝒢 G s (cnt (projSel W 𝒢 G) s k) = some x := subseq_cnt hk hsel
  rw [hproj, projection_speechActs] at h1
  obtain ⟨n', b, hb, hbsel, hc⟩ := subseq_eq_some.1 h1
  obtain ⟨rfl, -⟩ := actSel_eq_some hbsel
  exact ⟨n', hb, hc, hpe.trans (r.partEq_of_cnt_eq' hS G (hn.trans hc.symm))⟩

/-- "For each `G`, the part at `G` of the configuration of `r` is then the part at `G` of the
configuration of `r_G` after the same number of acts of the projection on `G`." -/
theorem part_inv (k : ℕ) :
    ∃ n, cnt (actSel W 𝒢 G) r.label n = cnt (projSel W 𝒢 G) s k ∧
      PartEq 𝒢 G (confSeq W (sig 𝒢) s k) (r.state n).conf := by
  induction k with
  | zero => exact ⟨0, rfl, by rw [r.init]; exact PartEq.refl _ _⟩
  | succ k ih =>
    cases hk : s k with
    | none =>
      have hnk : ¬ Kept (projSel W 𝒢 G) s k := by
        rintro ⟨b, hb, -⟩
        rw [hk] at hb
        cases hb
      rw [confSeq_none hk, cnt_succ_of_not_kept hnk]
      exact ih
    | some x =>
      rw [confSeq_some hk]
      by_cases hin : InProjection W 𝒢 G x
      · obtain ⟨n, htk, hc, hpe⟩ := exists_takes_of_part hS r hproj hk hin ih
        have hkept : Kept (projSel W 𝒢 G) s k := ⟨x, hk, by simp [projSel, hin]⟩
        have hkept' : Kept (actSel W 𝒢 G) r.label n := ⟨_, htk, by rw [actSel_act hin]; simp⟩
        refine ⟨n + 1, by rw [cnt_succ_of_kept hkept, cnt_succ_of_kept hkept', hc], ?_⟩
        rw [(r.step n _ htk).mayBeTaken.2]
        exact hpe.produce _
      · obtain ⟨n, hn, hpe⟩ := ih
        have hnk : ¬ Kept (projSel W 𝒢 G) s k := by
          rintro ⟨b, hb, hsel⟩
          rw [hk] at hb
          cases hb
          exact hsel (by simp [projSel, hin])
        refine ⟨n, by rw [cnt_succ_of_not_kept hnk]; exact hn, ?_⟩
        exact (PartEq.of_not_inProjection hS (hacts k x hk) hin _).symm.trans hpe

end

/-! ## The acts of the sequence are ready -/

section
variable (hS : Setting W 𝒢) {s : ℕ → Option (Act TS Ag)}
  (hacts : ∀ k a, s k = some a → a.IsAct W 𝒢)
  (hall : ∀ G ∈ 𝒢, IsActivity W 𝒢 G P (projection W 𝒢 G s))
include hS hacts hall

/-- "Let `x` be the next act of `s`, of a contract `G`.  It is in the projection of `s` on `G`,
so `r_G` takes it, in a configuration with the same part at `G` …  So R1, R2 and R4 hold of `x`
in the last configuration `c` of `r`. …  So R3 holds of `x` in `c`."  "If `Q` has an agent, `r_G`
takes `x` after a Will of its volition for that agent.  So the volition is over `P`, and the agent is a person or
operated."  "So the local state
of that agent in `c` is not empty": the guard has undertaken a contract when `r_G` takes `x`. -/
theorem ready_confSeq {k : ℕ} {x : Act TS Ag} (hk : s k = some x)
    (h3 : ∀ p, (confSeq W (sig 𝒢) s k p).Nonempty → ∃ T, Undertaken (confSeq W (sig 𝒢) s k) p T) :
    Ready W 𝒢 (confSeq W (sig 𝒢) s k) x ∧ ∀ q ∈ x.guards W,
      (W.person q ∨ W.operated q ∧ confSeq W (sig 𝒢) s k q ≠ ∅) ∧ (x.volition W (sig 𝒢)).Over P := by
  have hx := hacts k x hk
  obtain ⟨r, -, hproj⟩ := hall _ hx.mem
  obtain ⟨n, htk, -, hpe⟩ := exists_takes_of_part hS r hproj hk (Or.inl (Or.inl rfl))
    (part_inv hS hacts r hproj k)
  have hmt := r.mayBeTaken htk
  refine ⟨Ready.of_partEq hS hx hpe.symm (r.noPerson hS.wf n) (confSeq_noPerson hS hacts k)
    hmt.ready ?_, ?_⟩
  · intro p hp
    by_contra hne
    obtain ⟨T, hT⟩ := h3 p (Set.ne_empty_iff_nonempty.1 hne)
    have := hpe.undertaken hT
    rw [Undertaken, (hmt.ready.r3 p hp).2] at this
    exact this
  · intro q hq
    have := (r.isOver hS.wf n).wills _ (hmt.willed q hq)
    refine ⟨((r.undertakes hS.wf n).2 _ (hmt.willed q hq)).imp id (And.imp id ?_), this.2.2.2⟩
    rintro ⟨T, hT⟩ he
    have := hpe.symm.undertaken hT
    rw [Undertaken, he] at this
    exact this

/-- An agent with an atom in its local state has undertaken a contract. -/
theorem confSeq_undertakes (k : ℕ) :
    ∀ p, (confSeq W (sig 𝒢) s k p).Nonempty → ∃ T, Undertaken (confSeq W (sig 𝒢) s k) p T := by
  induction k with
  | zero => rintro p ⟨A, hA⟩; exact absurd hA (by simp [confSeq])
  | succ k ih =>
    cases hk : s k with
    | none => rw [confSeq_none hk]; exact ih
    | some x =>
      have hr := (ready_confSeq hS hacts hall hk ih).1
      intro p hp
      rw [confSeq_some hk] at hp ⊢
      exact Act.undertakes_of_nonempty hS.wf (hacts k x hk) hr (ih p) hp

end

/-! ## The run of the sequence

"We define a run `r` of `𝒢` over `P` whose speech acts are `s`."  Before each act of `s` each
guard of the act wills its volition.  "After each act of `r` every `W_p` is empty." -/

section Machine
variable (W : World TS Ag) (S : Sig TS) (s : ℕ → Option (Act TS Ag))

open Classical in
/-- The guards of act `k` of the sequence, each once. -/
noncomputable def gList (k : ℕ) : List Ag :=
  match s k with
  | some a => (a.imp.guards.map fun x => W.agentOf (a.val x)).dedup
  | none => []

/-- The volition of act `k` of the sequence. -/
def gVol (k : ℕ) : Volition TS Ag :=
  match s k with
  | some a => a.volition W S
  | none => ⟨∅, ∅, ∅⟩

/-- Before transition `n` the run has taken `k` acts, and `j` guards of the next act have willed
its volition. -/
noncomputable def mach : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => match s (mach n).1 with
    | none => mach n
    | some _ => if (mach n).2 < (gList W s (mach n).1).length then ((mach n).1, (mach n).2 + 1)
        else ((mach n).1 + 1, 0)

/-- The wills of the first `j` guards of act `k`. -/
def willsAt (k j : ℕ) : Set (Ag × Volition TS Ag) :=
  {x | ∃ m, m < j ∧ (gList W s k)[m]? = some x.1 ∧ x.2 = gVol W S s k}

/-- The states of the run. -/
noncomputable def mState (n : ℕ) : State TS Ag :=
  ⟨confSeq W S s (mach W s n).1, willsAt W S s (mach W s n).1 (mach W s n).2⟩

/-- The transitions of the run. -/
noncomputable def mLabel (n : ℕ) : Option (Label TS Ag) :=
  match s (mach W s n).1 with
  | none => none
  | some a => match (gList W s (mach W s n).1)[(mach W s n).2]? with
    | some q => some (.will q (a.volition W S))
    | none => some (.act a)

variable {W S s}

theorem gList_none {k : ℕ} (h : s k = none) : gList W s k = [] := by simp [gList, h]

open Classical in
theorem mem_gList {k : ℕ} {a : Act TS Ag} (h : s k = some a) {q : Ag} :
    q ∈ gList W s k ↔ q ∈ a.guards W := by
  simp [gList, h, Act.guards]

open Classical in
theorem gList_nodup (k : ℕ) : (gList W s k).Nodup := by
  cases h : s k with
  | none => simp [gList, h]
  | some a => simp only [gList, h]; exact List.nodup_dedup _

theorem gVol_some {k : ℕ} {a : Act TS Ag} (h : s k = some a) : gVol W S s k = a.volition W S := by
  simp [gVol, h]

theorem willsAt_zero (k : ℕ) : willsAt W S s k 0 = ∅ := by
  ext x
  simp [willsAt]

theorem willsAt_succ {k j : ℕ} {a : Act TS Ag} {q : Ag} (hk : s k = some a)
    (hq : (gList W s k)[j]? = some q) :
    willsAt W S s k (j + 1) = insert (q, a.volition W S) (willsAt W S s k j) := by
  ext ⟨p, i⟩
  rw [Set.mem_insert_iff]
  constructor
  · rintro ⟨m, hm, hmq, hv⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact Or.inr ⟨m, h, hmq, hv⟩
    · left
      have h1 : q = p := Option.some.inj (hq.symm.trans hmq)
      have h2 : i = a.volition W S := hv.trans (gVol_some hk)
      rw [h1, h2]
  · rintro (h | ⟨m, hm, hmq, hv⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨j, Nat.lt_succ_self j, hq, (gVol_some hk).symm⟩
    · exact ⟨m, Nat.lt_succ_of_lt hm, hmq, hv⟩

theorem mach_none {n k j : ℕ} (hm : mach W s n = (k, j)) (hk : s k = none) :
    mach W s (n + 1) = (k, j) := by
  simp [mach, hm, hk]

theorem mach_will {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j)) (hk : s k = some a)
    (hj : j < (gList W s k).length) : mach W s (n + 1) = (k, j + 1) := by
  simp [mach, hm, hk, hj]

theorem mach_act {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j)) (hk : s k = some a)
    (hj : ¬ j < (gList W s k).length) : mach W s (n + 1) = (k + 1, 0) := by
  simp [mach, hm, hk, hj]

theorem mLabel_none {n k j : ℕ} (hm : mach W s n = (k, j)) (hk : s k = none) :
    mLabel W S s n = none := by
  simp [mLabel, hm, hk]

theorem mLabel_will {n k j : ℕ} {a : Act TS Ag} {q : Ag} (hm : mach W s n = (k, j))
    (hk : s k = some a) (hq : (gList W s k)[j]? = some q) :
    mLabel W S s n = some (.will q (a.volition W S)) := by
  simp [mLabel, hm, hk, hq]

theorem mLabel_act {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j))
    (hk : s k = some a) (hq : (gList W s k)[j]? = none) : mLabel W S s n = some (.act a) := by
  simp [mLabel, hm, hk, hq]

theorem mState_eq {n k j : ℕ} (hm : mach W s n = (k, j)) :
    mState W S s n = ⟨confSeq W S s k, willsAt W S s k j⟩ := by
  simp [mState, hm]

variable (W S s)

omit S in
theorem mach_le (n : ℕ) : (mach W s n).2 ≤ (gList W s (mach W s n).1).length := by
  induction n with
  | zero => simp [mach]
  | succ n ih =>
    rcases hm : mach W s n with ⟨k, j⟩
    rw [hm] at ih
    cases hk : s k with
    | none => rw [mach_none hm hk]; exact ih
    | some a =>
      by_cases hj : j < (gList W s k).length
      · rw [mach_will hm hk hj]; exact hj
      · rw [mach_act hm hk hj]; exact Nat.zero_le _

omit S in
theorem mach_fst_le_succ (n : ℕ) : (mach W s n).1 ≤ (mach W s (n + 1)).1 := by
  rcases hm : mach W s n with ⟨k, j⟩
  cases hk : s k with
  | none => rw [mach_none hm hk]
  | some a =>
    by_cases hj : j < (gList W s k).length
    · rw [mach_will hm hk hj]
    · rw [mach_act hm hk hj]; exact Nat.le_succ k

omit S in
theorem mach_fst_mono {n n' : ℕ} (h : n ≤ n') : (mach W s n).1 ≤ (mach W s n').1 := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (mach_fst_le_succ W s m)

variable {W S s}

theorem mach_add {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j)) (hk : s k = some a)
    (d : ℕ) (hd : j + d ≤ (gList W s k).length) : mach W s (n + d) = (k, j + d) := by
  induction d with
  | zero => exact hm
  | succ d ih =>
    have e := ih (by omega)
    rw [← Nat.add_assoc, mach_will e hk (by omega)]
    rfl

/-- The run takes each act of the sequence. -/
theorem exists_act (hcl : Closed s) {k : ℕ} {a : Act TS Ag} (hk : s k = some a) :
    ∃ n, mLabel W S s n = some (.act a) ∧ mach W s n = (k, (gList W s k).length) ∧
      mach W s (n + 1) = (k + 1, 0) := by
  have walk : ∀ k n a, mach W s n = (k, 0) → s k = some a →
      ∃ n', mLabel W S s n' = some (.act a) ∧ mach W s n' = (k, (gList W s k).length) ∧
        mach W s (n' + 1) = (k + 1, 0) := by
    intro k n a hm hk
    have e := mach_add hm hk (gList W s k).length (by omega)
    rw [Nat.zero_add] at e
    exact ⟨_, mLabel_act e hk (List.getElem?_eq_none (le_refl _)), e,
      mach_act e hk (lt_irrefl _)⟩
  have start : ∀ k, (∀ i, i < k → s i ≠ none) → ∃ n, mach W s n = (k, 0) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, by simp [mach]⟩
    | succ k ih =>
      intro h
      obtain ⟨n, hn⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (h k (Nat.lt_succ_self k))
      obtain ⟨n', -, -, h'⟩ := walk k n b hn hb
      exact ⟨n' + 1, h'⟩
  obtain ⟨n, hn⟩ := start k (fun i hi hnone => by
    rw [hcl.of_le hnone (Nat.le_of_lt hi)] at hk
    cases hk)
  exact walk k n a hn hk

variable (W S s)

/-- From each place on, the run has a state in which every `W_p` is empty. -/
theorem exists_zero (n0 : ℕ) : ∃ n, n0 ≤ n ∧ (mach W s n).2 = 0 := by
  rcases hm : mach W s n0 with ⟨k, j⟩
  have hle : j ≤ (gList W s k).length := by
    have := mach_le W s n0
    rw [hm] at this
    exact this
  cases hk : s k with
  | none =>
    rw [gList_none hk] at hle
    exact ⟨n0, le_rfl, by rw [hm]; exact Nat.le_zero.1 hle⟩
  | some a =>
    have e := mach_add hm hk ((gList W s k).length - j) (by omega)
    have h1 := mach_act e hk (by omega)
    exact ⟨n0 + ((gList W s k).length - j) + 1, by omega, by rw [h1]⟩

theorem cnt_mLabel (n : ℕ) : cnt Label.act? (mLabel W S s) n = (mach W s n).1 := by
  induction n with
  | zero => simp [cnt, mach]
  | succ n ih =>
    rcases hm : mach W s n with ⟨k, j⟩
    rw [hm] at ih
    cases hk : s k with
    | none =>
      have hnk : ¬ Kept Label.act? (mLabel W S s) n := by
        rintro ⟨b, hb, -⟩
        rw [mLabel_none hm hk] at hb
        cases hb
      rw [cnt_succ_of_not_kept hnk, mach_none hm hk, ih]
    | some a =>
      cases hq : (gList W s k)[j]? with
      | some q =>
        have hnk : ¬ Kept Label.act? (mLabel W S s) n := by
          rintro ⟨b, hb, hsel⟩
          rw [mLabel_will hm hk hq] at hb
          cases hb
          exact hsel rfl
        rw [cnt_succ_of_not_kept hnk, mach_will hm hk (List.getElem?_eq_some_iff.1 hq).1, ih]
      | none =>
        have hkept : Kept Label.act? (mLabel W S s) n :=
          ⟨_, mLabel_act hm hk hq, by simp [Label.act?]⟩
        rw [cnt_succ_of_kept hkept, mach_act hm hk (by
          have := List.getElem?_eq_none_iff.1 hq; omega), ih]

variable {W S s}

/-- "A run `r` of `𝒢` over `P` whose speech acts are `s`." -/
theorem subseq_mLabel (hcl : Closed s) : subseq Label.act? (mLabel W S s) = s := by
  funext k
  cases hk : s k with
  | some a =>
    obtain ⟨n, hl, hm, -⟩ := exists_act hcl hk
    have := subseq_cnt (sel := Label.act?) hl (x := a) rfl
    rw [cnt_mLabel, hm] at this
    exact this
  | none =>
    by_contra hne
    obtain ⟨m, ⟨b, hb, -⟩, hc⟩ := exists_kept_of_subseq_ne_none hne
    rw [cnt_mLabel] at hc
    rcases hm : mach W s m with ⟨k', j⟩
    rw [hm] at hc
    simp only at hc
    subst hc
    rw [mLabel_none hm hk] at hb
    cases hb

/-- A transition that takes an act takes the next act of the sequence. -/
theorem mLabel_eq_act {n k j : ℕ} {a : Act TS Ag} (hm : mach W s n = (k, j))
    (h : mLabel W S s n = some (.act a)) : s k = some a ∧ mach W s (n + 1) = (k + 1, 0) := by
  cases hk : s k with
  | none => rw [mLabel_none hm hk] at h; cases h
  | some b =>
    cases hq : (gList W s k)[j]? with
    | some q => rw [mLabel_will hm hk hq] at h; cases h
    | none =>
      rw [mLabel_act hm hk hq] at h
      cases h
      exact ⟨rfl, mach_act hm hk (by have := List.getElem?_eq_none_iff.1 hq; omega)⟩

variable (hW : ContractSet.WellFormed 𝒢)
  (hgood : ∀ k a, s k = some a → a.IsAct W 𝒢 ∧ a.participants W ⊆ P ∧
    Ready W 𝒢 (confSeq W (sig 𝒢) s k) a ∧ ∀ q ∈ a.guards W,
      (W.person q ∨ W.operated q ∧ confSeq W (sig 𝒢) s k q ≠ ∅) ∧ (a.volition W (sig 𝒢)).Over P)
include hW hgood

/-- "`x` may be taken by `Q` after a Will of its volition for each agent of `Q`.  Taking it empties every
`W_p`." -/
theorem mStep (n : ℕ) (l : Label TS Ag) (hl : mLabel W (sig 𝒢) s n = some l) :
    Step W 𝒢 P (mState W (sig 𝒢) s n) l (mState W (sig 𝒢) s (n + 1)) := by
  rcases hm : mach W s n with ⟨k, j⟩
  cases hk : s k with
  | none => rw [mLabel_none hm hk] at hl; cases hl
  | some a =>
    obtain ⟨hact, hparts, hready, hg⟩ := hgood k a hk
    cases hq : (gList W s k)[j]? with
    | some q =>
      rw [mLabel_will hm hk hq] at hl
      cases hl
      obtain ⟨hj, hjq⟩ := List.getElem?_eq_some_iff.1 hq
      have hqm : q ∈ a.guards W := (mem_gList hk).1 (List.mem_of_getElem? hq)
      rw [mState_eq hm, mState_eq (mach_will hm hk hj), willsAt_succ hk hq]
      refine Step.will ⟨a, hact, rfl, hqm⟩ (hg q hqm).2 (hg q hqm).1 ?_
      rintro ⟨m, hm', hmq, -⟩
      obtain ⟨hm1, hmq'⟩ := List.getElem?_eq_some_iff.1 hmq
      have := ((gList_nodup (W := W) (s := s) k).getElem_inj_iff (hi := hm1) (hj := hj)).1
        (hmq'.trans hjq.symm)
      omega
    | none =>
      have hj : ¬ j < (gList W s k).length := by
        have := List.getElem?_eq_none_iff.1 hq; omega
      rw [mLabel_act hm hk hq] at hl
      cases hl
      have hw : willsAt W (sig 𝒢) s (k + 1) 0 = {x ∈ willsAt W (sig 𝒢) s k j | x.2 ≠ a.volition W (sig 𝒢)} := by
        rw [willsAt_zero]
        ext x
        constructor
        · intro h; cases h
        · rintro ⟨⟨m, -, -, hv⟩, hne⟩
          exact hne (hv.trans (gVol_some hk))
      rw [mState_eq hm, mState_eq (mach_act hm hk hj), confSeq_some hk, hw]
      refine Step.act (s := ⟨confSeq W (sig 𝒢) s k, willsAt W (sig 𝒢) s k j⟩) ⟨hact, hparts, hready, ?_⟩
      intro q hq'
      obtain ⟨m, hm'⟩ := List.mem_iff_getElem?.1 ((mem_gList hk).2 hq')
      exact ⟨m, by have := (List.getElem?_eq_some_iff.1 hm').1; omega, hm', (gVol_some hk).symm⟩

/-- The run of the sequence. -/
noncomputable def mRun : Run W 𝒢 P where
  state := mState W (sig 𝒢) s
  label := mLabel W (sig 𝒢) s
  init := by
    rw [mState_eq (k := 0) (j := 0) (by simp [mach]), willsAt_zero]
    rfl
  step := mStep hW hgood
  stop := by
    intro n hl
    rcases hm : mach W s n with ⟨k, j⟩
    have hk : s k = none := by
      cases hk : s k with
      | none => rfl
      | some a =>
        cases hq : (gList W s k)[j]? with
        | some q => rw [mLabel_will hm hk hq] at hl; cases hl
        | none => rw [mLabel_act hm hk hq] at hl; cases hl
    have h1 := mach_none hm hk
    exact ⟨by rw [mState_eq hm, mState_eq h1], mLabel_none h1 hk⟩

end Machine

/-! ## The run is correct -/

section
variable (hS : Setting W 𝒢) {s : ℕ → Option (Act TS Ag)} (hcl : Closed s)
  (hacts : ∀ k a, s k = some a → a.IsAct W 𝒢)
  (hall : ∀ G ∈ 𝒢, IsActivity W 𝒢 G P (projection W 𝒢 G s))
include hS hcl hacts hall

/-- "We show that `r` is correct." -/
theorem correct_of_mState (r : Run W 𝒢 P) (hst : ∀ n, r.state n = mState W (sig 𝒢) s n)
    (hlab : r.label = mLabel W (sig 𝒢) s) : r.Correct := by
  intro g Q n0 hen
  by_contra hno
  push Not at hno
  have hen' : ∀ m, n0 ≤ m → ∃ b, Act.Alternative W 𝒢 g b ∧ MayBeTaken W 𝒢 P (r.state m) b ∧
      b.guards W = Q := fun m hm => by
    obtain ⟨b, h1, h2⟩ := hen m hm
    exact h1.instance_ h2
  obtain ⟨n1, hn1, hz1⟩ := exists_zero W s n0
  -- "In a state of the suffix in which every `W_p` is empty, an act that may be taken has no guard."
  have hQ : Q = ∅ := by
    obtain ⟨b, -, h2, rfl⟩ := hen' n1 hn1
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    have hw := h2.willed q hq
    rw [hst n1] at hw
    obtain ⟨m, hm, -⟩ := hw
    rw [hz1] at hm
    exact Nat.not_lt_zero m hm
  have hact : g.IsAct W 𝒢 := (hen' n1 hn1).choose_spec.1.1
  have hGm : g.contract ∈ 𝒢 := hact.mem
  -- "The part at `G` of each configuration of a suffix of `r_G` is the part at `G` of such a
  -- state of `r`."
  obtain ⟨rG, hcorr, hproj⟩ := hall _ hGm
  obtain ⟨nG, hnG, -⟩ := part_inv hS hacts rG hproj (mach W s n1).1
  obtain ⟨n, hn, b, htk, hsame⟩ := hcorr g ∅ nG (fun n hn => by
    have hmono := cnt_mono (sel := actSel W 𝒢 g.contract) (l := rG.label) hn
    obtain ⟨n', hn', hc'⟩ : ∃ n', n1 ≤ n' ∧
        cnt (projSel W 𝒢 g.contract) s (mach W s n').1 =
          cnt (actSel W 𝒢 g.contract) rG.label n := by
      rcases Nat.eq_or_lt_of_le hmono with he | hlt
      · exact ⟨n1, le_rfl, hnG.symm.trans he⟩
      · obtain ⟨n'', -, hk'', hc''⟩ := exists_kept_of_lt_cnt (sel := actSel W 𝒢 g.contract)
          (l := rG.label) (n := n) (k := cnt (actSel W 𝒢 g.contract) rG.label n - 1) (by omega)
        have h1 := hk''.subseq_ne_none
        rw [hc'', ← projection_speechActs, ← hproj] at h1
        obtain ⟨j, hkj, hcj⟩ := exists_kept_of_subseq_ne_none h1
        obtain ⟨x, hx, -⟩ := id hkj
        obtain ⟨n3, -, -, hn3⟩ := exists_act (W := W) (S := sig 𝒢) hcl hx
        refine ⟨n3 + 1, ?_, ?_⟩
        · by_contra hlt'
          have h2 := mach_fst_mono W s (show n3 + 1 ≤ n1 by omega)
          rw [hn3] at h2
          have h3 := cnt_mono (sel := projSel W 𝒢 g.contract) (l := s) h2
          rw [cnt_succ_of_kept hkj] at h3
          omega
        · rw [hn3]
          show cnt (projSel W 𝒢 g.contract) s (j + 1) = _
          rw [cnt_succ_of_kept hkj, hcj]
          omega
    obtain ⟨b, halt, hmt, hbQ⟩ := hen' n' (hn1.trans hn')
    rw [hQ] at hbQ
    have hr := hmt.ready
    rw [hst n'] at hr
    obtain ⟨n2, hn2, hpe2⟩ := part_inv hS hacts rG hproj (mach W s n').1
    refine ⟨b, halt, b, .refl b _, ⟨hmt.isAct, hmt.parts, ?_, ?_⟩, hbQ⟩
    · refine Ready.of_partEq hS hmt.isAct
        (halt.contract ▸ hpe2.trans (rG.partEq_of_cnt_eq' hS _ (hn2.trans hc')))
        (confSeq_noPerson hS hacts _) (rG.noPerson hS.wf n) hr ?_
      rintro p ⟨x, hc, -⟩
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hc.1
      have : W.agentOf (b.val y) ∈ b.guards W := ⟨y, hy, rfl⟩
      rw [hbQ] at this
      exact this.elim
    · intro q hq
      rw [hbQ] at hq
      exact hq.elim)
  -- "The act `g` is of `G`, so it is in the projection on `G`.  The run `r` does not take it in its
  -- suffix, so `r_G` does not take it in its suffix."
  have hin : InProjection W 𝒢 g.contract b := Or.inl (Or.inl hsame.contract.symm)
  have h1 : subseq (actSel W 𝒢 g.contract) rG.label
      (cnt (actSel W 𝒢 g.contract) rG.label n) = some b := subseq_cnt htk (actSel_act hin)
  rw [← projection_speechActs, ← hproj] at h1
  obtain ⟨j, b', hj, hsel, hcj⟩ := subseq_eq_some.1 h1
  have hba : b' = b := by
    unfold projSel at hsel
    split_ifs at hsel
    exact Option.some.inj hsel
  subst hba
  obtain ⟨n3, hl3, -, hm3⟩ := exists_act (W := W) (S := sig 𝒢) hcl hj
  have hge : n1 ≤ n3 := by
    by_contra hlt
    have h2 := mach_fst_mono W s (show n3 + 1 ≤ n1 by omega)
    rw [hm3] at h2
    have h3 := cnt_mono (sel := projSel W 𝒢 g.contract) (l := s) h2
    rw [cnt_succ_of_kept ⟨_, hj, by rw [hsel]; simp⟩, hcj] at h3
    have h4 := cnt_mono (sel := actSel W 𝒢 g.contract) (l := rG.label) hn
    omega
  exact hno n3 (hn1.trans hge) b' (by rw [Run.Takes, hlab]; exact hl3) hsame

end

/-! ## Proposition (Runs and activities) -/

/-- Proposition (Runs and activities).  "Let `s` be a sequence of acts of contracts of `𝒢` with
participants in `P`."  "The sequence `s` is the sequence of the speech acts of a correct run of `𝒢`
over `P` if and only if its projection on each contract of `𝒢` is an activity under that contract
over `P`."
Difference: widening, reading.  Decisions 15, 53.
Implies: By decision 53, `Closed s` is that `s` has no element after its end, and `hacts` that each
act of `s` is an act of a contract of `𝒢` with its participants in `P`.  `r.speechActs = s` is that
`s` is the sequence of the speech acts of the run `r`.  `IsActivity W 𝒢 G P (projection W 𝒢 G s)` is
that the projection of `s` on `G` is an activity under `G` over `P`.  The Lean statement assumes
`Setting W 𝒢`, which has what the paper says of the type contract and of computable predicates. -/
theorem runs_and_activities (hS : Setting W 𝒢) {s : ℕ → Option (Act TS Ag)} (hcl : Closed s)
    (hacts : ∀ k a, s k = some a → a.IsAct W 𝒢 ∧ a.participants W ⊆ P) :
    (∃ r : Run W 𝒢 P, r.Correct ∧ r.speechActs = s) ↔
      ∀ G ∈ 𝒢, IsActivity W 𝒢 G P (projection W 𝒢 G s) := by
  constructor
  · rintro ⟨r, hc, rfl⟩ G -
    exact ⟨r, hc, rfl⟩
  · intro hall
    have hacts' : ∀ k a, s k = some a → a.IsAct W 𝒢 := fun k a h => (hacts k a h).1
    have hgood : ∀ k a, s k = some a → a.IsAct W 𝒢 ∧ a.participants W ⊆ P ∧
        Ready W 𝒢 (confSeq W (sig 𝒢) s k) a ∧ ∀ q ∈ a.guards W,
          (W.person q ∨ W.operated q ∧ confSeq W (sig 𝒢) s k q ≠ ∅) ∧
            (a.volition W (sig 𝒢)).Over P := by
      intro k a hk
      obtain ⟨h1, h2⟩ := ready_confSeq hS hacts' hall hk (confSeq_undertakes hS hacts' hall k)
      exact ⟨(hacts k a hk).1, (hacts k a hk).2, h1, h2⟩
    exact ⟨mRun hS.wf hgood, correct_of_mState hS hcl hacts' hall _ (fun _ => rfl) rfl,
      subseq_mLabel hcl⟩

end Grassroots.Calculus
