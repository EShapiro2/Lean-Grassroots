/-
Volition-Guarded Multiagent Atomic Transactions, Section 3.3: Volitional Transactions-Based
Grassroots Protocols.
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/grassroots-protocols.tex and sections/appendix-proofs.tex.
-/
import Grassroots.VMAT.TransactionsBased
import Grassroots.VMAT.Volitional

namespace Grassroots.VMAT

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)

variable {Ag S : Type} [Inhabited S]

/-- `R(P)` of a set of volition-guarded transactions: "a volition-guarded transaction is taken by
its machine transaction and a volition-guarded if-then-else transaction `s → s' ; s''` guarded by
`p` by its two branches".
Difference: reading.  Decision 69. -/
def VSpec.restrictTo (R : VSpec Ag S) (SF : LocalStates Ag S) (P : Set Ag) : VSpec Ag S where
  vg := {g | g ∈ R.vg ∧ ∃ P', g.trans.parts ⊆ P' ∧ P' ⊆ P ∧ g.trans.Over (SF.S P')}
  ite := {i | i ∈ R.ite ∧ ∃ P', i.p ∈ P' ∧ P' ⊆ P ∧ i.s ∈ SF.S P' ∧ i.s' ∈ SF.S P' ∧
    i.s'' ∈ SF.S P'}

/-- Definition (Contained), of a set of volition-guarded transactions. -/
def VSpec.Contained (R : VSpec Ag S) (SF : LocalStates Ag S) : Prop :=
  (∀ P g, g ∈ R.vg → g.trans.parts ⊆ P → (∀ p, p ∈ g.trans.parts → g.trans.src p ∈ SF.S P) →
    g ∈ (R.restrictTo SF P).vg) ∧
  ∀ P i, i ∈ R.ite → i.p ∈ P → i.s ∈ SF.S P → i ∈ (R.restrictTo SF P).ite

section Restrict
variable {R : VSpec Ag S} {SF : LocalStates Ag S} {P Q : Set Ag}

theorem VSpec.restrictTo_vg_mono (h : P ⊆ Q) :
    (R.restrictTo SF P).vg ⊆ (R.restrictTo SF Q).vg := by
  rintro g ⟨hg, P', h1, h2, h3⟩
  exact ⟨hg, P', h1, h2.trans h, h3⟩

theorem VSpec.restrictTo_ite_mono (h : P ⊆ Q) :
    (R.restrictTo SF P).ite ⊆ (R.restrictTo SF Q).ite := by
  rintro i ⟨hi, P', h1, h2, h3⟩
  exact ⟨hi, P', h1, h2.trans h, h3⟩

theorem VSpec.restrictTo_TR_mono (h : P ⊆ Q) :
    (R.restrictTo SF P).TR ⊆ (R.restrictTo SF Q).TR := by
  rintro t ⟨g, hg, rfl⟩
  exact ⟨g, VSpec.restrictTo_vg_mono h hg, rfl⟩

theorem VSpec.restrictTo_TR_sub : (R.restrictTo SF P).TR ⊆ R.TR := by
  rintro t ⟨g, hg, rfl⟩
  exact ⟨g, hg.1, rfl⟩

theorem VSpec.parts_of_mem_TR {t : MTrans Ag S} (ht : t ∈ (R.restrictTo SF P).TR) :
    t.parts ⊆ P := by
  obtain ⟨g, ⟨-, P', h1, h2, -⟩, rfl⟩ := ht
  exact h1.trans h2

end Restrict

theorem classes_mono (r : MTrans Ag S → MTrans Ag S → Prop) {M N : Set (MTrans Ag S)}
    (h : M ⊆ N) : classes r M ⊆ classes r N := by
  rintro K ⟨t, ht, rfl⟩
  exact ⟨t, h ht, rfl⟩

theorem classesOf_mono (r : MTrans Ag S → MTrans Ag S → Prop) {M N : Set (MTrans Ag S)}
    (h : M ⊆ N) (p : Ag) : classesOf r M p ⊆ classesOf r N p := by
  rintro K ⟨t, ht, hp, rfl⟩
  exact ⟨t, h ht, hp, rfl⟩

/-- What Definition (Volitional Transactions-Based Protocol) assumes: for each `P`, `R(P)`, `S(P)`
and `∼` are as Definition (Volitional Multiagent Transition System) assumes; "`∼` is an
equivalence on `T_R`, the machine transactions underlying the whole set `R`".
"Let `S` be a local-states function and `R` a set of volition-guarded transactions over `S` with
equivalence `∼`."
Difference: reading.  Decision 69. -/
structure VPSpec (SF : LocalStates Ag S) (R : VSpec Ag S)
    (r : MTrans Ag S → MTrans Ag S → Prop) : Prop where
  valid : ∀ P, (R.restrictTo SF P).Valid (SF.S P) R.TR r P

/-- Definition (Volitional Transactions-Based Protocol): "assigns to each set of agents `P ⊂ Π`
the volitional multiagent transition system `𝓕(P)` induced by `(S(P), R(P), ∼)` over `P` … In
particular, `C(P) = 𝒜(P)^P` with agent state space `𝒜(P) := 2^{T_{R(P)}/∼} × S(P)`."
Difference: none.  Decision 69. -/
def vProtocol (SF : LocalStates Ag S) (R : VSpec Ag S) (r : MTrans Ag S → MTrans Ag S → Prop)
    (h : VPSpec SF R r) : Protocol Ag (AState Ag S) where
  sys := fun P => vmSys (R.restrictTo SF P) (SF.S P) R.TR r P (h.valid P)
  agentStates := fun P => (R.restrictTo SF P).agentStates (SF.S P) r
  multi := fun _ => vmSys_isMultiagent _ _ _ _ _ _
  mono := fun _ _ hPP' _ ha =>
    ⟨ha.1.trans (classes_mono r (VSpec.restrictTo_TR_mono hPP')), SF.mono _ _ hPP' ha.2⟩

/-- Each configuration of a safe run of a volitional multiagent transition system is an agent
configuration: "Every configuration reachable from `c₀` is an agent configuration." -/
theorem vmSys_agentConfig {R : VSpec Ag S} {St : Set S} {M : Set (MTrans Ag S)}
    {r : MTrans Ag S → MTrans Ag S → Prop} {P : Set Ag} (hv : R.Valid St M r P)
    {u : ℕ → Option (AConfig Ag S)} (hrun : (vmSys R St M r P hv).IsRun u)
    (hs : (vmSys R St M r P hv).Safe u) :
    ∀ k c, u k = some c → IsAgentConfig P St R.TR r c := by
  intro k
  induction k with
  | zero =>
    intro c hc
    rw [hrun.2] at hc
    rw [← Option.some.inj hc]
    exact ⟨fun _ _ => rfl, fun _ _ => by
      show (default : AState Ag S).1 ⊆ _
      rw [default_astate]; exact Set.empty_subset _, fun _ _ => hv.init⟩
  | succ k _ =>
    intro c hc
    rcases Option.eq_none_or_eq_some (u k) with hn | ⟨c0, hc0⟩
    · rw [hrun.1.closed k hn] at hc
      exact absurd hc (by simp)
    · rcases hs k c0 c hc0 hc with ⟨p, hvc⟩ | ⟨t, ⟨g, -, -, hm⟩ | ⟨i, -, -, hm⟩⟩
      · exact hvc.tgt
      · exact hm.tgt
      · exact hm.tgt

section Protocol
variable {SF : LocalStates Ag S} {R : VSpec Ag S} {r : MTrans Ag S → MTrans Ag S → Prop}

/-- Lemma (Volitional Containment): "For every `P ⊂ Π`, every configuration `c` of `𝓕(P)`, and
every `p ∈ P`: `c^v_p ⊆ T_{R(P)}/∼`."
"Let `𝓕` be a volitional transactions-based protocol over a set of volition-guarded transactions
`R` with equivalence `∼`."
Difference: none.
Implies: `h` is what Definition (Volitional Transactions-Based Protocol) assumes, and `vProtocol
SF R r h` is the protocol `𝓕`.  `c ∈ (𝓕.sys P).states` is that `c` is a configuration of `𝓕(P)`. 
`(c p).1` is `c^v_p`, and `classes r (R.restrictTo SF P).TR` is `T_{R(P)}/∼`. -/
theorem volitional_containment (h : VPSpec SF R r) {P : Set Ag} {c : AConfig Ag S}
    (hc : c ∈ ((vProtocol SF R r h).sys P).states) {p : Ag} (hp : p ∈ P) :
    (c p).1 ⊆ classes r (R.restrictTo SF P).TR :=
  (hc.1 p hp).1

variable {P P' : Set Ag}

theorem glue_comm {A : Type} [Inhabited A] (hd : Disjoint P P') {c d : Ag → A}
    (hc : ∀ p, p ∉ P → c p = default) (hd' : ∀ p, p ∉ P' → d p = default) :
    glue P c d = glue P' d c := by
  funext p
  by_cases hp : p ∈ P
  · have hp' : p ∉ P' := fun h => Set.disjoint_left.1 hd hp h
    rw [glue_mem hp, glue_not_mem hp']
  · rw [glue_not_mem hp]
    by_cases hp' : p ∈ P'
    · rw [glue_mem hp']
    · rw [glue_not_mem hp', hc p hp, hd' p hp']

theorem agentConfig_glue {c d : AConfig Ag S}
    (hc : IsAgentConfig P (SF.S P) (R.restrictTo SF P).TR r c)
    (hd : IsAgentConfig P' (SF.S P') (R.restrictTo SF P').TR r d) :
    IsAgentConfig (P ∪ P') (SF.S (P ∪ P')) (R.restrictTo SF (P ∪ P')).TR r (glue P c d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [glue_not_mem (fun h => hp (Or.inl h))]
    exact hd.outside p (fun h => hp (Or.inr h))
  · intro p hp
    by_cases hpP : p ∈ P
    · rw [glue_mem hpP]
      exact (hc.vol p hpP).trans
        (classesOf_mono r (VSpec.restrictTo_TR_mono Set.subset_union_left) p)
    · rw [glue_not_mem hpP]
      exact (hd.vol p (hp.resolve_left hpP)).trans
        (classesOf_mono r (VSpec.restrictTo_TR_mono Set.subset_union_right) p)
  · intro p hp
    by_cases hpP : p ∈ P
    · rw [glue_mem hpP]
      exact SF.mono _ _ Set.subset_union_left (hc.mach p hpP)
    · rw [glue_not_mem hpP]
      exact SF.mono _ _ Set.subset_union_right (hd.mach p (hp.resolve_left hpP))

theorem VolitionChange.glue_left {p : Ag} {c c' d : AConfig Ag S}
    (h : VolitionChange P (SF.S P) (R.restrictTo SF P).TR r p c c')
    (hd : IsAgentConfig P' (SF.S P') (R.restrictTo SF P').TR r d) :
    VolitionChange (P ∪ P') (SF.S (P ∪ P')) (R.restrictTo SF (P ∪ P')).TR r p
      (glue P c d) (glue P c' d) := by
  refine ⟨agentConfig_glue h.src hd, agentConfig_glue h.tgt hd, Or.inl h.mem, ?_, ?_, ?_⟩
  · rw [glue_mem h.mem, glue_mem h.mem]; exact h.vol
  · rw [glue_mem h.mem, glue_mem h.mem]; exact h.mach
  · intro q hq
    by_cases hqP : q ∈ P
    · rw [glue_mem hqP, glue_mem hqP]; exact h.others q hq
    · rw [glue_not_mem hqP, glue_not_mem hqP]

/-- "On each `p' ∈ P'` … `[t] ∉ e_k^v_{p'}` and the postcondition holds vacuously." -/
theorem VolMachTrans.glue_left (he : TransEquiv R.TR r) {g : VGTrans Ag S}
    {c c' d : AConfig Ag S} (h : VolMachTrans P (SF.S P) (R.restrictTo SF P).TR r g c c')
    (hd : IsAgentConfig P' (SF.S P') (R.restrictTo SF P').TR r d) :
    VolMachTrans (P ∪ P') (SF.S (P ∪ P')) (R.restrictTo SF (P ∪ P')).TR r g
      (glue P c d) (glue P c' d) := by
  refine ⟨agentConfig_glue h.src hd, agentConfig_glue h.tgt hd,
    VSpec.restrictTo_TR_mono Set.subset_union_left h.mem, h.parts.trans Set.subset_union_left,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [glue_mem (h.parts (g.guard_sub hq))]; exact h.willed q hq
  · intro p hp
    rw [glue_mem (h.parts hp)]; exact h.pre p hp
  · intro p hp
    rw [glue_mem (h.parts hp)]; exact h.post p hp
  · intro p _ hq
    by_cases hpP : p ∈ P
    · rw [glue_mem hpP, glue_mem hpP]; exact h.others p hpP hq
    · rw [glue_not_mem hpP, glue_not_mem hpP]
  · intro p hp
    by_cases hpP : p ∈ P
    · rw [glue_mem hpP, glue_mem hpP]; exact h.vol p hpP
    · rw [glue_not_mem hpP, glue_not_mem hpP]
      have hpP' : p ∈ P' := hp.resolve_left hpP
      symm
      apply Set.sdiff_singleton_eq_self
      intro hin
      obtain ⟨t', ht', hpt', heq⟩ := hd.vol p hpP' hin
      have hrel : r g.trans t' := he.rel_of_cls_eq (VSpec.restrictTo_TR_sub ht') heq
      have : p ∈ g.trans.parts := by rw [he.parts _ _ hrel]; exact hpt'
      exact hpP (h.parts this)

theorem ElseTrans.glue_left {i : ITE Ag S} {c c' d : AConfig Ag S}
    (h : ElseTrans P (SF.S P) (R.restrictTo SF P).TR r i c c')
    (hd : IsAgentConfig P' (SF.S P') (R.restrictTo SF P').TR r d) :
    ElseTrans (P ∪ P') (SF.S (P ∪ P')) (R.restrictTo SF (P ∪ P')).TR r i
      (glue P c d) (glue P c' d) := by
  refine ⟨agentConfig_glue h.src hd, agentConfig_glue h.tgt hd, Or.inl h.mem,
    VSpec.restrictTo_TR_mono Set.subset_union_left h.thenMem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [glue_mem h.mem]; exact h.notWilled
  · rw [glue_mem h.mem]; exact h.pre
  · rw [glue_mem h.mem]; exact h.post
  · intro q _ hne
    by_cases hqP : q ∈ P
    · rw [glue_mem hqP, glue_mem hqP]; exact h.others q hqP hne
    · rw [glue_not_mem hqP, glue_not_mem hqP]
  · intro q _
    by_cases hqP : q ∈ P
    · rw [glue_mem hqP, glue_mem hqP]; exact h.vol q hqP
    · rw [glue_not_mem hqP, glue_not_mem hqP]

theorem VSpec.Induces.src_config {R : VSpec Ag S} {St : Set S} {Q : Set Ag} {t : MTrans Ag S}
    {x : AConfig Ag S × AConfig Ag S} (h : R.Induces Q St r t x) :
    IsAgentConfig Q St R.TR r x.1 ∧ IsAgentConfig Q St R.TR r x.2 := by
  rcases h with ⟨g, -, -, hm⟩ | ⟨i, -, -, hm⟩
  · exact ⟨hm.src, hm.tgt⟩
  · exact ⟨hm.src, hm.tgt⟩

/-- A volitional machine transaction or an else transaction of `𝓕(P)`, with the agents of `P'`
unchanged, is one of `𝓕(P ∪ P')`, with the same inducing machine transaction. -/
theorem Induces.glue_left (he : TransEquiv R.TR r) {t : MTrans Ag S} {c c' d : AConfig Ag S}
    (h : (R.restrictTo SF P).Induces P (SF.S P) r t (c, c'))
    (hd : IsAgentConfig P' (SF.S P') (R.restrictTo SF P').TR r d) :
    (R.restrictTo SF (P ∪ P')).Induces (P ∪ P') (SF.S (P ∪ P')) r t
      (glue P c d, glue P c' d) := by
  rcases h with ⟨g, hg, rfl, hm⟩ | ⟨i, hi, rfl, hm⟩
  · exact Or.inl ⟨g, VSpec.restrictTo_vg_mono Set.subset_union_left hg, rfl,
      hm.glue_left he hd⟩
  · exact Or.inr ⟨i, VSpec.restrictTo_ite_mono Set.subset_union_left hi, rfl, hm.glue_left hd⟩

theorem Induces.glue_right (hdisj : Disjoint P P') (he : TransEquiv R.TR r) {t : MTrans Ag S}
    {c d d' : AConfig Ag S} (h : (R.restrictTo SF P').Induces P' (SF.S P') r t (d, d'))
    (hc : IsAgentConfig P (SF.S P) (R.restrictTo SF P).TR r c) :
    (R.restrictTo SF (P ∪ P')).Induces (P ∪ P') (SF.S (P ∪ P')) r t
      (glue P c d, glue P c d') := by
  have := Induces.glue_left he h hc
  rw [Set.union_comm P' P] at this
  rw [glue_comm hdisj hc.outside h.src_config.1.outside,
    glue_comm hdisj hc.outside h.src_config.2.outside]
  exact this

theorem VolitionChange.glue_right (hdisj : Disjoint P P') {p : Ag} {c d d' : AConfig Ag S}
    (h : VolitionChange P' (SF.S P') (R.restrictTo SF P').TR r p d d')
    (hc : IsAgentConfig P (SF.S P) (R.restrictTo SF P).TR r c) :
    VolitionChange (P ∪ P') (SF.S (P ∪ P')) (R.restrictTo SF (P ∪ P')).TR r p
      (glue P c d) (glue P c d') := by
  have := VolitionChange.glue_left h hc
  rw [Set.union_comm P' P] at this
  rw [glue_comm hdisj hc.outside h.src.outside, glue_comm hdisj hc.outside h.tgt.outside]
  exact this

/-- The class of a transition of `𝓕(P ∪ P')` whose inducing machine transaction has its
participants in `P` is of the side of `P`. -/
theorem side_left (h : VPSpec SF R r) (hcont : R.Contained SF) {t : MTrans Ag S}
    {x : AConfig Ag S × AConfig Ag S}
    (hx : (R.restrictTo SF (P ∪ P')).Induces (P ∪ P') (SF.S (P ∪ P')) r t x)
    (htP : t.parts ⊆ P) :
    SideP ((vProtocol SF R r h).sys P) ((vProtocol SF R r h).sys (P ∪ P'))
      (IsAgentConfig P (SF.S P) (R.restrictTo SF P).TR r)
      (IsAgentConfig P' (SF.S P') (R.restrictTo SF P').TR r) P x := by
  have he : TransEquiv R.TR r := (h.valid P).equiv
  refine ⟨fun y => ∃ u, r t u ∧ (R.restrictTo SF P).Induces P (SF.S P) r u y, ?_, ?_, ?_⟩
  · rintro y y' ⟨u, htu, hy⟩ ⟨u', htu', hy'⟩
    exact ⟨u, u', hy, hy', he.trans _ _ _ (he.symm _ _ htu) htu'⟩
  · rintro c d hc hd ⟨s', t1, t2, h1, h2, h12⟩
    have htt2 : r t t2 := he.trans _ _ _ (hx.unique (h.valid (P ∪ P')) h1) h12
    have hparts : t2.parts ⊆ P := by rw [← he.parts _ _ htt2]; exact htP
    rcases h2 with ⟨g, hg, rfl, hm⟩ | ⟨i, hi, rfl, hm⟩
    · have hpre : ∀ p, p ∈ g.trans.parts → (c p).2 = g.trans.src p := by
        intro p hp
        have := hm.pre p hp
        dsimp only at this
        rwa [show glue P c d p = c p from glue_mem (hparts hp)] at this
      have hgP : g ∈ (R.restrictTo SF P).vg := hcont.1 P g hg.1 hparts (by
        intro p hp
        rw [← hpre p hp]
        exact hc.mach p (hparts hp))
      have hen : g.Enabled r c := ⟨hpre, by
        intro q hq
        have := hm.willed q hq
        dsimp only at this
        rwa [show glue P c d q = c q from glue_mem (hparts (g.guard_sub hq))] at this⟩
      obtain ⟨c₁, hc₁⟩ := hen.exists_target (h.valid P) hc hgP
      have hind : (R.restrictTo SF P).Induces P (SF.S P) r g.trans (c, c₁) :=
        Or.inl ⟨g, hgP, rfl, hc₁⟩
      exact ⟨(c, c₁), ⟨g.trans, htt2, hind⟩, c₁, g.trans, g.trans, hind, hind,
        he.refl _ ⟨g, hg.1, rfl⟩⟩
    · have hpP : i.p ∈ P := hparts (by simp [ITE.thenB])
      have hpre : (c i.p).2 = i.s := by
        have := hm.pre
        dsimp only at this
        rwa [show glue P c d i.p = c i.p from glue_mem hpP] at this
      have hiP : i ∈ (R.restrictTo SF P).ite := hcont.2 P i hi.1 hpP (by
        rw [← hpre]; exact hc.mach _ hpP)
      have hen : i.ElseEnabled r c := ⟨hpre, by
        have := hm.notWilled
        dsimp only at this
        rwa [show glue P c d i.p = c i.p from glue_mem hpP] at this⟩
      obtain ⟨c₁, hc₁⟩ := hen.exists_target (h.valid P) hc hiP
      have hind : (R.restrictTo SF P).Induces P (SF.S P) r i.thenB (c, c₁) :=
        Or.inr ⟨i, hiP, rfl, hc₁⟩
      exact ⟨(c, c₁), ⟨i.thenB, htt2, hind⟩, c₁, i.thenB, i.thenB, hind, hind,
        he.refl _ (VSpec.restrictTo_TR_sub hm.thenMem)⟩
  · rintro y c c' d ⟨u, htu, hy⟩ ⟨v, v', hyv, hcv', hvv'⟩ hd
    exact ⟨t, v', hx, Induces.glue_left he hcv' hd,
      he.trans _ _ _ htu (he.trans _ _ _ (hy.unique (h.valid P) hyv) hvv')⟩

/-- The class of a transition of `𝓕(P ∪ P')` whose inducing machine transaction has its
participants in `P'` is of the side of `P'`. -/
theorem side_right (h : VPSpec SF R r) (hcont : R.Contained SF) (hdisj : Disjoint P P')
    {t : MTrans Ag S} {x : AConfig Ag S × AConfig Ag S}
    (hx : (R.restrictTo SF (P ∪ P')).Induces (P ∪ P') (SF.S (P ∪ P')) r t x)
    (htP : t.parts ⊆ P') :
    SideP' ((vProtocol SF R r h).sys P') ((vProtocol SF R r h).sys (P ∪ P'))
      (IsAgentConfig P (SF.S P) (R.restrictTo SF P).TR r)
      (IsAgentConfig P' (SF.S P') (R.restrictTo SF P').TR r) P x := by
  have hx' := hx
  rw [Set.union_comm P P'] at hx'
  obtain ⟨K, h1, h2, h3⟩ := side_left (P := P') (P' := P) h hcont hx' htP
  rw [Set.union_comm P' P] at h2 h3
  refine ⟨K, h1, ?_, ?_⟩
  · intro c d hc hd hen
    rw [glue_comm hdisj hc.outside hd.outside] at hen
    exact h2 d c hd hc hen
  · intro y c d d' hK hrel hc
    have hT := (((vProtocol SF R r h).sys P').rel_T _ _ hrel).2
    have hst := ((vProtocol SF R r h).sys P').T_states _ hT
    rw [glue_comm hdisj hc.outside hst.1.2, glue_comm hdisj hc.outside hst.2.2]
    exact h3 y d d' c hK hrel hc

/-- An interleaving of safe runs of `𝓕(P)` and `𝓕(P')` is a safe run of `𝓕(P ∪ P')`. -/
theorem interleaving_safe_v (h : VPSpec SF R r) (hdisj : Disjoint P P')
    {r₁ r₂ e : ℕ → Option (AConfig Ag S)} (hr₁ : ((vProtocol SF R r h).sys P).IsRun r₁)
    (hs₁ : ((vProtocol SF R r h).sys P).Safe r₁) (hr₂ : ((vProtocol SF R r h).sys P').IsRun r₂)
    (hs₂ : ((vProtocol SF R r h).sys P').Safe r₂) (hint : IsInterleaving P P' r₁ r₂ e) :
    ((vProtocol SF R r h).sys (P ∪ P')).IsRun e ∧ ((vProtocol SF R r h).sys (P ∪ P')).Safe e := by
  obtain ⟨i, j, hby⟩ := hint
  have he : TransEquiv R.TR r := (h.valid P).equiv
  refine interleaving_safe hr₁ hs₁ hr₂ hs₂ hby
    (vmSys_agentConfig (h.valid P) hr₁ hs₁) (vmSys_agentConfig (h.valid P') hr₂ hs₂)
    (fun d hd => hd.outside) (by funext p; simp [glue, vProtocol, vmSys]) ?_ ?_
  · rintro c c' d (⟨p, hvc⟩ | ⟨t, hind⟩) hd
    · exact Or.inl ⟨p, hvc.glue_left hd⟩
    · exact Or.inr ⟨t, Induces.glue_left he hind hd⟩
  · rintro c d d' hc (⟨p, hvc⟩ | ⟨t, hind⟩)
    · exact Or.inl ⟨p, hvc.glue_right hdisj hc⟩
    · exact Or.inr ⟨t, Induces.glue_right hdisj he hind hc⟩

/-- Lemma (Interleaving Safety): "Every finite prefix of an interleaving of a correct run of
`𝓕(P)` and a correct run of `𝓕(P')` is a finite safe run of `𝓕(P ∪ P')`."
"Let `𝓕` be a volitional transactions-based protocol and `P, P' ⊂ Π` disjoint and nonempty."
Difference: widening, reading.  Decision 66.
Implies: `r₁` and `r₂` are correct runs of `𝓕(P)` and `𝓕(P')`, and `e` is an interleaving of them.
`u` is a finite prefix of `e`, by decision 66, with a first configuration (`hu0`).  `u` is a run
of `𝓕(P ∪ P')`, safe and finite.  `hdisj` is that `P` and `P'` are disjoint; the Lean statement
does not assume that they are nonempty. -/
theorem interleaving_safety (h : VPSpec SF R r) (hdisj : Disjoint P P')
    {r₁ r₂ e : ℕ → Option (AConfig Ag S)} (hr₁ : ((vProtocol SF R r h).sys P).IsRun r₁)
    (hc₁ : ((vProtocol SF R r h).sys P).Correct r₁) (hr₂ : ((vProtocol SF R r h).sys P').IsRun r₂)
    (hc₂ : ((vProtocol SF R r h).sys P').Correct r₂) (hint : IsInterleaving P P' r₁ r₂ e)
    {u : ℕ → Option (AConfig Ag S)} (hu : SeqPrefix u e) (hu0 : u 0 ≠ none) :
    ((vProtocol SF R r h).sys (P ∪ P')).IsRun u ∧ ((vProtocol SF R r h).sys (P ∪ P')).Safe u ∧
      SeqFinite u := by
  obtain ⟨hrun, hsafe⟩ := interleaving_safe_v h hdisj hr₁ hc₁.1 hr₂ hc₂.1 hint
  obtain ⟨n, hnone, heq⟩ := hu
  have hn : 0 < n := by
    by_contra hn0
    exact hu0 (hnone 0 (by omega))
  refine ⟨⟨⟨?_, hu0, ?_⟩, ?_⟩, ?_, ⟨n, hnone⟩⟩
  · intro m hm
    rcases Nat.lt_or_ge (m + 1) n with hlt | hge
    · rw [heq m (by omega)] at hm
      rw [heq (m + 1) hlt]
      exact hrun.1.closed m hm
    · exact hnone _ hge
  · intro m s hs
    rcases Nat.lt_or_ge m n with hlt | hge
    · rw [heq m hlt] at hs
      exact hrun.1.mem m s hs
    · rw [hnone m hge] at hs
      exact absurd hs (by simp)
  · rw [heq 0 hn]; exact hrun.2
  · intro m s s' hs hs'
    rcases Nat.lt_or_ge (m + 1) n with hlt | hge
    · rw [heq m (by omega)] at hs
      rw [heq (m + 1) hlt] at hs'
      exact hsafe m s s' hs hs'
    · rw [hnone _ hge] at hs'
      exact absurd hs' (by simp)

/-- The Proposition on oblivious volitional protocols: "A volitional transactions-based protocol
over a contained set of transactions is oblivious provided that for every disjoint nonempty
`P, P' ⊂ Π`, no equivalence class whose transactions have participants spanning both `P` and `P'`
is ever enabled in any interleaving of correct runs of `𝓕(P)` and `𝓕(P')`."
Difference: reading.  Decision 70.
Implies: `h` is what Definition (Volitional Transactions-Based Protocol) assumes, and `hcont` that
`R` is contained.  `hspan` is the condition, by decision 70: for a transaction `t` of `T_{R(P ∪
P')}` with a participant in `P` and a participant in `P'`, the class `[t]` is enabled, by
Definition (Enabled), in no configuration of an interleaving of a correct run of `𝓕(P)` and a
correct run of `𝓕(P')`. -/
theorem v_oblivious (h : VPSpec SF R r) (hcont : R.Contained SF)
    (hspan : ∀ P P' : Set Ag, P.Finite → P'.Finite → P.Nonempty → P'.Nonempty → Disjoint P P' →
      ∀ r₁ r₂ e, ((vProtocol SF R r h).sys P).IsRun r₁ → ((vProtocol SF R r h).sys P).Correct r₁ →
        ((vProtocol SF R r h).sys P').IsRun r₂ → ((vProtocol SF R r h).sys P').Correct r₂ →
        IsInterleaving P P' r₁ r₂ e →
        ∀ t, t ∈ (R.restrictTo SF (P ∪ P')).TR → (t.parts ∩ P).Nonempty →
          (t.parts ∩ P').Nonempty → ∀ k ek, e k = some ek →
            ¬ (R.restrictTo SF (P ∪ P')).ClassEnabledIn r t ek) :
    (vProtocol SF R r h).Oblivious := by
  intro P P' hPf hP'f hPn hP'n hd r₁ r₂ e hr₁ hc₁ hr₂ hc₂ hint
  have hspan' := hspan P P' hPf hP'f hPn hP'n hd r₁ r₂ e hr₁ hc₁ hr₂ hc₂ hint
  have hsafe := interleaving_safe_v h hd hr₁ hc₁.1 hr₂ hc₂.1 hint
  obtain ⟨i, j, hby⟩ := hint
  refine ⟨hsafe.1, hsafe.2, ?_⟩
  refine interleaving_live hc₁.2 hc₂.2 hby
    (vmSys_agentConfig (h.valid P) hr₁ hc₁.1) (vmSys_agentConfig (h.valid P') hr₂ hc₂.1)
    (fun d hd' => hd'.outside) ?_
  rintro x ⟨t, t', hxt, -, -⟩
  by_cases hsP : t.parts ⊆ P
  · exact Or.inl (side_left h hcont hxt hsP)
  · by_cases hsP' : t.parts ⊆ P'
    · exact Or.inr (Or.inl (side_right h hcont hd hxt hsP'))
    · refine Or.inr (Or.inr ?_)
      intro k ek hk hen
      have hek := vmSys_agentConfig (h.valid (P ∪ P')) hsafe.1 hsafe.2 k ek hk
      have hU := VSpec.parts_of_mem_TR hxt.mem_TR
      obtain ⟨q, hq, hqP⟩ := Set.not_subset.1 hsP
      obtain ⟨q', hq', hqP'⟩ := Set.not_subset.1 hsP'
      exact hspan' t hxt.mem_TR ⟨q', hq', (hU hq').resolve_right hqP'⟩
        ⟨q, hq, (hU hq).resolve_left hqP⟩ k ek hk
        ((enabled_classes_sys (h.valid (P ∪ P')) hek hxt).2 hen)

/-- Corollary (Guarded Obliviousness): "A volitional transactions-based protocol over a contained
set of volition-guarded transactions `R` is oblivious if every volition-guarded transaction
`(t, Q') ∈ R` whose machine transaction `t` has two or more participants has a nonempty guard,
`Q' ≠ ∅`."
Difference: reading.  Decision 71.
Implies: `h` is what Definition (Volitional Transactions-Based Protocol) assumes, and `hcont` that
`R` is contained.  `hguard` is that each volition-guarded transaction of `R` whose machine
transaction has two participants that differ has a nonempty guard, by decision 71. -/
theorem guarded_oblivious (h : VPSpec SF R r) (hcont : R.Contained SF)
    (hguard : ∀ g, g ∈ R.vg → (∃ p q, p ∈ g.trans.parts ∧ q ∈ g.trans.parts ∧ p ≠ q) →
      g.guard.Nonempty) :
    (vProtocol SF R r h).Oblivious := by
  refine v_oblivious h hcont ?_
  intro P P' _ _ _ _ hd r₁ r₂ e hr₁ _ hr₂ _ hint t _ ⟨a, ha, haP⟩ ⟨b, hb, hbP'⟩ k ek hk hen
  obtain ⟨i, j, hby⟩ := hint
  have he : TransEquiv R.TR r := (h.valid P).equiv
  have hab : a ≠ b := fun hab => Set.disjoint_left.1 hd haP (hab ▸ hbP')
  obtain ⟨c, d, hc, hd', rfl⟩ := hby.eq_glue (fun d k hdk => (hr₂.1.mem k d hdk).2) hk
  rcases hen with ⟨g, hg, htg, hen⟩ | ⟨i', hi, hti, -⟩
  · have hparts : t.parts = g.trans.parts := he.parts _ _ htg
    obtain ⟨q, hq⟩ := hguard g hg.1 ⟨a, b, hparts ▸ ha, hparts ▸ hb, hab⟩
    have hw := hen.2 q hq
    by_cases hqP : q ∈ P
    · rw [show glue P c d q = c q from glue_mem hqP] at hw
      obtain ⟨t', ht', heq⟩ := volitional_containment h (hr₁.1.mem _ c hc) hqP hw
      have hrel : r g.trans t' := he.rel_of_cls_eq (VSpec.restrictTo_TR_sub ht') heq
      have hbt' : b ∈ t'.parts := by rw [← he.parts _ _ hrel, ← hparts]; exact hb
      exact Set.disjoint_left.1 hd (VSpec.parts_of_mem_TR ht' hbt') hbP'
    · rw [show glue P c d q = d q from glue_not_mem hqP] at hw
      have hqU : q ∈ P ∪ P' := by
        obtain ⟨-, P'', h1, h2, -⟩ := hg
        exact h2 (h1 (g.guard_sub hq))
      have hqP' : q ∈ P' := hqU.resolve_left hqP
      obtain ⟨t', ht', heq⟩ := volitional_containment h (hr₂.1.mem _ d hd') hqP' hw
      have hrel : r g.trans t' := he.rel_of_cls_eq (VSpec.restrictTo_TR_sub ht') heq
      have hat' : a ∈ t'.parts := by rw [← he.parts _ _ hrel, ← hparts]; exact ha
      exact Set.disjoint_left.1 hd haP (VSpec.parts_of_mem_TR ht' hat')
  · have hparts : t.parts = {i'.p} := by rw [he.parts _ _ hti]; simp [ITE.thenB]
    rw [hparts] at ha hb
    exact hab (ha.trans hb.symm)

/-! ## Leaving, and volitionally grassroots protocols -/

/-- Definition (Left): "`x` has left in `c` if no `(t, Q') ∈ R(Q)` with `x ∈ Q'` is
machine-enabled in any configuration `c'` of `𝓕(Q)` with `c →* c' ⊆ T(Q)`."
"Let `𝓕` be a volitional transactions-based protocol over `R`, `Q ⊂ Π`, `c` a configuration of
`𝓕(Q)`, and `x ∈ Q`."
Difference: none. -/
def HasLeft (h : VPSpec SF R r) (Q : Set Ag) (c : AConfig Ag S) (x : Ag) : Prop :=
  ∀ g, g ∈ (R.restrictTo SF Q).vg → x ∈ g.guard →
    ∀ c', ((vProtocol SF R r h).sys Q).Reach c c' → ¬ g.MachineEnabled c'

/-- "In whose last configuration some agent of `P` and some agent of `P'` have not left."
Difference: reading.  Decision 72. -/
def NotLeftAtEnd (h : VPSpec SF R r) (Q P P' : Set Ag) (u : ℕ → Option (AConfig Ag S)) : Prop :=
  ∃ n c, u n = some c ∧ u (n + 1) = none ∧ (∃ x, x ∈ P ∧ ¬ HasLeft h Q c x) ∧
    ∃ y, y ∈ P' ∧ ¬ HasLeft h Q c y

/-- Definition (Interactive Among the Agents That Have Not Left): "for every `Q ⊂ Π` and disjoint
nonempty `P, P' ⊆ Q`, every prefix of a correct run of `𝓕(Q)` containing no interaction between
`P` and `P'`, in whose last configuration some agent of `P` and some agent of `P'` have not left,
is a prefix of a correct run of `𝓕(Q)` that contains one."
Difference: reading.  Decision 72. -/
def InteractiveNotLeft (h : VPSpec SF R r) : Prop :=
  ∀ Q P P' : Set Ag, Q.Finite → P ⊆ Q → P' ⊆ Q → P.Nonempty → P'.Nonempty → Disjoint P P' →
    ∀ u r₁, ((vProtocol SF R r h).sys Q).IsRun r₁ → ((vProtocol SF R r h).sys Q).Correct r₁ →
      SeqPrefix u r₁ → ¬ (vProtocol SF R r h).Interactive Q P P' u → NotLeftAtEnd h Q P P' u →
      ∃ r₂, ((vProtocol SF R r h).sys Q).IsRun r₂ ∧ ((vProtocol SF R r h).sys Q).Correct r₂ ∧
        SeqPrefix u r₂ ∧ (vProtocol SF R r h).Interactive Q P P' r₂

/-- "An interactive protocol is interactive among the agents that have not left." -/
theorem interactiveNotLeft_of_interactive (h : VPSpec SF R r)
    (hI : (vProtocol SF R r h).IsInteractive) : InteractiveNotLeft h :=
  fun Q P P' hQ hP hP' hPn hP'n hd u r₁ hr hc hu hno _ =>
    hI Q P P' hQ hP hP' hPn hP'n hd u r₁ hr hc hu hno

/-- The condition on first interactions: "for every disjoint nonempty `P, P' ⊂ Π` and every safe
run of `𝓕(P ∪ P')` interactive between `P` and `P'`, the first interaction of `P` and `P'` is
induced by a volition-guarded transaction `(t, Q')` with `Q' ∩ P ≠ ∅` and `Q' ∩ P' ≠ ∅`."
Difference: reading.  Decision 72. -/
def FirstInteractionsWilled (h : VPSpec SF R r) : Prop :=
  ∀ P P' : Set Ag, P.Finite → P'.Finite → P.Nonempty → P'.Nonempty → Disjoint P P' →
    ∀ u, ((vProtocol SF R r h).sys (P ∪ P')).IsRun u → ((vProtocol SF R r h).sys (P ∪ P')).Safe u →
      ∀ n, (vProtocol SF R r h).FirstInteraction (P ∪ P') P P' u n →
        ∀ s s', u n = some s → u (n + 1) = some s' →
          ∃ g, g ∈ (R.restrictTo SF (P ∪ P')).vg ∧
            VolMachTrans (P ∪ P') (SF.S (P ∪ P')) (R.restrictTo SF (P ∪ P')).TR r g s s' ∧
            (g.guard ∩ P).Nonempty ∧ (g.guard ∩ P').Nonempty

/-- Definition (Volitionally Grassroots): "volitionally grassroots if it is oblivious, interactive
among the agents that have not left, and" the condition on first interactions.
Difference: none. -/
def VolitionallyGrassroots (h : VPSpec SF R r) : Prop :=
  (vProtocol SF R r h).Oblivious ∧ InteractiveNotLeft h ∧ FirstInteractionsWilled h

/-- "A grassroots protocol meeting the condition on first interactions is volitionally
grassroots." -/
theorem volitionallyGrassroots_of_grassroots (h : VPSpec SF R r)
    (hG : (vProtocol SF R r h).IsGrassroots) (hF : FirstInteractionsWilled h) :
    VolitionallyGrassroots h :=
  ⟨hG.1, interactiveNotLeft_of_interactive h hG.2, hF⟩

/-- Corollary (Volitional Coalescence): "Let `𝓕` be a volitionally grassroots protocol, `Q ⊂ Π`,
and `P, P' ⊆ Q` disjoint instances in a prefix `r` of a correct run of `𝓕(Q)`, each holding an
agent that has not left in the last configuration of `r`.  Then `r` is a prefix of a correct run
of `𝓕(Q)` in which `P` and `P'` coalesce."
Difference: reading.  Decisions 64, 66, 72.
Implies: `hV` is that the protocol is volitionally grassroots, and `hQ` that `Q` is finite, as the
paper assumes of a set of agents.  `u` is a prefix of the correct run `r₁` of `𝓕(Q)`, and `P` and
`P'` are disjoint instances in `u`.  `hlast` is that each of them has an agent that has not left
in the last configuration of `u`, by decision 72.  `r₂` is a correct run of `𝓕(Q)` with `u` as a
prefix, in which `P` and `P'` coalesce. -/
theorem volitional_coalescence (h : VPSpec SF R r) (hV : VolitionallyGrassroots h)
    {Q P P' : Set Ag} (hQ : Q.Finite) (hdisj : Disjoint P P')
    {u r₁ : ℕ → Option (AConfig Ag S)} (hr : ((vProtocol SF R r h).sys Q).IsRun r₁)
    (hc : ((vProtocol SF R r h).sys Q).Correct r₁) (hu : SeqPrefix u r₁)
    (hI : (vProtocol SF R r h).IsInstance Q u P) (hI' : (vProtocol SF R r h).IsInstance Q u P')
    (hlast : NotLeftAtEnd h Q P P' u) :
    ∃ r₂, ((vProtocol SF R r h).sys Q).IsRun r₂ ∧ ((vProtocol SF R r h).sys Q).Correct r₂ ∧
      SeqPrefix u r₂ ∧ (vProtocol SF R r h).Coalesce Q r₂ P P' :=
  Protocol.coalescence_of_interactive _ hdisj hI hI'
    (fun hno => hV.2.1 Q P P' hQ hI.2.1 hI'.2.1 hI.1 hI'.1 hdisj u r₁ hr hc hu hno hlast)

end Protocol

end Grassroots.VMAT
