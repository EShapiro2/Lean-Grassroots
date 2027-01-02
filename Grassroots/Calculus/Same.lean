/-
Grassroots Contracts Calculus, Section 3.2: two representations of one ground instance (decision 137) have the
same head, body, participants, guards and volition, and may be taken in the same states.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 081d6300, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Truth

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem Imp.rep_congr {C : Imp TS} {f g : Var → Tm Ag} (h : ∀ x ∈ C.vars, f x = g x) :
    C.rep f = C.rep g := by
  classical
  funext v
  by_cases hv : v ∈ C.vars ∧ TS.overAgents (C.ty v)
  · simp only [Imp.rep, hv, and_self, ite_true]
    congr 1
    funext u
    apply propext
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [← h u h1, ← h v hv.1]; exact h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h u h1, h v hv.1]; exact h3⟩
  · rw [Imp.rep_of_not hv, Imp.rep_of_not hv]

theorem Imp.merge_congr {C : Imp TS} {S : Sig TS} {f g : Var → Tm Ag}
    (h : ∀ x ∈ C.vars, f x = g x) : C.merge S f = C.merge S g := by
  simp only [Imp.merge, Imp.rep_congr h]

namespace Act
variable {a b : Act TS Ag}

theorem agree_refl (a : Act TS Ag) : a.Agree a := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Agree.symm (h : a.Agree b) : b.Agree a :=
  ⟨h.1.symm, h.2.1.symm, fun x hx => (h.2.2 x (by rw [h.2.1]; exact hx)).symm⟩

theorem Agree.trans {c : Act TS Ag} (h : a.Agree b) (h' : b.Agree c) : a.Agree c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1,
    fun x hx => (h.2.2 x hx).trans (h'.2.2 x (by rw [← h.2.1]; exact hx))⟩

theorem Agree.bodyLit (h : a.Agree b) {l : BLit} (hl : l ∈ a.imp.head ∨ l ∈ a.imp.body) :
    a.bodyLit W l = b.bodyLit W l := by
  have hag : l.agent ∈ a.imp.vars := Imp.agents_subset_vars
    (hl.imp (fun h => ⟨l, h, rfl⟩) (fun h => ⟨l, h, rfl⟩))
  simp only [Act.bodyLit, h.2.2 _ hag]
  congr 2
  refine List.map_congr_left (fun t ht => Tm.bind_congr (fun o ho => ?_))
  cases o with
  | none => rfl
  | some v => simp only [bodyVal, h.2.2 v (occurs_vars hl ht ho)]

theorem Agree.head (h : a.Agree b) (S : Sig TS) : a.head W S = b.head W S := by
  simp only [Act.head, ← h.2.1]
  rw [List.map_congr_left (fun l hl => h.bodyLit (W := W) (Or.inl hl))]

theorem Agree.body (h : a.Agree b) : a.body W = b.body W := by
  simp only [Act.body, ← h.2.1]
  exact List.map_congr_left (fun l hl => h.bodyLit (W := W) (Or.inr hl))

theorem Agree.participants (h : a.Agree b) : a.participants W = b.participants W := by
  ext p
  simp only [Act.participants, ← h.2.1, Set.mem_ofPred_eq]
  refine exists_congr (fun x => and_congr_right (fun hx => ?_))
  rw [h.2.2 x (Imp.agents_subset_vars hx)]

theorem Agree.guards (h : a.Agree b) : a.guards W = b.guards W := by
  ext p
  simp only [Act.guards, ← h.2.1, Set.mem_ofPred_eq]
  refine exists_congr (fun x => and_congr_right (fun hx => ?_))
  rw [h.2.2 x (Or.inr hx)]

theorem Agree.created (h : a.Agree b) : a.created W = b.created W := by
  ext p
  simp only [Act.created, ← h.2.1, Set.mem_ofPred_eq]
  refine exists_congr (fun x => and_congr_right (fun hx => ?_))
  rw [h.2.2 x (Imp.agents_subset_vars hx.2.1)]

/-- The head of an implication, with two values that agree on its variables. -/
theorem withImp_head {D : Imp TS} {S : Sig TS} (hv : ∀ v ∈ D.headVars, a.val v = b.val v) :
    (a.withImp D).head W S = (b.withImp D).head W S := by
  simp only [Act.head, withImp]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  simp only [Act.bodyLit, hv _ ⟨l, hl, Or.inl rfl⟩]
  congr 2
  refine List.map_congr_left (fun t ht => Tm.bind_congr (fun o ho => ?_))
  cases o with
  | none => rfl
  | some v => simp only [bodyVal, hv v ⟨l, hl, Or.inr ⟨t, ht, ho⟩⟩]

theorem Agree.volition (hS : ContractSet.WellFormed 𝒢) (hG : a.contract ∈ 𝒢) (h : a.Agree b) (S : Sig TS) :
    a.volition W S = b.volition W S := by
  have key : ∀ D ∈ a.contract.named a.imp, (a.withImp D).head W S = (b.withImp D).head W S := fun D hD =>
    withImp_head fun v hv => h.2.2 v
      ((Contract.named_one (hS.wf _ hG).c3 (Contract.named_symm hD)).head v hv).1
  simp only [Act.volition, ← h.1, ← h.2.1, h.participants, Volition.mk.injEq, true_and]
  ext l
  exact exists_congr fun D => and_congr_right fun hD => by rw [key D hD]

theorem merge_agents_vars {C : Imp TS} {S : Sig TS} {val : Var → Tm Ag} (hf : C.Form) {x : Var}
    (hx : x ∈ (C.merge S val).agents) : x ∈ C.vars := by
  obtain ⟨y, hy, rfl⟩ := Imp.merge_agents hx
  exact (Imp.rep_spec (Imp.agents_subset_vars hy) (hf.3 _ hy)).1

theorem Agree.isAct (hS : ContractSet.WellFormed 𝒢) (h : a.Agree b) (ha : a.IsAct W 𝒢) :
    b.IsAct W 𝒢 := by
  have hf := ha.impIn.form hS ha.mem
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
  obtain ⟨G, C, g⟩ := b
  obtain ⟨e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  subst e1 e2
  rw [Imp.merge_congr e3] at h5 h6
  refine ⟨h1, h2, fun x hx => ?_, fun x hx y hy ox oy hne he => ?_, h5, fun t => ?_⟩
  · show W.hasType (g x) _
    rw [← e3 x hx]; exact h3 x hx
  · refine h4 x hx y hy ox oy hne ?_
    rw [e3 x hx, e3 y hy]; exact he
  · refine Iff.trans (exists_congr fun x => and_congr_right fun hx => ?_)
      ((h6 t).trans (exists_congr fun x => and_congr_right fun hx => ?_))
    · rw [e3 x (merge_agents_vars hf hx.2.1)]
    · rw [e3 x (Imp.agents_subset_vars hx.2.1)]

theorem Agree.mayBeTaken (hS : ContractSet.WellFormed 𝒢) (h : a.Agree b) {s : State TS Ag}
    (ha : MayBeTaken W 𝒢 P s a) : MayBeTaken W 𝒢 P s b := by
  obtain ⟨h1, h2, ⟨r1, r2, r3, r4⟩, h4⟩ := ha
  simp only [Act.Undertakes, h.head, h.body, h.participants, h.guards, h.created, h.1,
    h.volition hS h1.mem] at h2 r1 r2 r3 r4 h4
  exact ⟨h.isAct hS h1, h2, ⟨r1, r2, r3, r4⟩, h4⟩

/-- One ground instance is one act. -/
theorem Agree.same (hS : ContractSet.WellFormed 𝒢) (hG : a.contract ∈ 𝒢) (h : a.Agree b) (S : Sig TS) :
    a.Same W S b where
  contract := h.1
  imp := congrArg Imp.parts h.2.1
  head l := by rw [h.head]
  body l := by rw [h.body]
  participants := h.participants
  created := h.created
  volition := h.volition hS hG S

theorem Same.refl (a : Act TS Ag) (S : Sig TS) : a.Same W S a :=
  ⟨rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, rfl, rfl⟩

theorem Same.symm {S : Sig TS} (h : a.Same W S b) : b.Same W S a :=
  ⟨h.contract.symm, h.imp.symm, fun l => (h.head l).symm, fun l => (h.body l).symm,
    h.participants.symm, h.created.symm, h.volition.symm⟩

theorem Same.trans {S : Sig TS} {c : Act TS Ag} (h : a.Same W S b) (h' : b.Same W S c) :
    a.Same W S c :=
  ⟨h.contract.trans h'.contract, h.imp.trans h'.imp, fun l => (h.head l).trans (h'.head l),
    fun l => (h.body l).trans (h'.body l),
    h.participants.trans h'.participants, h.created.trans h'.created, h.volition.trans h'.volition⟩

/-- One act produces one configuration. -/
theorem Same.produce {S : Sig TS} (h : a.Same W S b) (c : Config Ag) :
    Calculus.produce S c (a.head W S) = Calculus.produce S c (b.head W S) := by
  funext p
  simp only [Calculus.produce, Calculus.add, Calculus.remove, h.head]

/-- An agent that guards an act and undertakes a contract by it does so by the implied undertaking of the
contract: by C4 no other implication has a guard that undertakes. -/
theorem IsAct.undertakes_guard (hS : ContractSet.WellFormed 𝒢) (ha : a.IsAct W 𝒢) {p : Ag} {T : String}
    (hu : a.Undertakes W (sig 𝒢) p T) (hg : p ∈ a.guards W) :
    a.imp = a.contract.impliedUndertaking := by
  rcases ha.impIn with h | ⟨n, hn, h⟩
  · exact h
  exfalso
  obtain ⟨x, hx, hxp⟩ := hg
  obtain ⟨l, hl, he, -⟩ := mem_head.1 hu
  have hf := ha.impIn.form hS ha.mem
  have hag : W.agentOf (a.val l.agent) = p := congrArg Lit.agent he
  have hla : l.agent ∈ a.imp.agents := Or.inl ⟨l, hl, rfl⟩
  have hxa := hf.2 x hx
  have hval : a.val l.agent = a.val x := by
    rw [val_agent hf ha.wellTyped hla, val_agent hf ha.wellTyped hxa, hag, hxp]
  have hpred : l.atom.pred = Pred.undertake := congrArg (fun l => l.atom.pred) he
  have hneg : l.neg = false := congrArg Lit.neg he
  have hone := ha.one l.agent (agents_subset_vars hla) x (agents_subset_vars hxa) (hf.3 _ hla) (hf.3 _ hxa)
  have hx' : x ∈ n.imp.guards := by rw [h] at hx; exact hx
  rw [h] at hl
  rcases Contract.mem_withUndertakings_head.1 hl with h1 | ⟨y, hy, -, T', -, rfl⟩
  · have h2 := (((hS.wf _ ha.mem).c4 n hn l h1).2 hneg hpred).2.1
    by_cases hxy : l.agent = x
    · exact h2.1 (hxy ▸ hx')
    · have h3 : ∀ v, v ∈ a.imp.one ↔ v ∈ n.imp.one := fun v => by rw [h]; rfl
      rcases hone hxy hval with h4 | h4
      · exact (h2.2 x hx').1 ((h3 _).1 h4)
      · exact (h2.2 x hx').2 ((h3 _).1 h4)
  · have hc : a.imp.Creates y := by rw [h]; exact Contract.withUndertakings_creates.2 hy
    obtain ⟨z, hz, hze⟩ := (ha.creates (a.val y)).2 ⟨y, hc, rfl⟩
    obtain ⟨z', hz', rfl⟩ := Imp.merge_agents hz.2.1
    apply hz.2.2.1
    have hzx : a.imp.rep a.val z' = a.imp.rep a.val x := by
      refine Imp.rep_eq (agents_subset_vars hz') (hf.3 _ hz') (agents_subset_vars hxa) (hf.3 _ hxa) ?_
      rw [← Imp.val_rep (C := a.imp) (val := a.val) z']
      exact hze.trans hval
    rw [hzx]
    exact Imp.mem_merge_guards.2 ⟨x, hx, rfl⟩

/-- R4 is of the act, and of no ground instance of it: "If `p` neither guards the act nor is created by it" has one
meaning with the guards of each ground instance. -/
theorem Same.ready (hS : ContractSet.WellFormed 𝒢) (h : a.Same W (sig 𝒢) b) (ha : a.IsAct W 𝒢)
    {c : Config Ag} (hr : Ready W 𝒢 c a) : Ready W 𝒢 c b := by
  have hund : ∀ p T, b.Undertakes W (sig 𝒢) p T ↔ a.Undertakes W (sig 𝒢) p T := fun p T => (h.head _).symm
  refine ⟨fun l hl => hr.body l ((h.body l).2 hl), ?_, ?_, ?_⟩
  · intro p hp
    rw [hund, ← h.contract]
    exact hr.r2 p (h.participants ▸ hp)
  · intro p hp
    exact hr.r3 p (h.created ▸ hp)
  · intro p T hu K hK hT
    obtain ⟨h1, h2⟩ := hr.r4 p T ((hund p T).1 hu) K hK hT
    refine ⟨fun T' hT' => by rw [hund]; exact h1 T' hT', fun hg hc => ?_⟩
    rw [← h.contract]
    refine h2 (fun hg' => hg ?_) (h.created ▸ hc)
    have h3 := ha.undertakes_guard hS ((hund p T).1 hu) hg'
    have h4 : b.imp.guards = [] → False := fun e => by
      have := h.imp
      have h5 : Contract.undertaker ∈ a.imp.parts.guards := by rw [h3]; simp [Imp.parts, Contract.impliedUndertaking]
      rw [this] at h5
      simp [Imp.parts, e] at h5
    have h5 : ∀ x, x ∈ b.imp.guards ↔ x = Contract.undertaker := by
      intro x
      have : x ∈ b.imp.parts.guards ↔ x ∈ a.imp.parts.guards := by rw [h.imp]
      rw [h3] at this
      simpa [Imp.parts, Contract.impliedUndertaking] using this
    have h6 : ∀ x ∈ b.imp.agents, x = Contract.undertaker := by
      intro x hx
      refine Contract.impliedUndertaking_agents (G := a.contract) ?_
      have e1 : ∀ l, l ∈ b.imp.head ↔ l ∈ a.imp.head := fun l => by
        have := congrArg (fun q : Parts BLit BLit => l ∈ q.head) h.imp
        exact (iff_of_eq this).symm
      have e2 : ∀ l, l ∈ b.imp.body ↔ l ∈ a.imp.body := fun l => by
        have := congrArg (fun q : Parts BLit BLit => l ∈ q.body) h.imp
        exact (iff_of_eq this).symm
      rw [← h3]
      exact hx.imp (fun ⟨l, hl, e⟩ => ⟨l, (e1 l).1 hl, e⟩) (fun ⟨l, hl, e⟩ => ⟨l, (e2 l).1 hl, e⟩)
    obtain ⟨x, hx, rfl⟩ : p ∈ b.participants W := Act.head_agent_mem hu
    exact ⟨x, (h5 x).2 (h6 x hx), rfl⟩

/-- The premises of Act, but for the guards, are of the act, and of no ground instance of it. -/
theorem Same.mayBeTaken (hS : ContractSet.WellFormed 𝒢) (h : a.Same W (sig 𝒢) b) (hb : b.IsAct W 𝒢)
    (hg : b.guards W ⊆ a.guards W) {s : State TS Ag} (ha : MayBeTaken W 𝒢 P s a) : MayBeTaken W 𝒢 P s b :=
  ⟨hb, h.participants ▸ ha.parts, h.ready hS ha.isAct ha.ready,
    fun q hq => h.volition ▸ ha.willed q (hg hq)⟩

/-- "By C3, alternatives have the same participants and the same volition."  This is the first half.
Difference: none. -/
theorem Alternative.participants (hS : ContractSet.WellFormed 𝒢) (h : Alternative W 𝒢 a b) :
    a.participants W = b.participants W := by
  obtain ⟨-, -, a', b', h1, ha, h2, hb, hc, hn, hv⟩ := h
  rw [h1.participants, h2.participants]
  have hw := (hS.wf _ ha.mem).c3
  have key : ∀ D ∈ a'.contract.named a'.imp, a'.imp.OneNamed D := fun D hD => Contract.named_one hw hD
  have e : ∀ x ∈ a'.imp.agents, a'.val x = b'.val x := fun x hx => hv x fun D hD =>
    ⟨Imp.agents_subset_vars ((key D hD).agents x hx).1, ((key D hD).agents x hx).2⟩
  have e' : ∀ x ∈ b'.imp.agents, x ∈ a'.imp.agents := fun x hx =>
    ((Contract.named_one hw (Contract.named_symm hn)).agents x hx).1
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ((key _ hn).agents x hx).1, by rw [e x hx]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, e' x hx, by rw [e x (e' x hx)]⟩

/-- "By C3, alternatives have the same participants and the same volition."  This is the second half: each implication has
one origin, and each variable of the heads of a named act is an argument of it.
Difference: none.  Decision 234. -/
theorem Alternative.volition (hS : ContractSet.WellFormed 𝒢) (h : Alternative W 𝒢 a b) :
    a.volition W (sig 𝒢) = b.volition W (sig 𝒢) := by
  have hp := h.participants hS
  obtain ⟨-, -, a', b', h1, ha, h2, hb, hc, hn, hn'⟩ := h
  have hw := (hS.wf _ ha.mem).c3
  have e := Contract.named_named hw hn
  have hp' : a'.participants W = b'.participants W := h1.participants.symm.trans (hp.trans h2.participants)
  rw [h1.volition, h2.volition]
  have key : ∀ D ∈ a'.contract.named a'.imp, (a'.withImp D).head W (sig 𝒢) = (b'.withImp D).head W (sig 𝒢) :=
    fun D hD => withImp_head fun v hv => hn' v fun D' hD' => by
      have h1 := Contract.named_one hw (Contract.named_named hw hD ▸ hD' : D' ∈ a'.contract.named D)
      have h2 := Contract.named_one hw (Contract.named_symm hD)
      exact ⟨(h1.head v hv).1, (h1.head v hv).2.trans (h2.head v hv).2.symm⟩
  simp only [Act.volition, ← hc, e, hp', Volition.mk.injEq, true_and]
  ext l
  exact exists_congr fun D => and_congr_right fun hD => by rw [key D (e ▸ hD)]

theorem Alternative.contract (h : Alternative W 𝒢 a b) : a.contract = b.contract := by
  obtain ⟨-, -, c, d, h1, -, h3, -, h5, -⟩ := h
  rw [h1.contract, h3.contract, h5]

theorem Alternative.of_same_left {a' : Act TS Ag} (h : Alternative W 𝒢 a b) (hs : a'.Same W (sig 𝒢) a)
    (ha : a'.IsAct W 𝒢) : Alternative W 𝒢 a' b := by
  obtain ⟨-, hb, c, d, h1, h2⟩ := h
  exact ⟨ha, hb, c, d, hs.trans h1, h2⟩

theorem Alternative.of_same_right {b' : Act TS Ag} (h : Alternative W 𝒢 a b) (hs : b'.Same W (sig 𝒢) b)
    (hb : b'.IsAct W 𝒢) : Alternative W 𝒢 a b' := by
  obtain ⟨ha, -, c, d, h1, h2, h3, h4⟩ := h
  exact ⟨ha, hb, c, d, h1, h2, hs.trans h3, h4⟩

/-- An alternative that may be taken by `Q` has a ground instance with the guards `Q` that may be taken. -/
theorem Alternative.instance_ {s : State TS Ag} {Q : Set Ag} (h : Alternative W 𝒢 a b)
    (hb : MayBeTakenBy W 𝒢 P s b Q) :
    ∃ b', Alternative W 𝒢 a b' ∧ MayBeTaken W 𝒢 P s b' ∧ b'.guards W = Q := by
  obtain ⟨b', h1, h2, h3⟩ := hb
  exact ⟨b', h.of_same_right h1.symm h2.isAct, h2, h3⟩

/-- "Each act is an alternative of itself." -/
theorem IsAct.alternative (ha : a.IsAct W 𝒢) : Alternative W 𝒢 a a :=
  ⟨ha, ha, a, a, .refl a _, ha, .refl a _, ha, rfl, Contract.named_self, fun _ _ => rfl⟩

theorem IsAct.alternative_of_same (ha : a.IsAct W 𝒢) (hb : b.IsAct W 𝒢) (h : a.Same W (sig 𝒢) b) :
    Alternative W 𝒢 a b :=
  ⟨ha, hb, a, a, .refl a _, ha, h.symm, ha, rfl, Contract.named_self, fun _ _ => rfl⟩

end Act

end Grassroots.Calculus
