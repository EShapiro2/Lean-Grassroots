/-
Volition-Guarded Multiagent Atomic Transactions, Section 3.2: Transactions-Based Grassroots
Protocols.
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/grassroots-protocols.tex and sections/appendix-proofs.tex.
-/
import Grassroots.VMAT.Interleavings

namespace Grassroots.VMAT

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)

variable {Ag S : Type} [Inhabited S]

/-- Definition (Transactions Over a Local-State Function): "A set of transactions `R` is over `S`
if every transaction `t ∈ R` is a multiagent transition over `Q` and `S(P')` for some
`Q ⊆ P' ⊂ Π`."
"Let `S` be a local-states function."
Difference: none. -/
def OverLS (SF : LocalStates Ag S) (R : Set (MTrans Ag S)) : Prop :=
  ∀ t, t ∈ R → ∃ P', P'.Finite ∧ t.parts ⊆ P' ∧ t.Over (SF.S P')

/-- "`R(P) := {t ∈ R : t is over Q and S(P'), Q ⊆ P' ⊆ P}`."
"Given such a set `R` and `P ⊂ Π`"
Difference: reading.  Decision 67. -/
def restrictTo (SF : LocalStates Ag S) (R : Set (MTrans Ag S)) (P : Set Ag) : Set (MTrans Ag S) :=
  {t | t ∈ R ∧ ∃ P', t.parts ⊆ P' ∧ P' ⊆ P ∧ t.Over (SF.S P')}

theorem restrictTo_mono (SF : LocalStates Ag S) (R : Set (MTrans Ag S)) {P Q : Set Ag}
    (h : P ⊆ Q) : restrictTo SF R P ⊆ restrictTo SF R Q := by
  rintro t ⟨ht, P', h1, h2, h3⟩
  exact ⟨ht, P', h1, h2.trans h, h3⟩

theorem mem_restrictTo {SF : LocalStates Ag S} {R : Set (MTrans Ag S)} {P : Set Ag}
    {t : MTrans Ag S} (h : t ∈ restrictTo SF R P) : t.parts ⊆ P ∧ t.Over (SF.S P) := by
  obtain ⟨-, P', h1, h2, h3⟩ := h
  exact ⟨h1.trans h2, fun p hp => ⟨SF.mono _ _ h2 (h3 p hp).1, SF.mono _ _ h2 (h3 p hp).2⟩⟩

/-- Definition (Contained): "A set of transactions `R` over a local-states function `S` is
contained if for every `P ⊂ Π`, every `t = c → c'` in `R` with participants `Q ⊆ P` and
`c ∈ S(P)^Q` is in `R(P)`."
Difference: none. -/
def Contained (SF : LocalStates Ag S) (R : Set (MTrans Ag S)) : Prop :=
  ∀ P t, t ∈ R → t.parts ⊆ P → (∀ p, p ∈ t.parts → t.src p ∈ SF.S P) → t ∈ restrictTo SF R P

/-- The equivalence "of `∼` restricted to `R(P)`".
Difference: reading.  Decision 67. -/
def relOn (r : MTrans Ag S → MTrans Ag S → Prop) (M : Set (MTrans Ag S)) (t t' : MTrans Ag S) :
    Prop := r t t' ∧ t ∈ M ∧ t' ∈ M

theorem TransEquiv.relOn {R M : Set (MTrans Ag S)} {r : MTrans Ag S → MTrans Ag S → Prop}
    (he : TransEquiv R r) (hsub : M ⊆ R) : TransEquiv M (relOn r M) where
  mem := fun _ _ h => ⟨h.2.1, h.2.2⟩
  refl := fun t ht => ⟨he.refl t (hsub ht), ht, ht⟩
  symm := fun _ _ h => ⟨he.symm _ _ h.1, h.2.2, h.2.1⟩
  trans := fun _ _ _ h h' => ⟨he.trans _ _ _ h.1 h'.1, h.2.1, h'.2.2⟩
  parts := fun _ _ h => he.parts _ _ h.1
  countable := by
    refine (he.countable.image (fun K => K ∩ M)).mono ?_
    rintro K ⟨t, ht, rfl⟩
    refine ⟨cls r t, ⟨t, hsub ht, rfl⟩, ?_⟩
    ext u
    exact ⟨fun hu => ⟨hu.1, ht, hu.2⟩, fun hu => ⟨hu.1, hu.2.2⟩⟩

/-- What Definition (Transactions-Based Protocol) assumes: "a set of machine transactions over
`S`, in which distinct transactions have disjoint `P`-closures for every `P ⊂ Π`, with
transaction equivalence `∼`."
Difference: none. -/
structure TBSpec (SF : LocalStates Ag S) (R : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) : Prop where
  over : OverLS SF R
  equiv : TransEquiv R r
  disj : ∀ P t, t ∈ R → ∀ t', t' ∈ R → ∀ x, x ∈ closure (SF.S P) t P →
    x ∈ closure (SF.S P) t' P → t = t'

/-- Definition (Transactions-Based Protocol): "assigns to each `P ⊂ Π` the multiagent transition
system `𝓕(P) := (S(P)^P, {s₀}^P, R(P)↑P, ∼↑P)`, where `R(P)↑P` and `∼↑P` are the `P`-closures … of
`R(P)` and of `∼` restricted to `R(P)`."
"In particular `𝒜(P) = S(P)`, monotone as … requires"
Difference: none. -/
def tbProtocol (SF : LocalStates Ag S) (R : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (h : TBSpec SF R r) : Protocol Ag S where
  sys := fun P => closureSys (SF.S P) (SF.init P) (restrictTo SF R P)
    (relOn r (restrictTo SF R P)) (h.equiv.relOn (fun _ ht => ht.1)) P
    (fun t ht t' ht' => h.disj P t ht.1 t' ht'.1)
  agentStates := SF.S
  multi := fun _ => ⟨rfl, rfl⟩
  mono := SF.mono

/-! ## Closures and the two groups -/

section Glue
variable {SF : LocalStates Ag S} {P P' : Set Ag}

theorem configOver_glue {c d : Ag → S} (hc : ConfigOver P (SF.S P) c)
    (hd' : ConfigOver P' (SF.S P') d) : ConfigOver (P ∪ P') (SF.S (P ∪ P')) (glue P c d) := by
  constructor
  · intro p hp
    by_cases hpP : p ∈ P
    · rw [glue_mem hpP]
      exact SF.mono _ _ Set.subset_union_left (hc.1 p hpP)
    · rw [glue_not_mem hpP]
      exact SF.mono _ _ Set.subset_union_right (hd'.1 p (hp.resolve_left hpP))
  · intro p hp
    rw [glue_not_mem (fun h => hp (Or.inl h))]
    exact hd'.2 p (fun h => hp (Or.inr h))

/-- "Every agent outside `Q` is thus stationary and `Q` matches `t`, so
`e_k → e_{k+1} ∈ t↑(P ∪ P')`." -/
theorem closure_glue_left {t : MTrans Ag S} {c c' d : Ag → S}
    (h : (c, c') ∈ closure (SF.S P) t P) (hd' : ConfigOver P' (SF.S P') d) :
    (glue P c d, glue P c' d) ∈ closure (SF.S (P ∪ P')) t (P ∪ P') := by
  refine ⟨h.1.trans Set.subset_union_left, configOver_glue h.2.1 hd',
    configOver_glue h.2.2.1 hd', ?_, ?_⟩
  · intro q hq
    show glue P c d q = _ ∧ glue P c' d q = _
    rw [glue_mem (h.1 hq), glue_mem (h.1 hq)]
    exact h.2.2.2.1 q hq
  · intro p _ hq
    show glue P c d p = glue P c' d p
    by_cases hpP : p ∈ P
    · rw [glue_mem hpP, glue_mem hpP]
      exact h.2.2.2.2 p hpP hq
    · rw [glue_not_mem hpP, glue_not_mem hpP]

theorem closure_glue_right (hd : Disjoint P P') {t : MTrans Ag S} {c d d' : Ag → S}
    (h : (d, d') ∈ closure (SF.S P') t P') (hc : ConfigOver P (SF.S P) c) :
    (glue P c d, glue P c d') ∈ closure (SF.S (P ∪ P')) t (P ∪ P') := by
  have hnot : ∀ q, q ∈ P' → q ∉ P := fun q hq hqP => Set.disjoint_left.1 hd hqP hq
  refine ⟨h.1.trans Set.subset_union_right, configOver_glue hc h.2.1,
    configOver_glue hc h.2.2.1, ?_, ?_⟩
  · intro q hq
    show glue P c d q = _ ∧ glue P c d' q = _
    rw [glue_not_mem (hnot q (h.1 hq)), glue_not_mem (hnot q (h.1 hq))]
    exact h.2.2.2.1 q hq
  · intro p hp hq
    show glue P c d p = glue P c d' p
    by_cases hpP : p ∈ P
    · rw [glue_mem hpP, glue_mem hpP]
    · rw [glue_not_mem hpP, glue_not_mem hpP]
      exact h.2.2.2.2 p (hp.resolve_left hpP) hq

end Glue

open Classical in
/-- A machine transaction whose source is in a configuration has a transition from it. -/
theorem exists_closure_of_src {St : Set S} {t : MTrans Ag S} {P : Set Ag} (hover : t.Over St)
    (hP : t.parts ⊆ P) {c : Ag → S} (hc : ConfigOver P St c)
    (hsrc : ∀ q, q ∈ t.parts → c q = t.src q) : ∃ c₁, (c, c₁) ∈ closure St t P := by
  refine ⟨fun p => if p ∈ t.parts then t.tgt p else c p, hP, hc, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    show (if p ∈ t.parts then t.tgt p else c p) ∈ St
    split_ifs with hq
    · exact (hover p hq).2
    · exact hc.1 p hp
  · intro p hp
    show (if p ∈ t.parts then t.tgt p else c p) = default
    have hq : p ∉ t.parts := fun hq => hp (hP hq)
    simp only [hq, ↓reduceIte]
    exact hc.2 p hp
  · intro q hq
    exact ⟨hsrc q hq, by show (if q ∈ t.parts then t.tgt q else c q) = _; simp only [hq, ↓reduceIte]⟩
  · intro p _ hq
    show c p = (if p ∈ t.parts then t.tgt p else c p)
    simp only [hq, ↓reduceIte]

/-- The Proposition on oblivious transactions-based protocols: "A transactions-based protocol
over a contained set of transactions is oblivious provided that for every disjoint nonempty
`P, P' ⊂ Π`, no equivalence class whose transactions have participants spanning both `P` and `P'`
is ever enabled in any interleaving of correct runs of `𝓕(P)` and `𝓕(P')`."
Difference: reading.  Decision 68.
Implies: `h` is what Definition (Transactions-Based Protocol) assumes, and `hcont` that `R` is
contained.  `hspan` is the condition, by decision 68: for a transaction `t` of `R(P ∪ P')` with a
participant in `P` and a participant in `P'`, the class of `t` is enabled in no configuration of
an interleaving of a correct run of `𝓕(P)` and a correct run of `𝓕(P')`. -/
theorem tb_oblivious {SF : LocalStates Ag S} {R : Set (MTrans Ag S)}
    {r : MTrans Ag S → MTrans Ag S → Prop} (h : TBSpec SF R r) (hcont : Contained SF R)
    (hspan : ∀ P P' : Set Ag, P.Finite → P'.Finite → P.Nonempty → P'.Nonempty → Disjoint P P' →
      ∀ r₁ r₂ e, ((tbProtocol SF R r h).sys P).IsRun r₁ → ((tbProtocol SF R r h).sys P).Correct r₁ →
        ((tbProtocol SF R r h).sys P').IsRun r₂ → ((tbProtocol SF R r h).sys P').Correct r₂ →
        IsInterleaving P P' r₁ r₂ e →
        ∀ t, t ∈ restrictTo SF R (P ∪ P') → (t.parts ∩ P).Nonempty → (t.parts ∩ P').Nonempty →
          ∀ k ek, e k = some ek → ¬ ∃ t' s', r t t' ∧ t' ∈ restrictTo SF R (P ∪ P') ∧
            (ek, s') ∈ closure (SF.S (P ∪ P')) t' (P ∪ P')) :
    (tbProtocol SF R r h).Oblivious := by
  intro P P' hPf hP'f hPn hP'n hd r₁ r₂ e hr₁ hc₁ hr₂ hc₂ hint
  have hspan' := hspan P P' hPf hP'f hPn hP'n hd r₁ r₂ e hr₁ hc₁ hr₂ hc₂ hint
  obtain ⟨i, j, hby⟩ := hint
  have hnot : ∀ q, q ∈ P' → q ∉ P := fun q hq hqP => Set.disjoint_left.1 hd hqP hq
  have hout' : ∀ d, d ∈ ((tbProtocol SF R r h).sys P').states → ∀ p, p ∉ P' → d p = default :=
    fun d hd' p hp => hd'.2 p hp
  have hsafe := interleaving_safe (TU := (tbProtocol SF R r h).sys (P ∪ P')) hr₁ hc₁.1 hr₂ hc₂.1
    hby (G := fun c => c ∈ ((tbProtocol SF R r h).sys P).states)
    (G' := fun d => d ∈ ((tbProtocol SF R r h).sys P').states)
    (fun k c hc => hr₁.1.mem k c hc) (fun k d hd' => hr₂.1.mem k d hd') hout' (by funext p; simp [glue, tbProtocol, closureSys])
    (by
      rintro c c' d ⟨t, ht, hx⟩ hd'
      exact ⟨t, restrictTo_mono SF R Set.subset_union_left ht, closure_glue_left hx hd'⟩)
    (by
      rintro c d d' hc ⟨t, ht, hx⟩
      exact ⟨t, restrictTo_mono SF R Set.subset_union_right ht, closure_glue_right hd hx hc⟩)
  refine ⟨hsafe.1, hsafe.2, ?_⟩
  refine interleaving_live hc₁.2 hc₂.2 hby
    (G := fun c => c ∈ ((tbProtocol SF R r h).sys P).states)
    (G' := fun d => d ∈ ((tbProtocol SF R r h).sys P').states)
    (fun k c hc => hr₁.1.mem k c hc) (fun k d hd' => hr₂.1.mem k d hd') hout' ?_
  rintro x ⟨t, t₀, ⟨htt₀, htU, -⟩, hxt, -⟩
  have heq := h.equiv
  by_cases hsP : t.parts ⊆ P
  · -- the class is of the side of `P`
    refine Or.inl ⟨fun y => ∃ u, u ∈ restrictTo SF R P ∧ r t u ∧ y ∈ closure (SF.S P) u P,
      ?_, ?_, ?_⟩
    · rintro y y' ⟨u, hu, htu, hy⟩ ⟨u', hu', htu', hy'⟩
      exact ⟨u, u', ⟨heq.trans _ _ _ (heq.symm _ _ htu) htu', hu, hu'⟩, hy, hy'⟩
    · rintro c d hc hd' ⟨s', v, v', ⟨hvv', hv, hv'⟩, hxv, hgv'⟩
      have hvt : v = t := h.disj _ v hv.1 t htU.1 x hxv hxt
      subst hvt
      have hparts : v'.parts ⊆ P := by rw [← heq.parts _ _ hvv']; exact hsP
      have hsrc : ∀ q, q ∈ v'.parts → c q = v'.src q := by
        intro q hq
        have : glue P c d q = v'.src q := (hgv'.2.2.2.1 q hq).1
        rwa [show glue P c d q = c q from glue_mem (hparts hq)] at this
      have hv'P : v' ∈ restrictTo SF R P := hcont P v' hv'.1 hparts (by
        intro q hq
        rw [← hsrc q hq]
        exact hc.1 q (hparts hq))
      obtain ⟨c₁, hc₁'⟩ := exists_closure_of_src (mem_restrictTo hv'P).2 hparts hc hsrc
      exact ⟨(c, c₁), ⟨v', hv'P, hvv', hc₁'⟩, c₁, v', v', ⟨heq.refl _ hv'.1, hv'P, hv'P⟩, hc₁', hc₁'⟩
    · rintro y c c' d ⟨u, hu, htu, hy⟩ ⟨v, v', ⟨hvv', hv, hv'⟩, hyv, hcv'⟩ hd'
      have hvu : v = u := h.disj _ v hv.1 u hu.1 y hyv hy
      subst hvu
      exact ⟨t, v', ⟨heq.trans _ _ _ htu hvv', htU,
        restrictTo_mono SF R Set.subset_union_left hv'⟩, hxt, closure_glue_left hcv' hd'⟩
  · by_cases hsP' : t.parts ⊆ P'
    · -- the class is of the side of `P'`
      refine Or.inr (Or.inl ⟨fun y => ∃ u, u ∈ restrictTo SF R P' ∧ r t u ∧
        y ∈ closure (SF.S P') u P', ?_, ?_, ?_⟩)
      · rintro y y' ⟨u, hu, htu, hy⟩ ⟨u', hu', htu', hy'⟩
        exact ⟨u, u', ⟨heq.trans _ _ _ (heq.symm _ _ htu) htu', hu, hu'⟩, hy, hy'⟩
      · rintro c d hc hd' ⟨s', v, v', ⟨hvv', hv, hv'⟩, hxv, hgv'⟩
        have hvt : v = t := h.disj _ v hv.1 t htU.1 x hxv hxt
        subst hvt
        have hparts : v'.parts ⊆ P' := by rw [← heq.parts _ _ hvv']; exact hsP'
        have hsrc : ∀ q, q ∈ v'.parts → d q = v'.src q := by
          intro q hq
          have : glue P c d q = v'.src q := (hgv'.2.2.2.1 q hq).1
          rwa [show glue P c d q = d q from glue_not_mem (hnot q (hparts hq))] at this
        have hv'P : v' ∈ restrictTo SF R P' := hcont P' v' hv'.1 hparts (by
          intro q hq
          rw [← hsrc q hq]
          exact hd'.1 q (hparts hq))
        obtain ⟨d₁, hd₁⟩ := exists_closure_of_src (mem_restrictTo hv'P).2 hparts hd' hsrc
        exact ⟨(d, d₁), ⟨v', hv'P, hvv', hd₁⟩, d₁, v', v', ⟨heq.refl _ hv'.1, hv'P, hv'P⟩,
          hd₁, hd₁⟩
      · rintro y c d d' ⟨u, hu, htu, hy⟩ ⟨v, v', ⟨hvv', hv, hv'⟩, hyv, hdv'⟩ hc
        have hvu : v = u := h.disj _ v hv.1 u hu.1 y hyv hy
        subst hvu
        exact ⟨t, v', ⟨heq.trans _ _ _ htu hvv', htU,
          restrictTo_mono SF R Set.subset_union_right hv'⟩, hxt, closure_glue_right hd hdv' hc⟩
    · -- the participants span both
      refine Or.inr (Or.inr ?_)
      intro k ek hk ⟨s', v, v', ⟨hvv', hv, hv'⟩, hxv, hev'⟩
      have hvt : v = t := h.disj _ v hv.1 t htU.1 x hxv hxt
      subst hvt
      have hU := hxt.1
      obtain ⟨q, hq, hqP⟩ := Set.not_subset.1 hsP
      obtain ⟨q', hq', hqP'⟩ := Set.not_subset.1 hsP'
      exact hspan' v htU ⟨q', hq', (hU hq').resolve_right hqP'⟩
        ⟨q, hq, (hU hq).resolve_left hqP⟩ k ek hk ⟨v', s', hvv', hv', hev'⟩

end Grassroots.VMAT
