/-
GLP, the appendix Grassroots Definitions, "Transactions-Based Protocols": the protocols in which the
person acts.
Source: EShapiro2/GLP-ICLP-2026, commit 55d68af, sections/appendix-grassroots-defs.tex; the same
statements are in EShapiro2/CGLP (IGLP), commit 681e572, sections/grassroots.tex.
-/
import Grassroots.VMAT.TransactionsBased

namespace Grassroots.VMAT

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)

variable {Ag S : Type} [Inhabited S]

/-- "A partial equivalence `∼`" on a set of transactions `M`: "symmetric and transitive; its domain
`{t : t ∼ t}` is partitioned into countably many classes" (Definition (Transition System)).
Difference: none. -/
structure PartialTransEquiv (M : Set (MTrans Ag S)) (r : MTrans Ag S → MTrans Ag S → Prop) :
    Prop where
  mem : ∀ t t', r t t' → t ∈ M ∧ t' ∈ M
  symm : ∀ t t', r t t' → r t' t
  trans : ∀ t t' t'', r t t' → r t' t'' → r t t''
  countable : {K | ∃ t, r t t ∧ K = cls r t}.Countable

theorem PartialTransEquiv.relOn {R M : Set (MTrans Ag S)} {r : MTrans Ag S → MTrans Ag S → Prop}
    (he : PartialTransEquiv R r) : PartialTransEquiv M (relOn r M) where
  mem := fun _ _ h => ⟨h.2.1, h.2.2⟩
  symm := fun _ _ h => ⟨he.symm _ _ h.1, h.2.2, h.2.1⟩
  trans := fun _ _ _ h h' => ⟨he.trans _ _ _ h.1 h'.1, h.2.1, h'.2.2⟩
  countable := by
    refine (he.countable.image (fun K => K ∩ M)).mono ?_
    rintro K ⟨t, ht, rfl⟩
    refine ⟨cls r t, ⟨t, ht.1, rfl⟩, ?_⟩
    ext u
    exact ⟨fun hu => ⟨hu.1, ht.2.1, hu.2⟩, fun hu => ⟨hu.1, hu.2.2⟩⟩

/-- The transition system `(S^P, {s₀}^P, M↑P ∪ I↑P, ∼↑P)`. -/
def inputSys (St : Set S) (h0 : default ∈ St) (M I : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (he : PartialTransEquiv M r) (P : Set Ag)
    (hdisj : ∀ t, t ∈ M → ∀ t', t' ∈ M → ∀ x, x ∈ closure St t P → x ∈ closure St t' P → t = t') :
    TransSys (Ag → S) where
  states := {c | ConfigOver P St c}
  init := fun _ => default
  init_mem := ⟨fun _ _ => h0, fun _ _ => rfl⟩
  T := closureSet St M P ∪ closureSet St I P
  T_states := by
    rintro x (⟨t, -, hx⟩ | ⟨t, -, hx⟩) <;> exact ⟨hx.2.1, hx.2.2.1⟩
  T_ne := by
    rintro x (⟨t, -, hx⟩ | ⟨t, -, hx⟩) <;> exact closure_ne hx
  rel := relClosure St r P
  rel_T := by
    rintro x y ⟨t, t', htt, hx, hy⟩
    exact ⟨.inl ⟨t, (he.mem _ _ htt).1, hx⟩, .inl ⟨t', (he.mem _ _ htt).2, hy⟩⟩
  symm := by
    rintro x y ⟨t, t', htt, hx, hy⟩
    exact ⟨t', t, he.symm _ _ htt, hy, hx⟩
  trans := by
    rintro x y z ⟨t, t', htt, hx, hy⟩ ⟨u, u', huu, hy', hz⟩
    have : t' = u := hdisj t' (he.mem _ _ htt).2 u (he.mem _ _ huu).1 y hy hy'
    subst this
    exact ⟨t, u', he.trans _ _ _ htt huu, hx, hz⟩
  countable := by
    refine (he.countable.image (fun K => {y | ∃ t', t' ∈ K ∧ y ∈ closure St t' P})).mono ?_
    rintro K ⟨x, ⟨t, t', htt, hx, hx'⟩, rfl⟩
    refine ⟨cls r t, ⟨t, he.trans _ _ _ htt (he.symm _ _ htt), rfl⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨u, hu, hy⟩
      exact ⟨t, u, hu, hx, hy⟩
    · rintro ⟨u, u', huu, hxu, hy⟩
      have : u = t := hdisj u (he.mem _ _ huu).1 t (he.mem _ _ htt).1 x hxu hx
      subst this
      exact ⟨u', huu, hy⟩

/-- What Definition (Transactions-Based Protocol with Input) assumes: "`R` a set of transactions over
`S`, in which distinct transactions have disjoint `P`-closures for every `P ⊂ Π`, with a partial
equivalence `∼`", "and `I` a set of unary transactions over `S`, each `t ∈ I` over one participant `p`
and `S(Q')` for some `Q' ∋ p`."
Difference: none. -/
structure InputSpec (SF : LocalStates Ag S) (R I : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) : Prop where
  over : OverLS SF R
  equiv : PartialTransEquiv R r
  disj : ∀ P t, t ∈ R → ∀ t', t' ∈ R → ∀ x, x ∈ closure (SF.S P) t P →
    x ∈ closure (SF.S P) t' P → t = t'
  overI : OverLS SF I
  unary : ∀ t, t ∈ I → t.Unary

/-- Definition (Transactions-Based Protocol with Input): "The protocol over `R`, `S`, `∼` and input `I`
is `𝓕^I` with `𝓕^I(P) := (C(P), c₀(P), R(P)↑P ∪ I(P)↑P, ∼↑P)` for each `P ⊂ Π`".  With `I` empty it is
that of Definition (Transactions-Based Protocol).
Difference: "a transition of `I(P)↑P` is in no class" is of a transition that is not in `R(P)↑P`.
Decision 144. -/
def inputProtocol (SF : LocalStates Ag S) (R I : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (h : InputSpec SF R I r) : Protocol Ag S where
  sys := fun P => inputSys (SF.S P) (SF.init P) (restrictTo SF R P) (restrictTo SF I P)
    (relOn r (restrictTo SF R P)) h.equiv.relOn P
    (fun t ht t' ht' => h.disj P t ht.1 t' ht'.1)
  agentStates := SF.S
  multi := fun _ => ⟨rfl, rfl⟩
  mono := SF.mono

/-- The condition of Proposition (Obliviousness Condition with Input): "for every disjoint nonempty
`P, P' ⊂ Π`, no class whose transactions have participants spanning both `P` and `P'` is ever enabled
in any interleaving of correct runs of `𝓕^I(P)` and `𝓕^I(P')`."
Difference: reading.  Decision 144: the class of `t` in `R(P ∪ P')` has a transaction with a
participant in `P`, and one with a participant in `P'`. -/
def NoSpanningEnabled (SF : LocalStates Ag S) (R I : Set (MTrans Ag S))
    (r : MTrans Ag S → MTrans Ag S → Prop) (h : InputSpec SF R I r) : Prop :=
  ∀ P P' : Set Ag, P.Finite → P'.Finite → P.Nonempty → P'.Nonempty → Disjoint P P' →
    ∀ r₁ r₂ e, ((inputProtocol SF R I r h).sys P).IsRun r₁ →
      ((inputProtocol SF R I r h).sys P).Correct r₁ →
      ((inputProtocol SF R I r h).sys P').IsRun r₂ →
      ((inputProtocol SF R I r h).sys P').Correct r₂ → IsInterleaving P P' r₁ r₂ e →
      ∀ t, (∃ u, relOn r (restrictTo SF R (P ∪ P')) t u ∧ (u.parts ∩ P).Nonempty) →
        (∃ u, relOn r (restrictTo SF R (P ∪ P')) t u ∧ (u.parts ∩ P').Nonempty) →
        ∀ k ek, e k = some ek → ¬ ∃ t' s', r t t' ∧ t' ∈ restrictTo SF R (P ∪ P') ∧
          (ek, s') ∈ closure (SF.S (P ∪ P')) t' (P ∪ P')

/-- Proposition (Obliviousness Condition with Input): "A transactions-based protocol with input over a
contained set of transactions is oblivious provided that for every disjoint nonempty `P, P' ⊂ Π`, no
class whose transactions have participants spanning both `P` and `P'` is ever enabled in any
interleaving of correct runs of `𝓕^I(P)` and `𝓕^I(P')`."
Difference: reading.  Decision 144.  "Over a contained set" is of `R`. -/
theorem input_oblivious {SF : LocalStates Ag S} {R I : Set (MTrans Ag S)}
    {r : MTrans Ag S → MTrans Ag S → Prop} (h : InputSpec SF R I r) (hcont : Contained SF R)
    (hspan : NoSpanningEnabled SF R I r h) : (inputProtocol SF R I r h).Oblivious := by
  intro P P' hPf hP'f hPn hP'n hd r₁ r₂ e hr₁ hc₁ hr₂ hc₂ hint
  have hspan' := hspan P P' hPf hP'f hPn hP'n hd r₁ r₂ e hr₁ hc₁ hr₂ hc₂ hint
  obtain ⟨i, j, hby⟩ := hint
  have hnot : ∀ q, q ∈ P' → q ∉ P := fun q hq hqP => Set.disjoint_left.1 hd hqP hq
  have hout' : ∀ d, d ∈ ((inputProtocol SF R I r h).sys P').states → ∀ p, p ∉ P' → d p = default :=
    fun d hd' p hp => hd'.2 p hp
  have hsafe := interleaving_safe (TU := (inputProtocol SF R I r h).sys (P ∪ P')) hr₁ hc₁.1 hr₂ hc₂.1
    hby (G := fun c => c ∈ ((inputProtocol SF R I r h).sys P).states)
    (G' := fun d => d ∈ ((inputProtocol SF R I r h).sys P').states)
    (fun k c hc => hr₁.1.mem k c hc) (fun k d hd' => hr₂.1.mem k d hd') hout' (by funext p; simp [glue, inputProtocol, inputSys])
    (by
      rintro c c' d (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩) hd'
      · exact .inl ⟨t, restrictTo_mono SF R Set.subset_union_left ht, closure_glue_left hx hd'⟩
      · exact .inr ⟨t, restrictTo_mono SF I Set.subset_union_left ht, closure_glue_left hx hd'⟩)
    (by
      rintro c d d' hc (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
      · exact .inl ⟨t, restrictTo_mono SF R Set.subset_union_right ht, closure_glue_right hd hx hc⟩
      · exact .inr ⟨t, restrictTo_mono SF I Set.subset_union_right ht, closure_glue_right hd hx hc⟩)
  refine ⟨hsafe.1, hsafe.2, ?_⟩
  refine interleaving_live hc₁.2 hc₂.2 hby
    (G := fun c => c ∈ ((inputProtocol SF R I r h).sys P).states)
    (G' := fun d => d ∈ ((inputProtocol SF R I r h).sys P').states)
    (fun k c hc => hr₁.1.mem k c hc) (fun k d hd' => hr₂.1.mem k d hd') hout' ?_
  rintro x ⟨t, t₀, ⟨htt₀, htU, -⟩, hxt, -⟩
  have heq := h.equiv
  have hr : ∀ {u v}, r u v → u ∈ restrictTo SF R (P ∪ P') → v ∈ restrictTo SF R (P ∪ P') →
      relOn r (restrictTo SF R (P ∪ P')) u v := fun a b c => ⟨a, b, c⟩
  by_cases hsP : ∀ u, relOn r (restrictTo SF R (P ∪ P')) t u → u.parts ⊆ P
  · -- the class is of the side of `P`
    refine Or.inl ⟨fun y => ∃ u, u ∈ restrictTo SF R P ∧ r t u ∧ y ∈ closure (SF.S P) u P,
      ?_, ?_, ?_⟩
    · rintro y y' ⟨u, hu, htu, hy⟩ ⟨u', hu', htu', hy'⟩
      exact ⟨u, u', ⟨heq.trans _ _ _ (heq.symm _ _ htu) htu', hu, hu'⟩, hy, hy'⟩
    · rintro c d hc hd' ⟨s', v, v', ⟨hvv', hv, hv'⟩, hxv, hgv'⟩
      have hvt : v = t := h.disj _ v hv.1 t htU.1 x hxv hxt
      subst hvt
      have hparts : v'.parts ⊆ P := hsP v' (hr hvv' hv hv')
      have hsrc : ∀ q, q ∈ v'.parts → c q = v'.src q := by
        intro q hq
        have : glue P c d q = v'.src q := (hgv'.2.2.2.1 q hq).1
        rwa [show glue P c d q = c q from glue_mem (hparts hq)] at this
      have hv'P : v' ∈ restrictTo SF R P := hcont P v' hv'.1 hparts (by
        intro q hq
        rw [← hsrc q hq]
        exact hc.1 q (hparts hq))
      obtain ⟨c₁, hc₁'⟩ := exists_closure_of_src (mem_restrictTo hv'P).2 hparts hc hsrc
      exact ⟨(c, c₁), ⟨v', hv'P, hvv', hc₁'⟩, c₁, v', v', ⟨heq.trans _ _ _ (heq.symm _ _ hvv') hvv', hv'P, hv'P⟩, hc₁', hc₁'⟩
    · rintro y c c' d ⟨u, hu, htu, hy⟩ ⟨v, v', ⟨hvv', hv, hv'⟩, hyv, hcv'⟩ hd'
      have hvu : v = u := h.disj _ v hv.1 u hu.1 y hyv hy
      subst hvu
      exact ⟨t, v', ⟨heq.trans _ _ _ htu hvv', htU,
        restrictTo_mono SF R Set.subset_union_left hv'⟩, hxt, closure_glue_left hcv' hd'⟩
  · by_cases hsP' : ∀ u, relOn r (restrictTo SF R (P ∪ P')) t u → u.parts ⊆ P'
    · -- the class is of the side of `P'`
      refine Or.inr (Or.inl ⟨fun y => ∃ u, u ∈ restrictTo SF R P' ∧ r t u ∧
        y ∈ closure (SF.S P') u P', ?_, ?_, ?_⟩)
      · rintro y y' ⟨u, hu, htu, hy⟩ ⟨u', hu', htu', hy'⟩
        exact ⟨u, u', ⟨heq.trans _ _ _ (heq.symm _ _ htu) htu', hu, hu'⟩, hy, hy'⟩
      · rintro c d hc hd' ⟨s', v, v', ⟨hvv', hv, hv'⟩, hxv, hgv'⟩
        have hvt : v = t := h.disj _ v hv.1 t htU.1 x hxv hxt
        subst hvt
        have hparts : v'.parts ⊆ P' := hsP' v' (hr hvv' hv hv')
        have hsrc : ∀ q, q ∈ v'.parts → d q = v'.src q := by
          intro q hq
          have : glue P c d q = v'.src q := (hgv'.2.2.2.1 q hq).1
          rwa [show glue P c d q = d q from glue_not_mem (hnot q (hparts hq))] at this
        have hv'P : v' ∈ restrictTo SF R P' := hcont P' v' hv'.1 hparts (by
          intro q hq
          rw [← hsrc q hq]
          exact hd'.1 q (hparts hq))
        obtain ⟨d₁, hd₁⟩ := exists_closure_of_src (mem_restrictTo hv'P).2 hparts hd' hsrc
        exact ⟨(d, d₁), ⟨v', hv'P, hvv', hd₁⟩, d₁, v', v', ⟨heq.trans _ _ _ (heq.symm _ _ hvv') hvv', hv'P, hv'P⟩,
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
      push Not at hsP hsP'
      obtain ⟨u, hu, hun⟩ := hsP
      obtain ⟨u', hu', hun'⟩ := hsP'
      obtain ⟨q, hq, hqP⟩ := Set.not_subset.1 hun
      obtain ⟨q', hq', hqP'⟩ := Set.not_subset.1 hun'
      exact hspan' v ⟨u', hu', q', hq', ((mem_restrictTo hu'.2.2).1 hq').resolve_right hqP'⟩
        ⟨u, hu, q, hq, ((mem_restrictTo hu.2.2).1 hq).resolve_left hqP⟩ k ek hk
        ⟨v', s', hvv', hv', hev'⟩

theorem closureSet_restrictTo_empty (SF : LocalStates Ag S) (P : Set Ag) :
    closureSet (SF.S P) (restrictTo SF (∅ : Set (MTrans Ag S)) P) P = ∅ := by
  ext x
  exact ⟨fun ⟨_, ht, _⟩ => ht.1.elim, fun h => h.elim⟩

/-- Proposition (Obliviousness Condition): "A transactions-based protocol over a contained set of
transactions is oblivious provided that for every disjoint nonempty `P, P' ⊂ Π`, no class whose
transactions have participants spanning both `P` and `P'` is ever enabled in any interleaving of
correct runs of `𝓕(P)` and `𝓕(P')`."  The protocol over `R`, `S` and `∼` is that with the input `∅`:
its transitions are `R(P)↑P`, by `closureSet_restrictTo_empty`.
Difference: reading.  Decision 144. -/
theorem partial_oblivious {SF : LocalStates Ag S} {R : Set (MTrans Ag S)}
    {r : MTrans Ag S → MTrans Ag S → Prop} (h : InputSpec SF R ∅ r) (hcont : Contained SF R)
    (hspan : NoSpanningEnabled SF R ∅ r h) :
    (inputProtocol SF R ∅ r h).Oblivious ∧
      ∀ P, ((inputProtocol SF R ∅ r h).sys P).T = closureSet (SF.S P) (restrictTo SF R P) P :=
  ⟨input_oblivious h hcont hspan, fun P => by
    show closureSet (SF.S P) (restrictTo SF R P) P ∪
      closureSet (SF.S P) (restrictTo SF (∅ : Set (MTrans Ag S)) P) P = _
    rw [closureSet_restrictTo_empty, Set.union_empty]⟩

/-- Theorem (Transactions-Based Grassroots): "A transactions-based protocol with input that satisfies
the condition of Proposition (Obliviousness Condition with Input) and is interactive is grassroots."
Difference: that of `input_oblivious`. -/
theorem input_grassroots {SF : LocalStates Ag S} {R I : Set (MTrans Ag S)}
    {r : MTrans Ag S → MTrans Ag S → Prop} (h : InputSpec SF R I r) (hcont : Contained SF R)
    (hspan : NoSpanningEnabled SF R I r h) (hint : (inputProtocol SF R I r h).IsInteractive) :
    (inputProtocol SF R I r h).IsGrassroots :=
  ⟨input_oblivious h hcont hspan, hint⟩

end Grassroots.VMAT
