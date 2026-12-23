/-
Grassroots Contracts: The Digital Sphere, Section 3: Theorem (Digital realisation).
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.
-/
import Grassroots.Digital.Projection

namespace Grassroots.Digital

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

namespace Sphere
variable {X : Sphere TS Ag} {W : World TS Ag} {𝒢 : Set (Contract TS)}

/-! ## The projection of a transition -/

/-- A willed volition that `μ` carries where it carries the volition of an act of `𝒢^D` over
`P^h` is that volition. -/
theorem Inv2.inj (hX : X.Valid W 𝒢) {s : State Ag} (h2 : X.Inv2 W 𝒢 s) {x : Ag × Volition Ag}
    (hx : x ∈ s.wills) {a : Act TS Ag} (ha : X.DAct W 𝒢 a)
    (h : X.mu W x.2 = X.mu W (a.volition W)) : x.2 = a.volition W := by
  obtain ⟨b, hb, e⟩ := (h2 x hx).2.2.1
  rw [← e] at h ⊢
  exact hX.mu_inj hb ha h

theorem projState_initial : X.projState W (State.initial : State Ag) = State.initial := by
  apply State.ext
  · show X.read W (fun _ => ∅) = fun _ => ∅
    exact read_empty
  · show _ '' (∅ : Set (Ag × Volition Ag)) = ∅
    exact Set.image_empty _

/-- "So a transition by Will or Unwill of a volition `i` projects to the transition by the same
rule of `μ(i)`.  A transition that takes an act `g` … projects to the transition by Act that
takes `ḡ`." -/
theorem DStep.proj (hX : X.Valid W 𝒢) {s s' : State Ag} {l : Label TS Ag}
    (h : X.DStep W 𝒢 s l s') (h2 : X.Inv2 W 𝒢 s) :
    Step W 𝒢 X.P (X.projState W s) (X.projLabel W l) (X.projState W s') := by
  cases h with
  | @will c w p i hv hp pers hn prem =>
    obtain ⟨a, ha, rfl⟩ := hv
    have e : X.projState W ⟨c, insert (p, a.volition W) w⟩ =
        ⟨X.read W c, insert (p, X.mu W (a.volition W))
          ((fun x : Ag × Volition Ag => (x.1, X.mu W x.2)) '' w)⟩ := by
      simp only [projState, Set.image_insert_eq]
    rw [e]
    have hvol : (X.bar a).volition W = X.mu W (a.volition W) := DAct.bar_volition hX ha
    refine Step.will ⟨X.bar a, DAct.bar_isAct hX ha, hvol⟩ ?_ ?_ pers ?_
    · rw [← hvol]; exact DAct.bar_over hX ha
    · rw [← hvol]; exact DAct.person_part hX ha hp pers
    · rintro ⟨x, hx, ex⟩
      have e1 : x.1 = p := congrArg Prod.fst ex
      have e2 : x.2 = a.volition W := Inv2.inj hX h2 hx ha (congrArg Prod.snd ex)
      have : x = (p, a.volition W) := Prod.ext e1 e2
      rw [this] at hx
      exact hn hx
  | @unwill c w p i hm =>
    obtain ⟨a, ha, e0⟩ := (h2 (p, i) hm).2.2.1
    have e : X.projState W ⟨c, w \ {(p, i)}⟩ =
        ⟨X.read W c, ((fun x : Ag × Volition Ag => (x.1, X.mu W x.2)) '' w) \
          {(p, X.mu W i)}⟩ := by
      apply State.ext
      · rfl
      · ext y
        constructor
        · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, fun heq => hne ?_⟩
          have e1 : x.1 = p := congrArg Prod.fst heq
          have e2 : x.2 = a.volition W :=
            Inv2.inj hX h2 hx ha (by rw [e0]; exact congrArg Prod.snd heq)
          exact Prod.ext e1 (e2.trans e0)
        · rintro ⟨⟨x, hx, rfl⟩, hne⟩
          refine ⟨x, ⟨hx, fun heq => hne ?_⟩, rfl⟩
          rw [show x = (p, i) from heq]
          rfl
    rw [e]
    exact Step.unwill ⟨(p, i), hm, rfl⟩
  | @act s a hm =>
    have ha := hm.isAct
    have hvol : (X.bar a).volition W = X.mu W (a.volition W) := DAct.bar_volition hX ha
    have hmay : MayBeTaken W 𝒢 X.P (X.projState W s) (X.bar a) := by
      refine ⟨DAct.bar_isAct hX ha, DAct.bar_parts hX ha,
        ((DAct.dready_iff hX ha).1 hm.ready).2, ?_⟩
      intro q hq
      rw [DAct.bar_guards hX ha] at hq
      exact ⟨(q, a.volition W), hm.willed q hq, by rw [hvol]⟩
    have e : X.projState W ⟨X.dproduce W s.conf a, {x ∈ s.wills | x.2 ≠ a.volition W}⟩ =
        ⟨produce (X.projState W s).conf ((X.bar a).head W),
          {x ∈ (X.projState W s).wills | x.2 ≠ (X.bar a).volition W}⟩ := by
      apply State.ext
      · exact DAct.read_dproduce hX ha
      · ext y
        constructor
        · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, fun heq => hne ?_⟩
          exact Inv2.inj hX h2 hx ha (Eq.trans heq hvol)
        · rintro ⟨⟨x, hx, rfl⟩, hne⟩
          refine ⟨x, ⟨hx, fun heq => hne ?_⟩, rfl⟩
          show X.mu W x.2 = (X.bar a).volition W
          rw [heq, hvol]
    rw [e]
    exact Step.act hmay

/-! ## The projection of a run -/

/-- "The projection of such a run is the sequence of the states `(α(c), μ(W))` of its states
`(c, W)`, each act taken as the act that corresponds to it."  Theorem (Digital realisation):
"The projection of a run of `𝒢^D` over `P^h` is a run of `𝒢` over `P`." -/
noncomputable def DRun.projection (hX : X.Valid W 𝒢) (r : X.DRun W 𝒢) : Run W 𝒢 X.P where
  state n := X.projState W (r.state n)
  label n := (r.label n).map (X.projLabel W)
  init := by
    show X.projState W (r.state 0) = State.initial
    rw [r.init]
    exact projState_initial
  step := by
    intro n l hl
    cases hr : r.label n with
    | none => rw [hr] at hl; cases hl
    | some l0 =>
      rw [hr] at hl
      cases hl
      exact (r.step n l0 hr).proj hX (r.inv hX n).2
  stop := by
    intro n hl
    have hn : r.label n = none := by
      cases hr : r.label n with
      | none => rfl
      | some l0 => rw [hr] at hl; cases hl
    obtain ⟨h1, h2⟩ := r.stop n hn
    exact ⟨by rw [h1], by rw [h2]; rfl⟩

/-- An act that may be taken in a state of the projection corresponds to an act of `𝒢^D` over
`P^h` that may be taken in the state of the run.  "Let `i` be the volition that `μ` carries to
`j`, … and `g` the act that corresponds to `ḡ`, whose volition is `i`. …  So D1 holds of `g` in
`c`, and `g` is ready in `c` by Lemma (Projection), with `i ∈ W_q` for each guard `q` of it." -/
theorem DRun.lift (hX : X.Valid W 𝒢) (r : X.DRun W 𝒢) (m : ℕ) {b : Act TS Ag}
    (hb : MayBeTaken W 𝒢 X.P ((r.projection hX).state m) b) :
    ∃ g, X.DAct W 𝒢 g ∧ X.mu W (g.volition W) = b.volition W ∧
      X.DMayBeTaken W 𝒢 (r.state m) g := by
  obtain ⟨inv1, inv2⟩ := r.inv hX m
  have hready : Ready W 𝒢 (X.read W (r.state m).conf) b := hb.ready
  have hwilled : ∀ q ∈ b.guards W, ∃ x ∈ (r.state m).wills, x.1 = q ∧
      X.mu W x.2 = b.volition W := by
    intro q hq
    obtain ⟨x, hx, ex⟩ := hb.willed q hq
    exact ⟨x, hx, congrArg Prod.fst ex, congrArg Prod.snd ex⟩
  by_cases hid : X.IsIdentityUndertaking b
  · -- `b` is the implied undertaking of Identity with `p` for `x`, and `g` the Appoint of `p`
    obtain ⟨hc, himp⟩ := hid
    have hform := Contract.ImpIn.form hX.wf hb.isAct.mem hb.isAct.impIn
    have hxa : Contract.undertaker ∈ b.imp.agents := by
      rw [himp]
      exact Or.inl ⟨_, List.mem_singleton_self _, rfl⟩
    have hv := Act.val_agent hform hb.isAct.wellTyped hxa
    generalize W.agentOf (b.val Contract.undertaker) = p at hv
    have hbp : b.participants W = {p} := undertaking_participants himp hv
    have hbg : b.guards W = {p} := undertaking_guards himp hv
    have hbh : b.head W = [⟨false, p, undertakeAtom X.ident.text⟩] := undertaking_head himp hv
    have hpP : p ∈ X.P := hb.parts (by rw [hbp]; exact rfl)
    obtain ⟨x, hx, ex1, ex2⟩ := hwilled p (by rw [hbg]; exact rfl)
    have pers : W.person p := ex1 ▸ (inv2 x hx).2.1
    have hvb : b.volition W = X.undVol p := by
      apply Volition.ext
      · exact hbp
      · ext l
        show l ∈ b.head W ↔ _
        rw [hbh, List.mem_singleton]
        exact Iff.rfl
    let g : Act TS Ag := ⟨X.proxyContract, X.appointIn,
      fun y => if y = proxyVar then Tm.leaf (X.h p) else b.val y⟩
    have hg : X.IsAppointOf W g p := by
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · show (if Contract.undertaker = proxyVar then Tm.leaf (X.h p)
          else b.val Contract.undertaker) = Tm.leaf p
        rw [hv]
        simp [proxyVar_ne.symm]
      · show (if proxyVar = proxyVar then Tm.leaf (X.h p) else b.val proxyVar) = Tm.leaf (X.h p)
        simp
      · intro y
        show W.hasType (if y = proxyVar then Tm.leaf (X.h p) else b.val y) TS.agent
        split_ifs
        · exact (W.over_iff _ TS.agent_over _).2 ⟨_, rfl⟩
        · have := hb.isAct.wellTyped y
          rw [himp] at this
          exact this
    have hgD : X.DAct W 𝒢 g := Or.inl ⟨p, hpP, pers, hg⟩
    have hmu : X.mu W (g.volition W) = b.volition W := by
      rw [hg.volition, hX.mu_appointVol hpP pers, hvb]
    refine ⟨g, hgD, hmu, hgD, ?_, ?_⟩
    · have hnot : undertakeAtom X.ident.text ∉ X.read W (r.state m).conf p :=
        (hready.changes ⟨false, p, undertakeAtom X.ident.text⟩
          (by rw [hbh]; exact List.mem_singleton_self _)).1 rfl
      exact (hg.dready_iff hX hpP pers).2 ⟨fun hrep => hnot ((inv1 p hpP pers).1.1 hrep), hnot⟩
    · intro q hq
      rw [hg.mem_guards.1 hq]
      have e2 : x.2 = g.volition W := Inv2.inj hX inv2 hx hgD (ex2.trans hmu.symm)
      have : x = (p, g.volition W) := Prod.ext ex1 e2
      rw [← this]
      exact hx
  · -- `b` is an act of Digital `G`, and `g` is `b`
    have hrec : ∀ q ∈ X.P, ∀ x, Records (X.read W (r.state m).conf q) x → x ∈ X.P :=
      records hX.wf (r.projection hX) X.P m
        (fun k _ a ha => Or.inl ((r.projection hX).mayBeTaken ha).parts)
    have hover : (b.volition W).Over X.P := by
      refine ⟨hb.parts, ?_⟩
      intro l hl t ht q hq
      have hl' : l ∈ b.head W := hl
      cases hneg : l.neg with
      | false =>
        exact Act.head_agents hX.wf hb.isAct hready.body hb.parts hrec l hl' hneg t ht q hq
      | true =>
        exact hrec l.agent (hb.parts (Act.head_agent_mem hl')) q
          ⟨l.atom, (hready.changes l hl').2 hneg, t, ht, hq⟩
    have hgD : X.DAct W 𝒢 b := Or.inr ⟨hb.isAct, hover, hid⟩
    have hmu : X.mu W (b.volition W) = b.volition W := hX.mu_of_parts hb.parts
    have hw : ∀ q ∈ b.guards W, (q, b.volition W) ∈ (r.state m).wills := by
      intro q hq
      obtain ⟨x, hx, ex1, ex2⟩ := hwilled q hq
      have e2 : x.2 = b.volition W := Inv2.inj hX inv2 hx hgD (ex2.trans hmu.symm)
      have : x = (q, b.volition W) := Prod.ext ex1 e2
      rw [← this]
      exact hx
    refine ⟨b, hgD, hmu, hgD, ?_, hw⟩
    refine (dready_iff_old hX hb.isAct hb.parts).2 ⟨(d1_iff_old hX hb.isAct).2 ?_, hready⟩
    intro q hq persq
    rcases hready.r2 q hq with hu | hu
    · -- "In the first case `r` is represented in `c`, by Lemma (Projection)."
      by_contra hnr
      have he := (inv1 q (hb.parts hq) persq).2 hnr
      have hu' : undertakeAtom b.contract.text ∈ X.read W (r.state m).conf q := hu
      rw [he] at hu'
      exact hu'
    · -- "In the second, `ḡ` does not create `r`, by R3, so by R4 `r` guards it."
      have hnc : q ∉ b.created W := fun hc => (hready.r3 q hc).1 persq
      have hg : q ∈ b.guards W := by
        by_contra hng
        exact ((hready.r4 q _ hu _ hb.isAct.mem rfl).2 hng hnc).1 persq
      rcases (inv2 _ (hw q hg)).2.2.2 with hrep | ⟨a, ha, hav, happ⟩
      · exact hrep
      · exfalso
        rcases ha with ⟨p', hp', pers', ha⟩ | ⟨ha, -, -⟩
        · have : X.h p' ∈ b.participants W := by
            have hav' : a.volition W = b.volition W := hav
            show X.h p' ∈ (b.volition W).parts
            rw [← hav', ha.volition]
            exact Or.inr rfl
          exact hX.h_not_mem hp' pers' (hb.parts this)
        · exact not_appoints hX ha q happ

/-! ## Theorem (Digital realisation) -/

theorem DStep.mayBeTaken {s s' : State Ag} {a : Act TS Ag} (h : X.DStep W 𝒢 s (.act a) s') :
    X.DMayBeTaken W 𝒢 s a := by
  cases h with
  | act h => exact h

/-- Theorem (Digital realisation): "The projection of a correct run is correct." -/
theorem DRun.projection_correct (hX : X.Valid W 𝒢) (r : X.DRun W 𝒢) (hr : r.Correct) :
    (r.projection hX).Correct := by
  rintro ⟨j, n, hen, hno⟩
  apply hr
  obtain ⟨b0, hb0, hm0⟩ := hen n (Nat.le_refl n)
  obtain ⟨g0, hg0, hmu0, -⟩ := r.lift hX n hm0
  refine ⟨g0.volition W, n, ?_, ?_⟩
  · intro m hm
    obtain ⟨b, hbj, hbm⟩ := hen m hm
    obtain ⟨g, hg, hmu, hgm⟩ := r.lift hX m hbm
    have : g.volition W = g0.volition W :=
      hX.mu_inj hg hg0 (by rw [hmu, hmu0, hbj, hb0])
    exact ⟨g, this, hgm⟩
  · intro m hm a ha hva
    have haD : X.DAct W 𝒢 a := (r.step m _ ha).mayBeTaken.isAct
    have htakes : (r.projection hX).Takes m (X.bar a) := by
      show (r.label m).map (X.projLabel W) = some (.act (X.bar a))
      rw [ha]
      rfl
    apply hno m hm (X.bar a) htakes
    rw [DAct.bar_volition hX haD, hva, hmu0, hb0]

/-- Theorem (Digital realisation).  "The projection of a run of `𝒢^D` over `P^h` is a run of `𝒢`
over `P`, and the projection of a correct run is correct." -/
theorem digital_realisation (hX : X.Valid W 𝒢) (r : X.DRun W 𝒢) :
    ∃ r' : Run W 𝒢 X.P, (∀ n, r'.state n = X.projState W (r.state n)) ∧
      (∀ n, r'.label n = (r.label n).map (X.projLabel W)) ∧ (r.Correct → r'.Correct) :=
  ⟨r.projection hX, fun _ => rfl, fun _ => rfl, r.projection_correct hX⟩

end Sphere

end Grassroots.Digital
