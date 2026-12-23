/-
Grassroots Contracts: The Digital Sphere, Section 3: Lemma (Projection).
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.
-/
import Grassroots.Digital.Appoint

namespace Grassroots.Digital

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

namespace Sphere
variable {X : Sphere TS Ag} {W : World TS Ag} {𝒢 : Set (Contract TS)}

/-! ## The map `μ` on volitions -/

theorem Valid.appointVol_inj (hX : X.Valid W 𝒢) {p q : Ag} (hp : p ∈ X.P) (hq : q ∈ X.P)
    (persq : W.person q) (h : X.appointVol p = X.appointVol q) : p = q := by
  have h1 : p ∈ (X.appointVol q).parts := by rw [← h]; exact Or.inl rfl
  rcases h1 with h1 | h1
  · exact h1
  · exact absurd h1.symm (hX.h_ne hq persq hp)

theorem undVol_inj {p q : Ag} (h : X.undVol p = X.undVol q) : p = q := by
  have h1 : p ∈ (X.undVol q).parts := by rw [← h]; exact rfl
  exact h1

/-- "The map `μ` carries the volition of the Appoint of `p` … to the volition of the implied
undertaking of Identity that corresponds to it." -/
theorem Valid.mu_appointVol (hX : X.Valid W 𝒢) {p : Ag} (hp : p ∈ X.P) (pers : W.person p) :
    X.mu W (X.appointVol p) = X.undVol p := by
  unfold mu
  split_ifs with h
  · obtain ⟨hq, persq, e⟩ := Classical.choose_spec h
    rw [← hX.appointVol_inj hp hq persq e]
  · exact absurd ⟨p, hp, pers, rfl⟩ h

/-- `μ` carries a volition with participants in `P` to itself. -/
theorem Valid.mu_of_parts (hX : X.Valid W 𝒢) {i : Volition Ag} (h : i.parts ⊆ X.P) :
    X.mu W i = i := by
  unfold mu
  split_ifs with h'
  · exfalso
    obtain ⟨hq, persq, e⟩ := Classical.choose_spec h'
    have hsub : (X.appointVol (Classical.choose h')).parts ⊆ X.P := e ▸ h
    exact hX.h_not_mem hq persq (hsub (Or.inr rfl))
  · rfl

/-- "An act with that volition has the one participant `p`, who guards it, so by C4 of the
Calculus it is that implied undertaking." -/
theorem Valid.identity_of_volition (hX : X.Valid W 𝒢) {b : Act TS Ag} (hb : b.IsAct W 𝒢) {p : Ag}
    (h : b.volition W = X.undVol p) : X.IsIdentityUndertaking b := by
  have hparts : b.participants W = {p} := congrArg Volition.parts h
  have hhead : (⟨false, p, undertakeAtom X.ident.text⟩ : GLit Ag) ∈ b.head W := by
    have : (⟨false, p, undertakeAtom X.ident.text⟩ : GLit Ag) ∈ (b.volition W).head := by
      rw [h]; exact rfl
    exact this
  obtain ⟨l0, hl0, e⟩ := Act.mem_head.1 hhead
  simp only [Act.headLit, undertakeAtom, Lit.mk.injEq, Atom.mk.injEq] at e
  obtain ⟨hneg, hag, hpred, hargs⟩ := e
  have hform := Contract.ImpIn.form hX.wf hb.mem hb.impIn
  have hguard : ∀ y ∈ b.imp.guards, y = l0.agent := by
    intro y hy
    have hy' := hform.2.1 y hy
    have h1 : W.agentOf (b.val y) ∈ b.participants W := ⟨y, hy', rfl⟩
    rw [hparts] at h1
    exact Act.agent_inj hform hb.wellTyped hb.proper hy' (Or.inl ⟨l0, hl0, rfl⟩)
      (h1.trans hag.symm)
  rcases hb.impIn with himp | ⟨n, hn, himp⟩
  · have hc : b.contract = X.ident := by
      rw [himp] at hl0
      simp only [Contract.impliedUndertaking, List.mem_singleton] at hl0
      subst hl0
      apply hX.wf.s1 _ hb.mem _ hX.ident_mem
      simpa [Contract.undLit, undertakeAtom, textTm] using hargs
    exact ⟨hc, by rw [himp, hc]⟩
  · exfalso
    rw [himp] at hl0
    rcases Contract.mem_withUndertakings_head.1 hl0 with hin | ⟨x', hx', -, T, -, rfl⟩
    · obtain ⟨-, hng, hne⟩ := ((hX.wf.wf _ hb.mem).c4 n hn l0 hin hneg).2 hpred
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      have := hguard y (by rw [himp]; exact hy)
      exact hng (this ▸ hy)
    · obtain ⟨hne, -, hng, -⟩ := hx'
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      have this : y = x' := hguard y (by rw [himp]; exact hy)
      exact hng (this ▸ hy)

/-! ## The acts of `𝒢^D` over `P^h` and the acts that correspond to them -/

namespace DAct
variable (hX : X.Valid W 𝒢) {g : Act TS Ag} (hg : X.DAct W 𝒢 g)
include hX hg

/-- The act that corresponds to an act of `𝒢^D` over `P^h` is an act of `𝒢`. -/
theorem bar_isAct : (X.bar g).IsAct W 𝒢 := by
  rcases hg with ⟨p, hp, pers, ha⟩ | ⟨ha, -, -⟩
  · exact ha.bar_isAct hX
  · rw [bar_old hX ha]; exact ha

/-- "So it carries the volition of each act of `𝒢^D` over `P^h` to the volition of the act that
corresponds to it." -/
theorem bar_volition : (X.bar g).volition W = X.mu W (g.volition W) := by
  rcases hg with ⟨p, hp, pers, ha⟩ | ⟨ha, hao, -⟩
  · rw [ha.bar_volition, ha.volition, hX.mu_appointVol hp pers]
  · rw [bar_old hX ha, hX.mu_of_parts hao.1]

/-- The volition of the act that corresponds is "a volition over `P`". -/
theorem bar_over : ((X.bar g).volition W).Over X.P := by
  rcases hg with ⟨p, hp, pers, ha⟩ | ⟨ha, hao, -⟩
  · rw [ha.bar_volition]
    constructor
    · rintro q hq
      rw [show q = p from hq]
      exact hp
    · intro l hl t ht q hq
      rw [show l = ⟨false, p, undertakeAtom X.ident.text⟩ from hl] at ht
      simp only [undertakeAtom, List.mem_singleton] at ht
      subst ht
      simp [textTm] at hq
  · rw [bar_old hX ha]; exact hao

theorem bar_parts : (X.bar g).participants W ⊆ X.P := (bar_over hX hg).1

/-- "The act `ḡ` has the guards of `g`." -/
theorem bar_guards : (X.bar g).guards W = g.guards W := by
  rcases hg with ⟨p, hp, pers, ha⟩ | ⟨ha, -, -⟩
  · rw [ha.bar_guards]
    ext q
    exact ha.mem_guards.symm
  · rw [bar_old hX ha]

/-- A person among the participants of an act of `𝒢^D` over `P^h` is a participant of the act
that corresponds to it. -/
theorem person_part {q : Ag} (hq : q ∈ g.participants W) (persq : W.person q) :
    q ∈ (X.bar g).participants W := by
  rcases hg with ⟨p, hp, pers, ha⟩ | ⟨ha, -, -⟩
  · rw [ha.bar_participants]
    rcases ha.mem_participants.1 hq with e | e
    · exact e
    · rw [e] at persq
      exact absurd persq (hX.h_not_person hp pers)
  · rw [bar_old hX ha]; exact hq

/-- Lemma (Projection) (2): "The act `g` is ready in `c` if and only if D1 holds of it in `c` and
`ḡ` is ready in `α(c)`." -/
theorem dready_iff {c : Config Ag} :
    X.DReady W 𝒢 c g ↔ X.D1 W c g ∧ Ready W 𝒢 (X.read W c) (X.bar g) := by
  rcases hg with ⟨p, hp, pers, ha⟩ | ⟨ha, hao, -⟩
  · exact ha.dready_iff_bar hX hp pers
  · rw [bar_old hX ha]
    exact dready_iff_old hX ha hao.1

/-- Lemma (Projection) (2): "`α(c ⊙ g) = α(c) ⊕ h̄`." -/
theorem read_dproduce {c : Config Ag} :
    X.read W (X.dproduce W c g) = produce (X.read W c) ((X.bar g).head W) := by
  rcases hg with ⟨p, hp, pers, ha⟩ | ⟨ha, hao, -⟩
  · exact ha.read_dproduce hX hp pers
  · rw [bar_old hX ha]
    exact read_dproduce_old hX ha hao.1

end DAct

/-- "On the heads `μ` is one-to-one. … So `μ` is one-to-one on the volitions that Will is
of." -/
theorem Valid.mu_inj (hX : X.Valid W 𝒢) {a b : Act TS Ag} (ha : X.DAct W 𝒢 a)
    (hb : X.DAct W 𝒢 b) (h : X.mu W (a.volition W) = X.mu W (b.volition W)) :
    a.volition W = b.volition W := by
  rcases ha with ⟨p, hp, pers, ha⟩ | ⟨ha, hao, hai⟩ <;>
    rcases hb with ⟨q, hq, persq, hb⟩ | ⟨hb, hbo, hbi⟩
  · rw [ha.volition, hb.volition, hX.mu_appointVol hp pers, hX.mu_appointVol hq persq] at h
    rw [ha.volition, hb.volition, undVol_inj h]
  · rw [ha.volition, hX.mu_appointVol hp pers, hX.mu_of_parts hbo.1] at h
    exact absurd (hX.identity_of_volition hb h.symm) hbi
  · rw [hb.volition, hX.mu_appointVol hq persq, hX.mu_of_parts hao.1] at h
    exact absurd (hX.identity_of_volition ha h) hai
  · rw [hX.mu_of_parts hao.1, hX.mu_of_parts hbo.1] at h
    exact h

/-! ## The invariants of a run of `𝒢^D` over `P^h` -/

variable (X W) in
/-- Lemma (Projection) (1), of a configuration. -/
def Inv1 (c : Config Ag) : Prop :=
  ∀ p ∈ X.P, W.person p →
    (X.Represented c p ↔ undertakeAtom X.ident.text ∈ X.read W c p) ∧
    (¬ X.Represented c p → X.read W c p = ∅)

variable (X W 𝒢) in
/-- Each willed pair is of a person of `P` and of the volition of an act of `𝒢^D` over `P^h`,
and the further premise of Will holds of it. -/
def Inv2 (s : State Ag) : Prop :=
  ∀ x ∈ s.wills, x.1 ∈ X.P ∧ W.person x.1 ∧ (∃ a, X.DAct W 𝒢 a ∧ a.volition W = x.2) ∧
    (X.Represented s.conf x.1 ∨ ∃ a, X.DAct W 𝒢 a ∧ a.volition W = x.2 ∧ X.Appoints W a x.1)

theorem read_empty : X.read W (fun _ => ∅) = fun _ => ∅ := by
  funext q
  unfold read
  split_ifs <;> simp

/-- A person among the participants of an act of `𝒢^D` over `P^h` is of `P`. -/
theorem DAct.person_mem (hX : X.Valid W 𝒢) {g : Act TS Ag} (hg : X.DAct W 𝒢 g) {q : Ag}
    (hq : q ∈ g.participants W) (persq : W.person q) : q ∈ X.P :=
  DAct.bar_parts hX hg (DAct.person_part hX hg hq persq)

theorem DStep.inv (hX : X.Valid W 𝒢) {s s' : State Ag} {l : Label TS Ag}
    (h : X.DStep W 𝒢 s l s') (h1 : X.Inv1 W s.conf) (h2 : X.Inv2 W 𝒢 s) :
    X.Inv1 W s'.conf ∧ X.Inv2 W 𝒢 s' := by
  cases h with
  | will hv hp pers hn prem =>
    refine ⟨h1, ?_⟩
    rintro x (rfl | hx)
    · obtain ⟨a, ha, rfl⟩ := hv
      exact ⟨DAct.person_mem hX ha hp pers, pers, ⟨a, ha, rfl⟩, prem⟩
    · exact h2 x hx
  | unwill hm => exact ⟨h1, fun x hx => h2 x hx.1⟩
  | @act s a hm =>
    rcases hm.isAct with ⟨p, hp, pers, ha⟩ | ⟨ha, hao, hai⟩
    · -- the Appoint of `p`
      have hrep : ∀ q ∈ X.P, (X.Represented (X.dproduce W s.conf a) q ↔
          X.Represented s.conf q ∨ q = p) := fun q hq => ha.represented_dproduce hX hp pers hq
      constructor
      · intro q hq persq
        show (X.Represented (X.dproduce W s.conf a) q ↔
          undertakeAtom X.ident.text ∈ X.read W (X.dproduce W s.conf a) q) ∧
          (¬ X.Represented (X.dproduce W s.conf a) q → X.read W (X.dproduce W s.conf a) q = ∅)
        rw [ha.read_dproduce hX hp pers, ha.bar_head]
        by_cases hqp : q = p
        · have hr : X.Represented (X.dproduce W s.conf a) q := (hrep q hq).2 (Or.inr hqp)
          have hu : undertakeAtom X.ident.text ∈
              produce (X.read W s.conf) [⟨false, p, undertakeAtom X.ident.text⟩] q :=
            mem_produce_single.2 (Or.inr ⟨hqp, rfl⟩)
          exact ⟨⟨fun _ => hu, fun _ => hr⟩, fun h => absurd hr h⟩
        · have he : produce (X.read W s.conf) [⟨false, p, undertakeAtom X.ident.text⟩] q =
              X.read W s.conf q := by
            apply produce_of_not_agent
            intro l hl
            rw [List.mem_singleton] at hl
            subst hl
            exact Ne.symm hqp
          have hr : X.Represented (X.dproduce W s.conf a) q ↔ X.Represented s.conf q :=
            (hrep q hq).trans ⟨fun h => h.resolve_right hqp, Or.inl⟩
          rw [he, hr]
          exact h1 q hq persq
      · intro x hx
        obtain ⟨hxP, hxp, hxv, hxr⟩ := h2 x hx.1
        refine ⟨hxP, hxp, hxv, ?_⟩
        rcases hxr with hxr | hxr
        · exact Or.inl ((hrep x.1 hxP).2 (Or.inl hxr))
        · exact Or.inr hxr
    · -- an act of Digital `G`
      have hparts : a.participants W ⊆ X.P := hao.1
      have hc : ∀ q ∈ X.P, W.person q → X.dproduce W s.conf a q = s.conf q :=
        fun q hq persq => dproduce_person_old hX ha hparts hq persq
      have hr : ∀ q ∈ X.P, W.person q →
          (X.Represented (X.dproduce W s.conf a) q ↔ X.Represented s.conf q) := by
        intro q hq persq
        unfold Represented
        rw [hc q hq persq]
      constructor
      · intro q hq persq
        show (X.Represented (X.dproduce W s.conf a) q ↔
          undertakeAtom X.ident.text ∈ X.read W (X.dproduce W s.conf a) q) ∧
          (¬ X.Represented (X.dproduce W s.conf a) q → X.read W (X.dproduce W s.conf a) q = ∅)
        rw [read_dproduce_old hX ha hparts, hr q hq persq]
        by_cases hqa : q ∈ a.participants W
        · have hrq : X.Represented s.conf q :=
            (d1_iff_old hX ha).1 hm.ready.d1 q hqa persq
          have hu : undertakeAtom X.ident.text ∈ produce (X.read W s.conf) (a.head W) q :=
            Or.inl ⟨(h1 q hq persq).1.1 hrq, fun hneg => no_neg_undertake hX ha hneg rfl rfl⟩
          exact ⟨⟨fun _ => hu, fun _ => hrq⟩, fun h => absurd hrq h⟩
        · rw [produce_of_not_participant hqa]
          exact h1 q hq persq
      · intro x hx
        obtain ⟨hxP, hxp, hxv, hxr⟩ := h2 x hx.1
        refine ⟨hxP, hxp, hxv, ?_⟩
        rcases hxr with hxr | hxr
        · exact Or.inl ((hr x.1 hxP hxp).2 hxr)
        · exact Or.inr hxr

theorem DRun.inv (hX : X.Valid W 𝒢) (r : X.DRun W 𝒢) (n : ℕ) :
    X.Inv1 W (r.state n).conf ∧ X.Inv2 W 𝒢 (r.state n) := by
  induction n with
  | zero =>
    rw [r.init]
    constructor
    · intro p hp pers
      have he : X.read W (State.initial : State Ag).conf p = ∅ := by
        show X.read W (fun _ => ∅) p = ∅
        rw [read_empty]
      rw [he]
      exact ⟨⟨fun h => absurd h (Set.notMem_empty _), fun h => absurd h (Set.notMem_empty _)⟩,
        fun _ => rfl⟩
    · intro x hx
      exact absurd hx (Set.notMem_empty x)
  | succ n ih =>
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih
    | some l => exact (r.step n l hl).inv hX ih.1 ih.2

/-! ## Lemma (Projection) -/

/-- Lemma (Projection) (1).  "Let `c` be a configuration of a run of `𝒢^D` over `P^h`, `T` the
canonical text of Digital Identity. …  A person `p` of `P` is represented in `c` if and only if
`undertake(T) ∈ c̃_p`, and `c̃_p` is empty otherwise." -/
theorem projection_represented (hX : X.Valid W 𝒢) (r : X.DRun W 𝒢) (n : ℕ) {p : Ag}
    (hp : p ∈ X.P) (pers : W.person p) :
    (X.Represented (r.state n).conf p ↔
      undertakeAtom X.ident.text ∈ X.read W (r.state n).conf p) ∧
    (¬ X.Represented (r.state n).conf p → X.read W (r.state n).conf p = ∅) :=
  (r.inv hX n).1 p hp pers

/-- Lemma (Projection) (2).  "Let `c` be a configuration of a run of `𝒢^D` over `P^h`, … `g` an
act of `𝒢^D` over `P^h`, and `ḡ` the act that corresponds to it, with head `h̄`. …  The act `g`
is ready in `c` if and only if D1 holds of it in `c` and `ḡ` is ready in `α(c)`, and then
`α(c ⊙ g) = α(c) ⊕ h̄`." -/
theorem projection_ready (hX : X.Valid W 𝒢) (r : X.DRun W 𝒢) (n : ℕ) {g : Act TS Ag}
    (hg : X.DAct W 𝒢 g) :
    (X.DReady W 𝒢 (r.state n).conf g ↔
      X.D1 W (r.state n).conf g ∧ Ready W 𝒢 (X.read W (r.state n).conf) (X.bar g)) ∧
    (X.DReady W 𝒢 (r.state n).conf g →
      X.read W (X.dproduce W (r.state n).conf g) =
        produce (X.read W (r.state n).conf) ((X.bar g).head W)) :=
  ⟨DAct.dready_iff hX hg, fun _ => DAct.read_dproduce hX hg⟩

end Sphere

end Grassroots.Digital
