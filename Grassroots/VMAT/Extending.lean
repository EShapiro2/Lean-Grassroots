/-
Volition-Guarded Multiagent Atomic Transactions, Section 4: what the proofs of the two platforms
share.  A finite safe run extended by a transition; a volition-guarded transaction willed by its
guards and taken; an equivalence that identifies the transactions of one name; interactions of a
volitional transactions-based protocol.
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/platforms.tex and sections/appendix-proofs.tex.
-/
import Grassroots.VMAT.VolitionalProtocols

namespace Grassroots.VMAT

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)

/-! ## Finite sequences -/

section Seq
variable {β : Type}

theorem seqPrefix_trans {t u v : ℕ → Option β} (h : SeqPrefix t u) (h' : SeqPrefix u v) :
    SeqPrefix t v := by
  obtain ⟨n, hn, he⟩ := h
  obtain ⟨m, hm, he'⟩ := h'
  refine ⟨min n m, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k n with hlt | hge
    · rw [he k hlt]
      exact hm k (by omega)
    · exact hn k hge
  · intro k hk
    rw [he k (by omega), he' k (by omega)]

/-- A finite sequence with a first element has a last element. -/
theorem exists_last {u : ℕ → Option β} (h0 : u 0 ≠ none) (hf : SeqFinite u) :
    ∃ n c, u n = some c ∧ u (n + 1) = none := by
  classical
  obtain ⟨N, hN⟩ := hf
  have hex : ∃ n, u n = none := ⟨N, hN N le_rfl⟩
  have hpos : Nat.find hex ≠ 0 := fun h => h0 (h ▸ Nat.find_spec hex)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hne : u k ≠ none := Nat.find_min hex (by omega)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
  exact ⟨k, c, hc, by have := Nat.find_spec hex; rwa [hk] at this⟩

end Seq

/-! ## A finite safe run and one more transition -/

section Append
variable {σ : Type} (TS : TransSys σ)

theorem TransSys.append_step {u : ℕ → Option σ} (hrun : TS.IsRun u) (hsafe : TS.Safe u) {n : ℕ}
    {s s' : σ} (hn : u n = some s) (hend : u (n + 1) = none) (hT : (s, s') ∈ TS.T) :
    ∃ u', TS.IsRun u' ∧ TS.Safe u' ∧ SeqPrefix u u' ∧ u' n = some s ∧ u' (n + 1) = some s' ∧
      u' (n + 2) = none := by
  have hnone : ∀ m, n + 1 ≤ m → u m = none := fun m hm => hrun.1.closed.of_le hend hm
  refine ⟨fun m => if m = n + 1 then some s' else u m, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    by_cases h1 : m = n + 1
    · simp [h1] at hm
    · simp only [h1, ↓reduceIte] at hm
      have h2 : m + 1 ≠ n + 1 := by
        intro h
        have : m = n := by omega
        rw [this, hn] at hm
        exact absurd hm (by simp)
      simp only [h2, ↓reduceIte]
      exact hrun.1.closed m hm
  · simp only [show (0 : ℕ) ≠ n + 1 by omega, ↓reduceIte]
    exact hrun.1.nonempty
  · intro m c hc
    by_cases h1 : m = n + 1
    · simp only [h1, ↓reduceIte] at hc
      rw [← Option.some.inj hc]
      exact (TS.T_states _ hT).2
    · simp only [h1, ↓reduceIte] at hc
      exact hrun.1.mem m c hc
  · simp only [show (0 : ℕ) ≠ n + 1 by omega, ↓reduceIte]
    exact hrun.2
  · intro m a b ha hb
    by_cases h1 : m = n + 1
    · subst h1
      simp only [show n + 1 + 1 ≠ n + 1 by omega, ↓reduceIte] at hb
      rw [hnone _ (by omega)] at hb
      exact absurd hb (by simp)
    · simp only [h1, ↓reduceIte] at ha
      by_cases h2 : m + 1 = n + 1
      · have : m = n := by omega
        subst this
        simp only [↓reduceIte] at hb
        rw [hn] at ha
        rw [← Option.some.inj ha, ← Option.some.inj hb]
        exact hT
      · simp only [h2, ↓reduceIte] at hb
        exact hsafe m a b ha hb
  · refine ⟨n + 1, hnone, ?_⟩
    intro m hm
    simp only [show m ≠ n + 1 by omega, ↓reduceIte]
  · simp only [show n ≠ n + 1 by omega, ↓reduceIte]
    exact hn
  · simp only [↓reduceIte]
  · simp only [show n + 2 ≠ n + 1 by omega, ↓reduceIte]
    exact hnone _ (by omega)

end Append

/-! ## Interactive protocols -/

section Interactive
variable {Ag A : Type} [Inhabited A] (F : Protocol Ag A)

/-- A protocol is interactive if each finite safe run of `𝓕(Q)` with no interaction between `P`
and `P'` is a prefix of a finite safe run with one: "The result is a finite safe run … having `r̂`
as a prefix and containing an interaction between `P` and `P'`, and by Lemma (Extension) it is a
prefix of a correct run." -/
theorem Protocol.interactive_of_extend
    (H : ∀ Q P P' : Set Ag, Q.Finite → P ⊆ Q → P' ⊆ Q → P.Nonempty → P'.Nonempty → Disjoint P P' →
      ∀ u n c, (F.sys Q).IsRun u → (F.sys Q).Safe u → u n = some c → u (n + 1) = none →
        ¬ F.Interactive Q P P' u →
        ∃ u', (F.sys Q).IsRun u' ∧ (F.sys Q).Safe u' ∧ SeqFinite u' ∧ SeqPrefix u u' ∧
          F.Interactive Q P P' u') : F.IsInteractive := by
  intro Q P P' hQ hP hP' hPn hP'n hd u r hr hc hu hno
  obtain ⟨L, hnone, heq⟩ := hu
  -- the prefix, with the initial configuration if it is empty
  set u₁ : ℕ → Option (Ag → A) := fun m => if m < max L 1 then r m else none with hu₁
  have hrun₁ : (F.sys Q).IsRun u₁ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro m hm
      by_cases h1 : m + 1 < max L 1
      · have h2 : m < max L 1 := by omega
        simp only [hu₁, h2, ↓reduceIte] at hm
        simp only [hu₁, h1, ↓reduceIte]
        exact hr.1.closed m hm
      · simp only [hu₁, h1, ↓reduceIte]
    · simp only [hu₁, show 0 < max L 1 by omega, ↓reduceIte]
      exact hr.1.nonempty
    · intro m c hc'
      by_cases h1 : m < max L 1
      · simp only [hu₁, h1, ↓reduceIte] at hc'
        exact hr.1.mem m c hc'
      · simp only [hu₁, h1, ↓reduceIte] at hc'
        cases hc'
    · simp only [hu₁, show 0 < max L 1 by omega, ↓reduceIte]
      exact hr.2
  have hsafe₁ : (F.sys Q).Safe u₁ := by
    intro m a b ha hb
    by_cases h1 : m + 1 < max L 1
    · have h2 : m < max L 1 := by omega
      simp only [hu₁, h2, ↓reduceIte] at ha
      simp only [hu₁, h1, ↓reduceIte] at hb
      exact hc.1 m a b ha hb
    · simp only [hu₁, h1, ↓reduceIte] at hb
      cases hb
  have hfin₁ : SeqFinite u₁ := ⟨max L 1, fun m hm => by
    simp only [hu₁, show ¬ m < max L 1 by omega, ↓reduceIte]⟩
  have hpre₁ : SeqPrefix u u₁ := ⟨L, hnone, fun m hm => by
    simp only [hu₁, show m < max L 1 by omega, ↓reduceIte]
    exact heq m hm⟩
  have hno₁ : ¬ F.Interactive Q P P' u₁ := by
    rintro ⟨m, s, s', hs, hs', hint⟩
    apply hno
    have h1 : m + 1 < max L 1 := by
      by_contra h
      simp only [hu₁, h, ↓reduceIte] at hs'
      cases hs'
    have h2 : m < max L 1 := by omega
    simp only [hu₁, h2, ↓reduceIte] at hs
    simp only [hu₁, h1, ↓reduceIte] at hs'
    exact ⟨m, s, s', by rw [heq m (by omega)]; exact hs, by rw [heq (m + 1) (by omega)]; exact hs',
      hint⟩
  obtain ⟨n, c, hn, hend⟩ := exists_last hrun₁.1.nonempty hfin₁
  obtain ⟨u', hrun', hsafe', hfin', hpre', hint'⟩ :=
    H Q P P' hQ hP hP' hPn hP'n hd u₁ n c hrun₁ hsafe₁ hn hend hno₁
  obtain ⟨r₂, hr₂, hc₂, hpre₂⟩ := (F.sys Q).extension hrun' hsafe' hfin'
  refine ⟨r₂, hr₂, hc₂, seqPrefix_trans (seqPrefix_trans hpre₁ hpre') hpre₂, ?_⟩
  obtain ⟨m, s, s', hs, hs', hint⟩ := hint'
  obtain ⟨L', hnone', heq'⟩ := hpre₂
  have h1 : m + 1 < L' := by
    by_contra h
    rw [hnone' (m + 1) (by omega)] at hs'
    exact absurd hs' (by simp)
  exact ⟨m, s, s', by rw [← heq' m (by omega)]; exact hs, by rw [← heq' (m + 1) h1]; exact hs',
    hint⟩

end Interactive

/-! ## The equivalence that identifies the transactions of one name -/

section Labels
variable {Ag S L : Type} [Inhabited S]

/-- The least equivalence, on the machine transactions that have a name, that identifies the
transactions of one name. -/
def labelRel (lab : L → Set (MTrans Ag S)) (t t' : MTrans Ag S) : Prop :=
  (∃ ℓ, t ∈ lab ℓ) ∧ (∃ ℓ, t' ∈ lab ℓ) ∧
    Relation.EqvGen (fun a b => ∃ ℓ, a ∈ lab ℓ ∧ b ∈ lab ℓ) t t'

theorem labelRel_of_label {lab : L → Set (MTrans Ag S)} {ℓ : L} {t t' : MTrans Ag S}
    (ht : t ∈ lab ℓ) (ht' : t' ∈ lab ℓ) : labelRel lab t t' :=
  ⟨⟨ℓ, ht⟩, ⟨ℓ, ht'⟩, Relation.EqvGen.rel _ _ ⟨ℓ, ht, ht'⟩⟩

theorem labelRel_equiv [Countable L] (lab : L → Set (MTrans Ag S)) (M : Set (MTrans Ag S))
    (hM : ∀ t, t ∈ M ↔ ∃ ℓ, t ∈ lab ℓ)
    (hparts : ∀ ℓ t t', t ∈ lab ℓ → t' ∈ lab ℓ → t.parts = t'.parts) :
    TransEquiv M (labelRel lab) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t t' ⟨h1, h2, -⟩
    exact ⟨(hM t).2 h1, (hM t').2 h2⟩
  · intro t ht
    exact ⟨(hM t).1 ht, (hM t).1 ht, Relation.EqvGen.refl _⟩
  · rintro t t' ⟨h1, h2, h3⟩
    exact ⟨h2, h1, Relation.EqvGen.symm _ _ h3⟩
  · rintro t t' t'' ⟨h1, -, h3⟩ ⟨-, h2', h3'⟩
    exact ⟨h1, h2', Relation.EqvGen.trans _ _ _ h3 h3'⟩
  · rintro t t' ⟨-, -, h3⟩
    induction h3 with
    | rel a b h =>
      obtain ⟨ℓ, ha, hb⟩ := h
      exact hparts ℓ a b ha hb
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · refine (Set.countable_range
      (fun ℓ : L => {t' : MTrans Ag S | ∃ t, t ∈ lab ℓ ∧ labelRel lab t t'})).mono ?_
    rintro K ⟨t, ht, rfl⟩
    obtain ⟨ℓ, hℓ⟩ := (hM t).1 ht
    refine ⟨ℓ, ?_⟩
    ext t'
    constructor
    · rintro ⟨t₀, ht₀, h1, h2, h3⟩
      exact ⟨⟨ℓ, hℓ⟩, h2,
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨ℓ, hℓ, ht₀⟩) h3⟩
    · intro h
      exact ⟨t, hℓ, h⟩

end Labels

/-! ## Volitional transactions-based protocols -/

section Protocol
variable {Ag S : Type} [Inhabited S] {SF : LocalStates Ag S} {R : VSpec Ag S}
  {r : MTrans Ag S → MTrans Ag S → Prop}

/-- "In both platforms every transaction is guarded, so the condition of Definition (Volitional
Multiagent Transition System) on the closures of unguarded transactions holds." -/
theorem vpSpec_of_guarded (hite : R.ite = ∅) (hguard : ∀ g, g ∈ R.vg → g.guard.Nonempty)
    (he : TransEquiv R.TR r) : VPSpec SF R r := by
  have hno : ∀ P i, i ∉ (R.restrictTo SF P).ite := by
    rintro P i ⟨hi, -⟩
    rw [hite] at hi
    exact hi
  refine ⟨fun P => ⟨SF.init P, ?_, ?_, ?_, VSpec.restrictTo_TR_sub, he, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro g ⟨-, P', -, h2, h3⟩ p hp
    exact ⟨SF.mono _ _ h2 (h3 p hp).1, SF.mono _ _ h2 (h3 p hp).2⟩
  · intro i hi
    exact (hno P i hi).elim
  · intro i hi
    exact (hno P i hi).elim
  · rintro g ⟨-, P', h1, h2, -⟩
    exact h1.trans h2
  · intro i hi
    exact (hno P i hi).elim
  · intro i hi
    exact (hno P i hi).elim
  · intro i hi
    exact (hno P i hi).elim
  · rintro u t u' t' (⟨g, hg, hun, -, -⟩ | ⟨i, hi, -⟩)
    · obtain ⟨q, hq⟩ := hguard g hg.1
      rw [hun] at hq
      exact hq.elim
    · exact (hno P i hi).elim

/-- An agent that does not participate has its machine state unchanged. -/
theorem VolMachTrans.mach_eq_of_not_part {P : Set Ag} {St : Set S} {M : Set (MTrans Ag S)}
    {g : VGTrans Ag S} {c c' : AConfig Ag S} (h : VolMachTrans P St M r g c c') {z : Ag}
    (hz : z ∉ g.trans.parts) : (c z).2 = (c' z).2 := by
  by_cases hP : z ∈ P
  · exact h.others z hP hz
  · rw [h.src.outside z hP, h.tgt.outside z hP]

/-- An agent that does not participate has its agent state unchanged. -/
theorem VolMachTrans.eq_of_not_part {P : Set Ag} {St : Set S} {M N : Set (MTrans Ag S)}
    (he : TransEquiv M r) (hsub : N ⊆ M) {g : VGTrans Ag S} {c c' : AConfig Ag S}
    (h : VolMachTrans P St N r g c c') {z : Ag} (hz : z ∉ g.trans.parts) : c z = c' z := by
  by_cases hP : z ∈ P
  · refine Prod.ext ?_ (h.others z hP hz)
    rw [h.vol z hP]
    symm
    apply Set.sdiff_singleton_eq_self
    intro hK
    obtain ⟨t, ht, hzt, hcls⟩ := h.src.vol z hP hK
    have := he.rel_of_cls_eq (hsub ht) hcls
    exact hz (by rw [he.parts _ _ this]; exact hzt)
  · rw [h.src.outside z hP, h.tgt.outside z hP]

variable (h : VPSpec SF R r)

/-- An interaction between `x` and `y` is a volitional machine transaction of a transaction in
which both participate: "the first interaction … changes the state of an agent in each group". -/
theorem interaction_vmt {Q : Set Ag} {x y : Ag} {s s' : AConfig Ag S}
    (hI : (vProtocol SF R r h).Interaction Q x y (s, s')) :
    (∃ g, g ∈ (R.restrictTo SF Q).vg ∧
      VolMachTrans Q (SF.S Q) (R.restrictTo SF Q).TR r g s s' ∧ x ∈ g.trans.parts ∧
      y ∈ g.trans.parts) ∨ ∃ i, i ∈ R.ite := by
  obtain ⟨hT, hx, hy, hxy, hsx, hsy, -⟩ := hI
  rcases hT with ⟨p, hvc⟩ | ⟨t, ⟨g, hg, -, hm⟩ | ⟨i, hi, -⟩⟩
  · by_cases hxp : x = p
    · exact absurd (hvc.others y (fun hyp => hxy (hxp.trans hyp.symm))) hsy
    · exact absurd (hvc.others x hxp) hsx
  · refine Or.inl ⟨g, hg, hm, ?_, ?_⟩
    · by_contra hn
      exact hsx (hm.eq_of_not_part (h.valid Q).equiv VSpec.restrictTo_TR_sub hn)
    · by_contra hn
      exact hsy (hm.eq_of_not_part (h.valid Q).equiv VSpec.restrictTo_TR_sub hn)
  · exact Or.inr ⟨i, hi.1⟩

/-- A transition of `𝓕(Q)` that changes the machine states of `x` and `y`, and takes `x` to a
machine state outside `S({x})`, is an interaction between `x` and `y`. -/
theorem interaction_of {Q : Set Ag} {x y : Ag} {s s' : AConfig Ag S}
    (hT : (s, s') ∈ ((vProtocol SF R r h).sys Q).T) (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y)
    (hsx : (s x).2 ≠ (s' x).2) (hsy : (s y).2 ≠ (s' y).2) (hout : (s' x).2 ∉ SF.S {x}) :
    (vProtocol SF R r h).Interaction Q x y (s, s') := by
  refine ⟨hT, hx, hy, hxy, fun he => hsx (congrArg Prod.snd he), fun he => hsy (congrArg Prod.snd he), Or.inl ?_⟩
  intro hT'
  have hst := (((vProtocol SF R r h).sys {x}).T_states _ hT').2
  have := (hst.1 x rfl).2
  simp only [restrict, Set.mem_singleton_iff, ↓reduceIte] at this
  exact hout this

open Classical in
/-- A finite safe run of `𝓕(Q)` and an agent `q` that participates in a transaction of `R(Q)`:
the run with the volition change of `q` that adds the class, if `q` does not will it. -/
theorem will_one {Q : Set Ag} {g : VGTrans Ag S} (hg : g ∈ (R.restrictTo SF Q).vg) {q : Ag}
    (hq : q ∈ g.trans.parts) {u : ℕ → Option (AConfig Ag S)}
    (hrun : ((vProtocol SF R r h).sys Q).IsRun u) (hsafe : ((vProtocol SF R r h).sys Q).Safe u)
    {n : ℕ} {c : AConfig Ag S} (hn : u n = some c) (hend : u (n + 1) = none) :
    ∃ u' n' c', ((vProtocol SF R r h).sys Q).IsRun u' ∧ ((vProtocol SF R r h).sys Q).Safe u' ∧
      SeqPrefix u u' ∧ u' n' = some c' ∧ u' (n' + 1) = none ∧ mach c' = mach c ∧
      (∀ x, (c x).1 ⊆ (c' x).1) ∧ cls r g.trans ∈ (c' q).1 := by
  by_cases hw : cls r g.trans ∈ (c q).1
  · exact ⟨u, n, c, hrun, hsafe, ⟨n + 1, fun m hm => hrun.1.closed.of_le hend hm, fun _ _ => rfl⟩,
      hn, hend, rfl, fun _ => subset_rfl, hw⟩
  · have hc := vmSys_agentConfig (h.valid Q) hrun hsafe n c hn
    have hqQ : q ∈ Q := (h.valid Q).a g hg hq
    set c' : AConfig Ag S :=
      fun x => if x = q then (insert (cls r g.trans) (c x).1, (c x).2) else c x with hc'
    have hvc : VolitionChange Q (SF.S Q) (R.restrictTo SF Q).TR r q c c' := by
      refine ⟨hc, ⟨?_, ?_, ?_⟩, hqQ, ?_, ?_, ?_⟩
      · intro x hx
        have : x ≠ q := fun he => hx (he ▸ hqQ)
        simp only [hc', this, ↓reduceIte]
        exact hc.outside x hx
      · intro x hx
        by_cases hxq : x = q
        · simp only [hc', hxq, ↓reduceIte]
          intro K hK
          rcases hK with rfl | hK
          · exact ⟨g.trans, ⟨g, hg, rfl⟩, hq, rfl⟩
          · exact hc.vol q hqQ hK
        · simp only [hc', hxq, ↓reduceIte]
          exact hc.vol x hx
      · intro x hx
        by_cases hxq : x = q
        · simp only [hc', hxq, ↓reduceIte]
          exact hc.mach q hqQ
        · simp only [hc', hxq, ↓reduceIte]
          exact hc.mach x hx
      · intro he
        apply hw
        rw [he]
        simp [hc']
      · simp [hc']
      · intro x hx
        simp [hc', hx]
    obtain ⟨u', hrun', hsafe', hpre', -, h1, h2⟩ :=
      ((vProtocol SF R r h).sys Q).append_step hrun hsafe hn hend (Or.inl ⟨q, hvc⟩)
    refine ⟨u', n + 1, c', hrun', hsafe', hpre', h1, h2, ?_, ?_, ?_⟩
    · funext x
      by_cases hxq : x = q
      · simp [mach, hc', hxq]
      · simp [mach, hc', hxq]
    · intro x
      by_cases hxq : x = q
      · simp only [hc', hxq, ↓reduceIte]
        exact Set.subset_insert _ _
      · simp only [hc', hxq, ↓reduceIte]
        exact subset_rfl
    · simp [hc']

/-- A finite safe run of `𝓕(Q)` whose last configuration has a transaction of `R(Q)`
machine-enabled: the run, then the volition changes of the guards that do not will the class, then
the transaction.  "Extend `r̂` by a volition change of `p` adding `[befriend(p,q)]`, one of `q`
adding it, and the befriend." -/
theorem will_and_take {Q : Set Ag} {g : VGTrans Ag S} (hg : g ∈ (R.restrictTo SF Q).vg)
    {u : ℕ → Option (AConfig Ag S)}
    (hrun : ((vProtocol SF R r h).sys Q).IsRun u) (hsafe : ((vProtocol SF R r h).sys Q).Safe u)
    {n : ℕ} {c : AConfig Ag S} (hn : u n = some c) (hend : u (n + 1) = none)
    (hen : g.MachineEnabled c) :
    ∃ u' n' c₂ c₃, ((vProtocol SF R r h).sys Q).IsRun u' ∧ ((vProtocol SF R r h).sys Q).Safe u' ∧
      SeqPrefix u u' ∧ u' n' = some c₂ ∧ u' (n' + 1) = some c₃ ∧ u' (n' + 2) = none ∧
      mach c₂ = mach c ∧ VolMachTrans Q (SF.S Q) (R.restrictTo SF Q).TR r g c₂ c₃ := by
  classical
  -- the guards will the class, one after the other
  have key : ∀ G : Finset Ag, (∀ q, q ∈ G → q ∈ g.trans.parts) →
      ∃ u' n' c', ((vProtocol SF R r h).sys Q).IsRun u' ∧ ((vProtocol SF R r h).sys Q).Safe u' ∧
        SeqPrefix u u' ∧ u' n' = some c' ∧ u' (n' + 1) = none ∧ mach c' = mach c ∧
        ∀ q, q ∈ G → cls r g.trans ∈ (c' q).1 := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨u, n, c, hrun, hsafe,
        ⟨n + 1, fun m hm => hrun.1.closed.of_le hend hm, fun _ _ => rfl⟩, hn, hend, rfl,
        fun q hq => absurd hq (by simp)⟩
    | insert a G _ ih =>
      intro hG
      obtain ⟨u₁, n₁, c₁, hrun₁, hsafe₁, hpre₁, hn₁, hend₁, hm₁, hw₁⟩ :=
        ih (fun q hq => hG q (Finset.mem_insert_of_mem hq))
      obtain ⟨u₂, n₂, c₂, hrun₂, hsafe₂, hpre₂, hn₂, hend₂, hm₂, hsub₂, hw₂⟩ :=
        will_one h hg (hG a (Finset.mem_insert_self a G)) hrun₁ hsafe₁ hn₁ hend₁
      refine ⟨u₂, n₂, c₂, hrun₂, hsafe₂, seqPrefix_trans hpre₁ hpre₂, hn₂, hend₂, hm₂.trans hm₁, ?_⟩
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hw₂
      · exact hsub₂ q (hw₁ q hq)
  have hfin : g.guard.Finite := g.trans.finite.subset g.guard_sub
  obtain ⟨u₁, n₁, c₁, hrun₁, hsafe₁, hpre₁, hn₁, hend₁, hm₁, hw₁⟩ :=
    key hfin.toFinset (fun q hq => g.guard_sub (hfin.mem_toFinset.1 hq))
  have hc₁ := vmSys_agentConfig (h.valid Q) hrun₁ hsafe₁ n₁ c₁ hn₁
  have hen₁ : g.Enabled r c₁ := by
    refine ⟨fun p hp => ?_, fun q hq => hw₁ q (hfin.mem_toFinset.2 hq)⟩
    have := congrFun hm₁ p
    simp only [mach] at this
    rw [this]
    exact hen p hp
  obtain ⟨c₃, hvm⟩ := hen₁.exists_target (h.valid Q) hc₁ hg
  obtain ⟨u₂, hrun₂, hsafe₂, hpre₂, h1, h2, h3⟩ :=
    ((vProtocol SF R r h).sys Q).append_step hrun₁ hsafe₁ hn₁ hend₁
      (Or.inr ⟨g.trans, Or.inl ⟨g, hg, rfl, hvm⟩⟩)
  exact ⟨u₂, n₁, c₁, c₃, hrun₂, hsafe₂, seqPrefix_trans hpre₁ hpre₂, h1, h2, h3, hm₁, hvm⟩

end Protocol

end Grassroots.VMAT
