/-
Grassroots Contracts Calculus, Section 5 and Appendix A: interleavings, and item 1 of Theorem
(Grassroots).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Records

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}
  {P P' : Set Ag}

/-! ## Acts depend on the local states of their participants -/

theorem trueAt_congr {S : Sig} {c d : Config Ag} {p : Ag} (h : c p = d p)
    (s : Atom (Tm (Option Ag))) : TrueAt W S c p s ↔ TrueAt W S d p s := by
  simp only [TrueAt, model, h]

theorem produce_congr {c d : Config Ag} {h : List (GLit Ag)} {p : Ag} (e : c p = d p) :
    produce c h p = produce d h p := by
  simp only [produce, e]

/-- "An act … may be taken according to the local states" of its participants. -/
theorem Ready.congr {c d : Config Ag} {a : Act TS Ag} (hcd : ∀ p ∈ a.participants W, c p = d p)
    (h : Ready W 𝒢 c a) : Ready W 𝒢 d a := by
  have hu : ∀ p ∈ a.participants W, ∀ T, Undertaken c p T → Undertaken d p T := by
    intro p hp T hT
    show undertakeAtom T ∈ d p
    rw [← hcd p hp]; exact hT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨b, hb, rfl⟩ := Act.mem_body.1 hl
    have hp : (a.bodyLit W b).agent ∈ a.participants W := ⟨b.agent, Or.inr ⟨b, hb, rfl⟩, rfl⟩
    have := h.body _ hl
    rw [trueAt_congr (hcd _ hp)] at this
    exact this
  · intro l hl
    have := h.changes l hl
    simp only [Changes, hcd _ (Act.head_agent_mem hl)] at this
    exact this
  · intro p hp
    rcases h.r2 p hp with h1 | h1
    · exact Or.inl (hu p hp _ h1)
    · exact Or.inr h1
  · intro p hp
    have := h.r3 p hp
    exact ⟨this.1, by rw [← hcd p (Act.created_subset hp)]; exact this.2⟩
  · intro p T hpT K hK hT
    have hp : p ∈ a.participants W := Act.head_agent_mem hpT
    obtain ⟨h1, h2⟩ := h.r4 p T hpT K hK hT
    refine ⟨fun T' hT' => ?_, fun hg hc => ?_⟩
    · rcases h1 T' hT' with h3 | h3
      · exact Or.inl (hu p hp _ h3)
      · exact Or.inr h3
    · exact ⟨(h2 hg hc).1, hu p hp _ (h2 hg hc).2⟩

/-! ## A state over `P` and a state over `P'` together -/

/-- "A state of `𝒢` over `P` and a state of `𝒢` over `P'` together are a state of `𝒢` over
`P ∪ P'`." -/
def State.join (s t : State Ag) : State Ag :=
  ⟨fun p => s.conf p ∪ t.conf p, s.wills ∪ t.wills⟩

theorem State.join_comm (s t : State Ag) : s.join t = t.join s := by
  simp only [State.join, Set.union_comm]

section
variable (hdisj : ∀ p, p ∈ P → p ∉ P')
include hdisj

theorem State.join_conf_left {s t : State Ag} (ht : t.IsOver W 𝒢 P') {p : Ag} (hp : p ∈ P) :
    (s.join t).conf p = s.conf p := by
  show s.conf p ∪ t.conf p = s.conf p
  rw [ht.outside p (hdisj p hp), Set.union_empty]

/-- An act that may be taken in a state over `P` may be taken with a state over `P'` added. -/
theorem MayBeTaken.join_left {s t : State Ag} {a : Act TS Ag} (h : MayBeTaken W 𝒢 P s a)
    (ht : t.IsOver W 𝒢 P') : MayBeTaken W 𝒢 (P ∪ P') (s.join t) a :=
  ⟨h.isAct, fun _ hp => Or.inl (h.parts hp),
    h.ready.congr (fun _ hp => (State.join_conf_left hdisj ht (h.parts hp)).symm),
    fun q hq => Or.inl (h.willed q hq)⟩

/-- An act with its participants in `P` that may be taken in the two states together may be taken
in the state over `P`. -/
theorem MayBeTaken.of_join_left {s t : State Ag} {a : Act TS Ag}
    (hS : ContractSet.WellFormed 𝒢)
    (h : MayBeTaken W 𝒢 (P ∪ P') (s.join t) a) (hparts : a.participants W ⊆ P)
    (ht : t.IsOver W 𝒢 P') : MayBeTaken W 𝒢 P s a := by
  refine ⟨h.isAct, hparts,
    h.ready.congr (fun p hp => State.join_conf_left hdisj ht (hparts hp)), ?_⟩
  intro q hq
  rcases h.willed q hq with h1 | h1
  · exact h1
  · have hq' := hparts (Act.guards_subset (Contract.ImpIn.form hS h.isAct.mem h.isAct.impIn) hq)
    exact absurd (ht.wills _ h1).1 (hdisj q hq')

/-- A transition over `P` is a transition over `P ∪ P'`, with a state over `P'` added. -/
theorem Step.join_left {s s' t : State Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s')
    (hs : s.IsOver W 𝒢 P) (ht : t.IsOver W 𝒢 P') :
    Step W 𝒢 (P ∪ P') (s.join t) l (s'.join t) := by
  cases h with
  | @will c w p i hv ho hp hpers hn =>
    have e : (State.join ⟨c, insert (p, i) w⟩ t) =
        ⟨(State.join ⟨c, w⟩ t).conf, insert (p, i) (State.join ⟨c, w⟩ t).wills⟩ := by
      simp only [State.join, Set.insert_union]
    rw [e]
    refine Step.will hv ⟨fun x hx => Or.inl (ho.1 hx), fun l hl t' ht' q hq =>
      Or.inl (ho.2 l hl t' ht' q hq)⟩ hp hpers ?_
    rintro (h1 | h1)
    · exact hn h1
    · exact hdisj p (ho.1 hp) (ht.wills _ h1).1
  | @unwill c w p i hm =>
    have hnt : (p, i) ∉ t.wills := fun h1 => hdisj p (hs.wills _ hm).1 (ht.wills _ h1).1
    have e : (State.join ⟨c, w \ {(p, i)}⟩ t) =
        ⟨(State.join ⟨c, w⟩ t).conf, (State.join ⟨c, w⟩ t).wills \ {(p, i)}⟩ := by
      simp only [State.join]
      congr 1
      ext x
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · exact ⟨Or.inl h1, h2⟩
        · exact ⟨Or.inr h1, fun h2 => hnt (h2 ▸ h1)⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr h1
    rw [e]
    exact Step.unwill (Or.inl hm)
  | @act s a hm =>
    have hm' := hm.join_left hdisj ht
    have e : (State.join ⟨produce s.conf (a.head W), {x ∈ s.wills | x.2 ≠ a.volition W}⟩ t) =
        ⟨produce (s.join t).conf (a.head W),
          {x ∈ (s.join t).wills | x.2 ≠ a.volition W}⟩ := by
      simp only [State.join]
      congr 1
      · funext p
        by_cases hp : p ∈ a.participants W
        · have h1 : t.conf p = ∅ := ht.outside p (hdisj p (hm.parts hp))
          rw [h1, Set.union_empty]
          exact produce_congr (by rw [h1, Set.union_empty])
        · rw [produce_of_not_participant hp, produce_of_not_participant hp]
      · ext x
        constructor
        · rintro (⟨h1, h2⟩ | h1)
          · exact ⟨Or.inl h1, h2⟩
          · refine ⟨Or.inr h1, fun h2 => ?_⟩
            have h3 := (ht.wills _ h1).2.2.2.2
            rw [h2] at h3
            exact hdisj _ (hm.parts h3) (ht.wills _ h1).1
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h1
    rw [e]
    exact Step.act hm'

end

/-! ## Interleavings -/

/-- An interleaving of a run `r` over `P` and a run `r'` over `P'`: "a sequence from the initial
state of `𝒢` over `P ∪ P'` whose transitions are those of `r` and of `r'`, each in its order".
Before its transition `m` it has the first `f m` transitions of `r` and the first `f' m` of
`r'`; `side m` is the run of its transition `m`, and `none` once both have ended.  It has each
transition of `r` and of `r'`. -/
structure Interleaving (r : Run W 𝒢 P) (r' : Run W 𝒢 P') where
  f : ℕ → ℕ
  f' : ℕ → ℕ
  side : ℕ → Option Bool
  f_zero : f 0 = 0
  f'_zero : f' 0 = 0
  left : ∀ m, side m = some false → r.label (f m) ≠ none ∧ f (m + 1) = f m + 1 ∧ f' (m + 1) = f' m
  right : ∀ m, side m = some true →
    r'.label (f' m) ≠ none ∧ f' (m + 1) = f' m + 1 ∧ f (m + 1) = f m
  stop : ∀ m, side m = none →
    r.label (f m) = none ∧ r'.label (f' m) = none ∧ f (m + 1) = f m ∧ f' (m + 1) = f' m
  fair : ∀ k, r.label k ≠ none → ∃ m, k < f m
  fair' : ∀ k, r'.label k ≠ none → ∃ m, k < f' m

namespace Interleaving
variable {r : Run W 𝒢 P} {r' : Run W 𝒢 P'} (I : Interleaving r r')

/-- The states of the interleaving. -/
def state (m : ℕ) : State Ag := (r.state (I.f m)).join (r'.state (I.f' m))

/-- The labels of the interleaving. -/
def label (m : ℕ) : Option (Label TS Ag) :=
  match I.side m with
  | some false => r.label (I.f m)
  | some true => r'.label (I.f' m)
  | none => none

/-- The interleaving is a run of `𝒢` over `P ∪ P'`. -/
def run (hS : ContractSet.WellFormed 𝒢) (hdisj : ∀ p, p ∈ P → p ∉ P') : Run W 𝒢 (P ∪ P') where
  state := I.state
  label := I.label
  init := by
    show (r.state (I.f 0)).join (r'.state (I.f' 0)) = State.initial
    rw [I.f_zero, I.f'_zero, r.init, r'.init]
    simp [State.join, State.initial]
  step := by
    intro m l hl
    unfold Interleaving.label at hl
    cases hside : I.side m with
    | none => rw [hside] at hl; cases hl
    | some b =>
      rw [hside] at hl
      cases b with
      | false =>
        obtain ⟨-, h1, h2⟩ := I.left m hside
        show Step W 𝒢 (P ∪ P') ((r.state (I.f m)).join (r'.state (I.f' m))) l
          ((r.state (I.f (m + 1))).join (r'.state (I.f' (m + 1))))
        rw [h1, h2]
        exact (r.step _ l hl).join_left hdisj (r.isOver hS _) (r'.isOver hS _)
      | true =>
        obtain ⟨-, h1, h2⟩ := I.right m hside
        show Step W 𝒢 (P ∪ P') ((r.state (I.f m)).join (r'.state (I.f' m))) l
          ((r.state (I.f (m + 1))).join (r'.state (I.f' (m + 1))))
        rw [h1, h2, State.join_comm, State.join_comm (r.state (I.f m)), Set.union_comm]
        exact (r'.step _ l hl).join_left (fun p hp hp' => hdisj p hp' hp) (r'.isOver hS _)
          (r.isOver hS _)
  stop := by
    intro m hl
    unfold Interleaving.label at hl
    cases hside : I.side m with
    | some b =>
      rw [hside] at hl
      cases b with
      | false => exact absurd hl (I.left m hside).1
      | true => exact absurd hl (I.right m hside).1
    | none =>
      obtain ⟨h1, h2, h3, h4⟩ := I.stop m hside
      refine ⟨?_, ?_⟩
      · show (r.state (I.f (m + 1))).join (r'.state (I.f' (m + 1))) = _
        rw [h3, h4]; rfl
      · unfold Interleaving.label
        cases hside' : I.side (m + 1) with
        | none => rfl
        | some b =>
          cases b with
          | false => exact absurd (h3 ▸ h1) (I.left (m + 1) hside').1
          | true => exact absurd (h4 ▸ h2) (I.right (m + 1) hside').1

theorem f_step (m : ℕ) : I.f m ≤ I.f (m + 1) ∧ I.f (m + 1) ≤ I.f m + 1 := by
  cases hside : I.side m with
  | none => have := (I.stop m hside).2.2.1; omega
  | some b =>
    cases b with
    | false => have := (I.left m hside).2.1; omega
    | true => have := (I.right m hside).2.2; omega

theorem f'_step (m : ℕ) : I.f' m ≤ I.f' (m + 1) ∧ I.f' (m + 1) ≤ I.f' m + 1 := by
  cases hside : I.side m with
  | none => have := (I.stop m hside).2.2.2; omega
  | some b =>
    cases b with
    | false => have := (I.left m hside).2.2; omega
    | true => have := (I.right m hside).2.1; omega

theorem label_of_f_advance {m : ℕ} (h : I.f (m + 1) = I.f m + 1) : I.label m = r.label (I.f m) := by
  unfold Interleaving.label
  cases hside : I.side m with
  | none => have := (I.stop m hside).2.2.1; omega
  | some b =>
    cases b with
    | false => rfl
    | true => have := (I.right m hside).2.2; omega

theorem label_of_f'_advance {m : ℕ} (h : I.f' (m + 1) = I.f' m + 1) :
    I.label m = r'.label (I.f' m) := by
  unfold Interleaving.label
  cases hside : I.side m with
  | none => have := (I.stop m hside).2.2.2; omega
  | some b =>
    cases b with
    | false => have := (I.left m hside).2.2; omega
    | true => rfl

end Interleaving

/-! ## The transitions of one run in a sequence -/

theorem Run.after_stop {P : Set Ag} (r : Run W 𝒢 P) {j : ℕ} (h : r.label j = none) :
    ∀ k, j ≤ k → r.state k = r.state j ∧ r.label k = none := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨rfl, h⟩
  | succ k _ ih =>
    obtain ⟨h1, h2⟩ := r.stop k ih.2
    exact ⟨h1.trans ih.1, h2⟩

/-- A sequence that has the transitions of a run `r`, in their order, among its own: if a
volition is enabled in each state of `r` along a suffix of the sequence, and the sequence takes
no act with it there, then `r` is not correct. -/
theorem not_correct_of_sequence {P : Set Ag} (r : Run W 𝒢 P) (f : ℕ → ℕ)
    (label : ℕ → Option (Label TS Ag))
    (hstep : ∀ m, f m ≤ f (m + 1) ∧ f (m + 1) ≤ f m + 1)
    (hadv : ∀ m, f (m + 1) = f m + 1 → label m = r.label (f m))
    (hfair : ∀ k, r.label k ≠ none → ∃ m, k < f m)
    {i : Volition Ag} {n : ℕ} (hen : ∀ m, n ≤ m → Enabled W 𝒢 P (r.state (f m)) i)
    (hno : ∀ m, n ≤ m → ∀ a, label m = some (.act a) → a.volition W ≠ i) : ¬ r.Correct := by
  have hmono : ∀ m m', m ≤ m' → f m ≤ f m' := by
    intro m m' h
    induction m', h using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ m' _ ih => exact Nat.le_trans ih (hstep m').1
  -- the place of the transition `k` of `r` in the sequence
  have hfind : ∀ m1 k, n ≤ m1 → f n ≤ k → k < f m1 →
      ∃ m, n ≤ m ∧ f m = k ∧ f (m + 1) = k + 1 := by
    intro m1 k h1
    induction m1, h1 using Nat.le_induction with
    | base => intro h2 h3; omega
    | succ m1 hm1 ih =>
      intro h2 h3
      by_cases h4 : k < f m1
      · exact ih h2 h4
      · have := hstep m1
        exact ⟨m1, hm1, by omega, by omega⟩
  -- a bounded part of the sequence is constant from some place on
  have hconst : ∀ d n0, n ≤ n0 → (∀ m, n0 ≤ m → f m ≤ f n0 + d) →
      ∃ m0, n0 ≤ m0 ∧ ∀ m, m0 ≤ m → f m = f m0 := by
    intro d
    induction d with
    | zero =>
      intro n0 _ hb
      exact ⟨n0, Nat.le_refl _, fun m hm => Nat.le_antisymm (hb m hm) (hmono _ _ hm)⟩
    | succ d ih =>
      intro n0 hn0 hb
      by_cases hall : ∀ m, n0 ≤ m → f m = f n0
      · exact ⟨n0, Nat.le_refl _, hall⟩
      · push Not at hall
        obtain ⟨m1, hm1, hne⟩ := hall
        have hgt : f n0 < f m1 := Nat.lt_of_le_of_ne (hmono _ _ hm1) (Ne.symm hne)
        obtain ⟨m0, hm0, hc⟩ := ih m1 (Nat.le_trans hn0 hm1) (fun m hm => by
          have := hb m (Nat.le_trans hm1 hm)
          omega)
        exact ⟨m0, Nat.le_trans hm1 hm0, hc⟩
  refine fun hcorr => hcorr ⟨i, f n, ?_, ?_⟩
  · intro k hk
    by_cases hex : ∃ m, n ≤ m ∧ k ≤ f m
    · obtain ⟨m1, hm1, hk1⟩ := hex
      rcases Nat.eq_or_lt_of_le hk1 with h | h
      · rw [h]; exact hen m1 hm1
      · obtain ⟨m, hm, hfm, -⟩ := hfind m1 k hm1 hk h
        rw [← hfm]; exact hen m hm
    · push Not at hex
      obtain ⟨m0, hm0, hc⟩ := hconst (k - f n) n (Nat.le_refl _) (fun m hm => by
        have := hex m hm
        omega)
      have hlab : r.label (f m0) = none := by
        by_contra hne
        obtain ⟨m, hm⟩ := hfair _ hne
        rcases Nat.le_total m0 m with h | h
        · rw [hc m h] at hm; omega
        · have := hmono _ _ h; omega
      have hlt := hex m0 hm0
      rw [(r.after_stop hlab k (Nat.le_of_lt hlt)).1]
      exact hen m0 hm0
  · intro k hk a hta hvol
    have hne : r.label k ≠ none := by rw [hta]; simp
    obtain ⟨m1, hm1⟩ := hfair k hne
    have hn1 : n ≤ m1 := by
      by_contra hcon
      have := hmono m1 n (by omega)
      omega
    obtain ⟨m, hm, hfm, hfm'⟩ := hfind m1 k hn1 hk hm1
    have hl := hadv m (by omega)
    rw [hfm, hta] at hl
    exact hno m hm a hl hvol

/-! ## Theorem (Grassroots), item 1 -/

section
variable (hS : ContractSet.WellFormed 𝒢) (hdisj : ∀ p, p ∈ P → p ∉ P')
include hS hdisj

/-- "Let `A` have an agent in `P` and an agent in `P'` …  a contradiction.  So `A ⊆ P` or
`A ⊆ P'`." -/
theorem participants_one_side {r : Run W 𝒢 P} {r' : Run W 𝒢 P'} {k k' : ℕ} {a : Act TS Ag}
    (h : MayBeTaken W 𝒢 (P ∪ P') ((r.state k).join (r'.state k')) a) :
    a.participants W ⊆ P ∨ a.participants W ⊆ P' := by
  have hs := r.isOver hS k
  have ht := r'.isOver hS k'
  have hdisj' : ∀ p, p ∈ P' → p ∉ P := fun p hp hp' => hdisj p hp' hp
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [Set.not_subset] at h1 h2
  obtain ⟨p1, hp1, hp1'⟩ := h1
  obtain ⟨p2, hp2, hp2'⟩ := h2
  have hp1P' : p1 ∈ P' := (h.parts hp1).resolve_left hp1'
  have hp2P : p2 ∈ P := (h.parts hp2).resolve_right hp2'
  have hrecP : ∀ p ∈ P, ∀ q, Records (((r.state k).join (r'.state k')).conf p) q → q ∈ P := by
    intro p hp q hq
    rw [State.join_conf_left hdisj ht hp] at hq
    exact records hS r P k (fun m _ b hb => Or.inl (r.mayBeTaken hb).parts) p hp q hq
  have hrecP' : ∀ p ∈ P', ∀ q, Records (((r.state k).join (r'.state k')).conf p) q → q ∈ P' := by
    intro p hp q hq
    rw [State.join_comm, State.join_conf_left hdisj' hs hp] at hq
    exact records hS r' P' k' (fun m _ b hb => Or.inl (r'.mayBeTaken hb).parts) p hp q hq
  have hform := Contract.ImpIn.form hS h.isAct.mem h.isAct.impIn
  have hg : ∃ q ∈ a.guards W, q ∈ P ∨ q ∈ P' := by
    rcases sides hS hdisj hrecP hrecP' h.isAct h.parts h.ready.body ⟨p2, hp2, hp2P⟩
      ⟨p1, hp1, hp1P'⟩ with ⟨⟨q, hq, hqP⟩ | hc, hc'⟩
    · exact ⟨q, hq, Or.inl hqP⟩
    · obtain ⟨z, hz, -⟩ := hc p2 hp2 hp2P
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hz.1
      have hq : W.agentOf (a.val x) ∈ a.guards W := ⟨x, hx, rfl⟩
      exact ⟨_, hq, h.parts (Act.guards_subset hform hq)⟩
  obtain ⟨q, hq, hqs⟩ := hg
  rcases h.willed q hq with hw | hw
  · exact hdisj p1 ((hs.wills _ hw).2.2.2.1.1 hp1) hp1P'
  · exact hdisj p2 hp2P ((ht.wills _ hw).2.2.2.1.1 hp2)

/-- Theorem (Grassroots), item 1.  "Every interleaving of a correct run of `𝒢` over `P` and a
correct run of `𝒢` over `P'` is a correct run of `𝒢` over `P ∪ P'`."  `P` and `P'` are
disjoint. -/
theorem grassroots_item1 {r : Run W 𝒢 P} {r' : Run W 𝒢 P'} (I : Interleaving r r')
    (hr : r.Correct) (hr' : r'.Correct) : (I.run hS hdisj).Correct := by
  rintro ⟨i, n, hen, hno⟩
  have hdisj' : ∀ p, p ∈ P' → p ∉ P := fun p hp hp' => hdisj p hp' hp
  obtain ⟨a0, ha0, hm0⟩ := hen n (Nat.le_refl _)
  rcases participants_one_side hS hdisj hm0 with hside | hside
  · refine not_correct_of_sequence r I.f I.label I.f_step (fun m h => I.label_of_f_advance h)
      I.fair (i := i) (n := n) ?_ hno hr
    intro m hm
    obtain ⟨a, ha, hma⟩ := hen m hm
    have hparts : a.participants W ⊆ P := by
      have : a.participants W = a0.participants W :=
        congrArg Volition.parts (ha.trans ha0.symm)
      rw [this]; exact hside
    exact ⟨a, ha, hma.of_join_left hdisj hS hparts (r'.isOver hS _)⟩
  · refine not_correct_of_sequence r' I.f' I.label I.f'_step
      (fun m h => I.label_of_f'_advance h) I.fair' (i := i) (n := n) ?_ hno hr'
    intro m hm
    obtain ⟨a, ha, hma⟩ := hen m hm
    have hparts : a.participants W ⊆ P' := by
      have : a.participants W = a0.participants W :=
        congrArg Volition.parts (ha.trans ha0.symm)
      rw [this]; exact hside
    have hma' : MayBeTaken W 𝒢 (P' ∪ P) ((r'.state (I.f' m)).join (r.state (I.f m))) a := by
      rw [State.join_comm, Set.union_comm]; exact hma
    exact ⟨a, ha, hma'.of_join_left hdisj' hS hparts (r.isOver hS _)⟩

end

end Grassroots.Calculus
