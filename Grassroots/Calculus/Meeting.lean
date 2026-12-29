/-
Grassroots Contracts Calculus, Section 5 and Appendix A: item 2 of Theorem (Grassroots).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 0ac70ad3,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Records
import Grassroots.Calculus.Extension
import Mathlib.Data.Finset.Card

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-! ## Finite runs, one transition after another -/

/-- A finite run with one more transition. -/
def Run.snoc (r : Run W 𝒢 P) (L : ℕ) (hL : ∀ m, m < L → r.label m ≠ none) (l : Label TS Ag)
    (s' : State Ag) (h : Step W 𝒢 P (r.state L) l s') : Run W 𝒢 P where
  state m := if m ≤ L then r.state m else s'
  label m := if m < L then r.label m else if m = L then some l else none
  init := by simp [r.init]
  step := by
    intro m l' hl
    by_cases hm : m < L
    · have h1 : m ≤ L := Nat.le_of_lt hm
      have h2 : m + 1 ≤ L := hm
      simp only [hm, ite_true] at hl
      simp only [h1, h2, ite_true]
      exact r.step m l' hl
    · by_cases hm' : m = L
      · subst hm'
        simp only [Nat.lt_irrefl, ite_false, ite_true, Option.some.injEq] at hl
        subst hl
        have h3 : ¬ (m + 1 ≤ m) := by omega
        simp only [Nat.le_refl, ite_true, h3, ite_false]
        exact h
      · simp [hm, hm'] at hl
  stop := by
    intro m hl
    by_cases hm : m < L
    · simp only [hm, ite_true] at hl
      exact absurd hl (hL m hm)
    · by_cases hm' : m = L
      · simp [hm'] at hl
      · have h1 : ¬ (m ≤ L) := by omega
        have h2 : ¬ (m + 1 ≤ L) := by omega
        have h3 : ¬ (m + 1 < L) := by omega
        have h4 : ¬ (m + 1 = L) := by omega
        simp [h1, h2, h3, h4]

/-- A state that finitely many transitions of `𝒢` over `P` reach. -/
def Reach (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) : State Ag → State Ag → Prop :=
  Relation.ReflTransGen (fun s s' => ∃ l, Step W 𝒢 P s l s')

/-- Finitely many transitions, each by Will, by Unwill or by an act of `Q`. -/
def ReachBy (Q : Act TS Ag → Prop) (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag) :
    State Ag → State Ag → Prop :=
  Relation.ReflTransGen (fun s s' => ∃ l, (∀ a, l = .act a → Q a) ∧ Step W 𝒢 P s l s')

theorem ReachBy.reach {Q : Act TS Ag → Prop} {s s' : State Ag} (h : ReachBy Q W 𝒢 P s s') :
    Reach W 𝒢 P s s' := h.lift id (fun _ _ ⟨l, _, h⟩ => ⟨l, h⟩)

theorem Reach.step {s s' : State Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s') :
    Reach W 𝒢 P s s' := Relation.ReflTransGen.single ⟨l, h⟩

/-- A finite run with further transitions is a finite run. -/
theorem Run.exists_reachBy {Q : Act TS Ag → Prop} (r : Run W 𝒢 P) {L : ℕ} (hend : r.label L = none)
    (hL : ∀ m, m < L → r.label m ≠ none) {s' : State Ag} (h : ReachBy Q W 𝒢 P (r.state L) s') :
    ∃ (r' : Run W 𝒢 P) (L' : ℕ), L ≤ L' ∧ r'.label L' = none ∧ (∀ m, m < L' → r'.label m ≠ none) ∧
      r'.state L' = s' ∧ (∀ m, m < L → r'.label m = r.label m) ∧
      (∀ m, m ≤ L → r'.state m = r.state m) ∧ ∀ m, L ≤ m → ∀ a, r'.Takes m a → Q a := by
  induction h with
  | refl =>
    refine ⟨r, L, Nat.le_refl _, hend, hL, rfl, fun _ _ => rfl, fun _ _ => rfl, fun m hm a ha => ?_⟩
    have := (r.after_stop hend m hm).2
    rw [show r.label m = some (.act a) from ha] at this
    cases this
  | tail _ hstep ih =>
    obtain ⟨l, hQ, hstep⟩ := hstep
    obtain ⟨r', L', hLL', hend', hL', hs, hlab, hst, htk⟩ := ih
    subst hs
    refine ⟨r'.snoc L' hL' l _ hstep, L' + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (if L' + 1 < L' then _ else if L' + 1 = L' then _ else none) = none
      have h1 : ¬ (L' + 1 < L') := by omega
      have h2 : ¬ (L' + 1 = L') := by omega
      simp [h1]
    · intro m hm
      show (if m < L' then r'.label m else if m = L' then some l else none) ≠ none
      by_cases h1 : m < L'
      · simp only [h1, ite_true]; exact hL' m h1
      · have : m = L' := by omega
        simp [this]
    · show (if L' + 1 ≤ L' then _ else _) = _
      have h1 : ¬ (L' + 1 ≤ L') := by omega
      simp [h1]
    · intro m hm
      show (if m < L' then r'.label m else _) = _
      have h1 : m < L' := by omega
      simp only [h1, ite_true]
      exact hlab m hm
    · intro m hm
      show (if m ≤ L' then r'.state m else _) = _
      have h1 : m ≤ L' := by omega
      simp only [h1, ite_true]
      exact hst m hm
    · intro m hm a ha
      have ha' : (if m < L' then r'.label m else if m = L' then some l else none) =
        some (.act a) := ha
      by_cases h1 : m < L'
      · simp only [h1, ite_true] at ha'
        exact htk m hm a ha'
      · by_cases h2 : m = L'
        · simp only [h2, Nat.lt_irrefl, ite_false, ite_true, Option.some.injEq] at ha'
          exact hQ a ha'
        · simp [h1, h2] at ha'

/-- A finite run with further transitions is a finite run. -/
theorem Run.exists_reach (r : Run W 𝒢 P) {L : ℕ} (hend : r.label L = none)
    (hL : ∀ m, m < L → r.label m ≠ none) {s' : State Ag} (h : Reach W 𝒢 P (r.state L) s') :
    ∃ (r' : Run W 𝒢 P) (L' : ℕ), L ≤ L' ∧ r'.label L' = none ∧ (∀ m, m < L' → r'.label m ≠ none) ∧
      r'.state L' = s' ∧ (∀ m, m < L → r'.label m = r.label m) ∧
      (∀ m, m ≤ L → r'.state m = r.state m) := by
  obtain ⟨r', L', h1, h2, h3, h4, h5, h6, -⟩ := r.exists_reachBy (Q := fun _ => True) hend hL
    (h.lift id (fun _ _ ⟨l, h⟩ => ⟨l, fun _ _ => trivial, h⟩))
  exact ⟨r', L', h1, h2, h3, h4, h5, h6⟩

/-! ## A state with further undertakings -/

/-- `s'` is `s` with further atoms of `undertake`. -/
def State.Grows (s s' : State Ag) : Prop :=
  ∀ p, s.conf p ⊆ s'.conf p ∧ ∀ A ∈ s'.conf p, A ∈ s.conf p ∨ ∃ T, A = undertakeAtom T

theorem State.Grows.refl (s : State Ag) : s.Grows s := fun _ => ⟨fun _ h => h, fun _ h => Or.inl h⟩

theorem State.Grows.trans {s s' s'' : State Ag} (h : s.Grows s') (h' : s'.Grows s'') :
    s.Grows s'' := by
  intro p
  refine ⟨fun A hA => (h' p).1 ((h p).1 hA), fun A hA => ?_⟩
  rcases (h' p).2 A hA with h1 | h1
  · exact (h p).2 A h1
  · exact Or.inr h1

theorem State.Grows.records {s s' : State Ag} (h : s.Grows s') {p q : Ag}
    (hr : Records (s'.conf p) q) : Records (s.conf p) q := by
  obtain ⟨A, hA, t, ht, hq⟩ := hr
  rcases (h p).2 A hA with h1 | ⟨T, rfl⟩
  · exact ⟨A, h1, t, ht, hq⟩
  · simp only [undertakeAtom, List.mem_singleton] at ht
    subst ht
    simp [textTm] at hq

theorem State.Grows.undertaken {s s' : State Ag} (h : s.Grows s') {p : Ag} {T : String}
    (hu : Undertaken s.conf p T) : Undertaken s'.conf p T := (h p).1 hu

/-- A person, or an operated agent with a local state that is not empty, comes to will a volition. -/
theorem reach_will {Q : Act TS Ag → Prop} {V : Set Ag} (s : State Ag) {i : Volition Ag} {p : Ag}
    (hi : GuardsVolition W 𝒢 p i) (ho : i.Over V)
    (pers : W.person p ∨ W.operated p ∧ s.conf p ≠ ∅) :
    ∃ s', ReachBy Q W 𝒢 V s s' ∧ s'.conf = s.conf ∧ (p, i) ∈ s'.wills ∧ s.wills ⊆ s'.wills := by
  by_cases h : (p, i) ∈ s.wills
  · exact ⟨s, Relation.ReflTransGen.refl, rfl, h, fun _ hx => hx⟩
  · exact ⟨⟨s.conf, insert (p, i) s.wills⟩, Relation.ReflTransGen.single
      ⟨.will p i, fun _ h => by simp at h, Step.will hi ho pers h⟩, rfl,
      Set.mem_insert _ _, Set.subset_insert _ _⟩

/-! ## The implied undertaking of a person -/

section Undertake
variable (W)

/-- The implied undertaking of `K`, with `p` for `x`. -/
def undertakeAct (K : Contract TS) (p : Ag) : Act TS Ag :=
  ⟨K, K.impliedUndertaking, fun _ => Tm.leaf p⟩

variable {W}

/-- The act is the implied undertaking of a contract, with an agent for `x`. -/
def IsUndertaking (𝒢 : Set (Contract TS)) (a : Act TS Ag) : Prop :=
  ∃ K ∈ 𝒢, ∃ p, a = undertakeAct K p

theorem undertakeAct_head (hS : ContractSet.WellFormed 𝒢) (K : Contract TS) (p : Ag) :
    (undertakeAct K p).head W (sig 𝒢) = [⟨false, p, undertakeAtom K.text⟩] := by
  have h : ¬ (sig 𝒢).reflexive Pred.undertake := sig_not_reflexive_undertake hS
  simp [undertakeAct, Act.head, Act.bodyLit, Contract.impliedUndertaking, Contract.undLit,
    undertakeAtom, textTm, Lit.IsReflexive, h]

/-- The head of an implied undertaking adds the undertaking. -/
theorem produce_undertake (hS : ContractSet.WellFormed 𝒢) {c : Config Ag} {p q : Ag} {T : String}
    {A : GAtom Ag} : A ∈ produce (sig 𝒢) c [⟨false, p, undertakeAtom T⟩] q ↔
      A ∈ c q ∨ q = p ∧ A = undertakeAtom T := by
  have he : (undertakeAtom T : Atom (Tm (Option Ag))) = (undertakeAtom T : GAtom Ag).up := by
    simp [Atom.up, undertakeAtom, textTm, Tm.map]
  rw [mem_produce_iff]
  · simp only [List.mem_singleton, forall_eq, Bool.false_eq_true, false_implies, and_true,
      Lit.mk.injEq, true_and]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [he]
    exact ⟨fun h => Atom.up_injective h, fun h => by rw [h]⟩
  · intro l hl _ hp hc
    rw [List.mem_singleton.1 hl] at hp
    rw [← hp] at hc
    exact sig_not_counted_undertake hS hc

theorem undertakeAct_body (K : Contract TS) (p : Ag) :
    (undertakeAct K p).body W = ⟨false, p, ⟨Pred.person, []⟩⟩ ::
      K.supers.map (fun T => ⟨false, p, undertakeAtom T⟩) := by
  simp [undertakeAct, Act.body, Act.bodyLit, Contract.impliedUndertaking, Contract.undLit,
    undertakeAtom, textTm, Imp.personLit, Function.comp_def]

theorem undertakeAct_participants (K : Contract TS) (p : Ag) :
    (undertakeAct K p).participants W = {p} := by
  ext p'
  constructor
  · rintro ⟨x, -, rfl⟩; rfl
  · rintro rfl
    exact ⟨Contract.undertaker, Or.inl ⟨_, List.mem_singleton_self _, rfl⟩, rfl⟩

theorem undertakeAct_guards (K : Contract TS) (p : Ag) : (undertakeAct K p).guards W = {p} := by
  ext p'
  constructor
  · rintro ⟨x, -, rfl⟩; rfl
  · rintro rfl
    exact ⟨Contract.undertaker, List.mem_singleton_self _, rfl⟩

theorem impliedUndertaking_vars {K : Contract TS} {x : Var}
    (hx : x ∈ (K.impliedUndertaking : Imp TS).vars) : x = Contract.undertaker := by
  rcases hx with (⟨l, hl, h⟩ | ⟨l, hl, h⟩) | h
  · simp only [Contract.impliedUndertaking, List.mem_singleton] at hl
    subst hl
    rcases h with rfl | ⟨t, ht, ho⟩
    · rfl
    · simp only [Contract.undLit, undertakeAtom, List.mem_singleton] at ht
      subst ht
      simp [textTm] at ho
  · simp only [Contract.impliedUndertaking, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨T, -, rfl⟩
    · rcases h with rfl | ⟨t, ht, ho⟩
      · rfl
      · simp [Imp.personLit] at ht
    · rcases h with rfl | ⟨t, ht, ho⟩
      · rfl
      · simp only [Contract.undLit, undertakeAtom, List.mem_singleton] at ht
        subst ht
        simp [textTm] at ho
  · simpa [Contract.impliedUndertaking] using h

theorem undertakeAct_isAct (hS : ContractSet.WellFormed 𝒢) {K : Contract TS} (hK : K ∈ 𝒢) (p : Ag) :
    (undertakeAct K p).IsAct W 𝒢 := by
  refine Act.IsAct.of_injective hS hK (Or.inl rfl)
    (fun x _ => (W.over_iff _ TS.agent_over _).2 ⟨p, rfl⟩) ?_
  intro x hx y hy _ _ hne
  exact absurd ((impliedUndertaking_vars hx).trans (impliedUndertaking_vars hy).symm) hne

theorem undertakeAct_volition_over (hS : ContractSet.WellFormed 𝒢) {V : Set Ag} (K : Contract TS)
    {p : Ag} (hp : p ∈ V) : ((undertakeAct K p).volition W (sig 𝒢)).Over V := by
  constructor
  · show (undertakeAct K p).participants W ⊆ V
    rw [undertakeAct_participants]
    rintro _ rfl
    exact hp
  · intro l hl t ht q hq
    have hl' : l ∈ (undertakeAct K p).head W (sig 𝒢) := hl
    rw [undertakeAct_head hS, List.mem_singleton] at hl'
    subst hl'
    simp only [undertakeAtom, List.mem_singleton] at ht
    subst ht
    simp [textTm] at hq

variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- The implied undertaking of `K` is ready for a person who has undertaken its supercontracts
and has not undertaken `K`. -/
theorem undertakeAct_ready {K : Contract TS} (hK : K ∈ 𝒢) {c : Config Ag} {p : Ag}
    (pers : W.person p) (hsup : ∀ T ∈ K.supers, Undertaken c p T)
    (hnot : ¬ Undertaken c p K.text) : Ready W 𝒢 c (undertakeAct K p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [undertakeAct_body, List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | ⟨T, hT, rfl⟩
    · exact ⟨fun _ => trueAt_person pers, fun h => by cases h⟩
    · exact ⟨fun _ => (trueAt_undertake hS).2 (hsup T hT), fun h => by cases h⟩
  · intro p' hp'
    rw [undertakeAct_participants] at hp'
    cases hp'
    refine Or.inr ?_
    show _ ∈ (undertakeAct K p).head W (sig 𝒢)
    rw [undertakeAct_head hS]
    exact List.mem_singleton.2 rfl
  · rintro p' ⟨x, hx, -⟩
    exact absurd hx Contract.impliedUndertaking_not_creates
  · intro p' T hu K' hK' hT
    have hu' : (⟨false, p', undertakeAtom T⟩ : GLit Ag) ∈
        (undertakeAct K p).head W (sig 𝒢) := hu
    rw [undertakeAct_head hS, List.mem_singleton] at hu'
    have h1 : p' = p := congrArg (fun l : GLit Ag => l.agent) hu'
    have h2 : (undertakeAtom T : Atom (Tm (Option Ag))) = undertakeAtom K.text :=
      congrArg (fun l : GLit Ag => l.atom) hu'
    have h3 : T = K.text := by
      simp only [undertakeAtom, textTm, Atom.mk.injEq, List.cons.injEq, Tm.const.injEq,
        Const.text.injEq, and_true, true_and] at h2
      exact h2
    subst h1
    have h4 : K' = K := hS.s1 K' hK' K hK (hT.trans h3)
    subst h4
    refine ⟨fun T' hT' => Or.inl (hsup T' hT'), fun hng => ?_⟩
    exact absurd (by rw [undertakeAct_guards]; rfl) hng

/-- A person who has undertaken the supercontracts of `K` comes to have undertaken `K`. -/
theorem reach_undertake {V : Set Ag} {K : Contract TS} (hK : K ∈ 𝒢) (s : State Ag) {p : Ag}
    (hp : p ∈ V) (pers : W.person p) (hsup : ∀ T ∈ K.supers, Undertaken s.conf p T) :
    ∃ s', ReachBy (IsUndertaking 𝒢) W 𝒢 V s s' ∧ s.Grows s' ∧ Undertaken s'.conf p K.text := by
  by_cases hnot : Undertaken s.conf p K.text
  · exact ⟨s, Relation.ReflTransGen.refl, State.Grows.refl s, hnot⟩
  · have hact := undertakeAct_isAct (W := W) hS hK p
    have hpart : p ∈ (undertakeAct K p).guards W := by rw [undertakeAct_guards]; rfl
    obtain ⟨s1, hreach, hconf, hwill, -⟩ := reach_will (W := W) (𝒢 := 𝒢)
      (Q := IsUndertaking 𝒢) s ⟨_, hact, rfl, hpart⟩ (undertakeAct_volition_over hS K hp) (Or.inl pers)
    have hm : MayBeTaken W 𝒢 V s1 (undertakeAct K p) := by
      refine ⟨hact, ?_, ?_, ?_⟩
      · rw [undertakeAct_participants]; rintro _ rfl; exact hp
      · rw [hconf]; exact undertakeAct_ready hS hK pers hsup hnot
      · intro q hq
        rw [undertakeAct_guards] at hq
        cases hq
        exact hwill
    refine ⟨_, hreach.tail ⟨_, fun a h => by cases h; exact ⟨K, hK, p, rfl⟩, Step.act hm⟩, ?_, ?_⟩
    · intro p'
      show s.conf p' ⊆ produce (sig 𝒢) s1.conf ((undertakeAct K p).head W (sig 𝒢)) p' ∧
        ∀ A ∈ produce (sig 𝒢) s1.conf ((undertakeAct K p).head W (sig 𝒢)) p', _
      rw [hconf, undertakeAct_head hS]
      refine ⟨fun A hA => (produce_undertake hS).2 (Or.inl hA), fun A hA => ?_⟩
      exact ((produce_undertake hS).1 hA).imp id (fun h => ⟨K.text, h.2⟩)
    · show undertakeAtom K.text ∈
        produce (sig 𝒢) s1.conf ((undertakeAct K p).head W (sig 𝒢)) p
      rw [undertakeAct_head hS]
      exact (produce_undertake hS).2 (Or.inr ⟨rfl, rfl⟩)

/-- "Each undertakes the terms of those that it has not undertaken, the supercontracts
first." -/
theorem reach_undertake_all {V : Set Ag} {p : Ag} (hp : p ∈ V) (pers : W.person p) :
    ∀ (n : ℕ) (K : Contract TS), K ∈ 𝒢 → K.supers.toFinset.card = n → ∀ s : State Ag,
      ∃ s', ReachBy (IsUndertaking 𝒢) W 𝒢 V s s' ∧ s.Grows s' ∧ Undertaken s'.conf p K.text ∧
        ∀ T ∈ K.supers, Undertaken s'.conf p T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hK hcard s
    have inner : ∀ Ts : List String, (∀ T ∈ Ts, T ∈ K.supers) → ∀ s : State Ag,
        ∃ s', ReachBy (IsUndertaking 𝒢) W 𝒢 V s s' ∧ s.Grows s' ∧ ∀ T ∈ Ts, Undertaken s'.conf p T := by
      intro Ts
      induction Ts with
      | nil => exact fun _ s => ⟨s, Relation.ReflTransGen.refl, State.Grows.refl s, by simp⟩
      | cons T Ts ihT =>
        intro hTs s
        obtain ⟨s1, hr1, hg1, hu1⟩ := ihT (fun T' hT' => hTs T' (List.mem_cons_of_mem _ hT')) s
        have hT : T ∈ K.supers := hTs T List.mem_cons_self
        obtain ⟨KT, hKT, rfl, hsub⟩ := hS.s2 K hK T hT
        have hlt : KT.supers.toFinset.card < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          refine ⟨fun T' hT' => ?_, fun hcon => ?_⟩
          · rw [List.mem_toFinset] at hT' ⊢
            exact hsub T' hT'
          · have := hcon (List.mem_toFinset.2 hT)
            exact hS.irrefl KT hKT (List.mem_toFinset.1 this)
        obtain ⟨s2, hr2, hg2, hu2, -⟩ := ih _ hlt KT hKT rfl s1
        refine ⟨s2, hr1.trans hr2, hg1.trans hg2, ?_⟩
        intro T' hT'
        rcases List.mem_cons.1 hT' with rfl | hT'
        · exact hu2
        · exact hg2.undertaken (hu1 T' hT')
    obtain ⟨s1, hr1, hg1, hu1⟩ := inner K.supers (fun _ h => h) s
    obtain ⟨s2, hr2, hg2, hu2⟩ := reach_undertake hS hK s1 hp pers hu1
    exact ⟨s2, hr1.trans hr2, hg1.trans hg2, hu2, fun T hT => hg2.undertaken (hu1 T hT)⟩

end Undertake

/-! ## The act of an introductory implication -/

section Introduce

open Classical in
/-- The ground instance of the implication `I` with `p` for `x` and `q` for `y`, taken with
`K`. -/
noncomputable def introAct (W : World TS Ag) (K : Contract TS) (I : Imp TS) (x y : Var)
    (p q : Ag) : Act TS Ag :=
  ⟨K, K.withUndertakings I, fun v =>
    if v = x then Tm.leaf p else if v = y then Tm.leaf q
    else Classical.choose (W.inhabited (I.ty v))⟩

variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- "Let `g` be a ground instance of `I` with `g(x) = p` and `g(y) = q` …  It is proper, since
`p ≠ q`, so it is an act of `K`, with participants `p` and `q` …  The body of `g` holds in `c`,
`p` and `q` being persons." -/
theorem introAct_facts {K : Contract TS} (hK : K ∈ 𝒢) {n : NamedImp TS} (hn : n ∈ K.imps)
    {x y : Var} (hI : n.imp.IntroductoryAt x y) {p q : Ag} (hpq : p ≠ q) :
    (introAct W K n.imp x y p q).IsAct W 𝒢 ∧
    (∀ p', p' ∈ (introAct W K n.imp x y p q).participants W ↔ p' = p ∨ p' = q) ∧
    p ∈ (introAct W K n.imp x y p q).guards W ∧ q ∈ (introAct W K n.imp x y p q).guards W ∧
    (∀ V : Set Ag, p ∈ V → q ∈ V → ((introAct W K n.imp x y p q).volition W (sig 𝒢)).Over V) ∧
    (∀ c : Config Ag, W.person p → W.person q → Undertaken c p K.text → Undertaken c q K.text →
      Ready W 𝒢 c (introAct W K n.imp x y p q)) := by
  obtain ⟨hxy, hag, hxg, hyg, hbody, hpos, hhx, hhy⟩ := hI
  have hwf := (hS.wf K hK).imps n hn
  have hncr : ∀ z, ¬ n.imp.Creates z := by
    intro z hz
    rcases (hag z).1 hz.2.1 with rfl | rfl
    · exact hz.2.2.1 hxg
    · exact hz.2.2.1 hyg
  have hhead : ∀ l, l ∈ (K.withUndertakings n.imp).head ↔ l ∈ n.imp.head := by
    intro l
    constructor
    · intro h
      rcases Contract.mem_withUndertakings_head.1 h with h | ⟨z, hz, -⟩
      · exact h
      · exact absurd hz (hncr z)
    · exact fun h => Contract.mem_withUndertakings_head.2 (Or.inl h)
  have hvx : (introAct W K n.imp x y p q).val x = Tm.leaf p := by simp [introAct]
  have hvy : (introAct W K n.imp x y p q).val y = Tm.leaf q := by
    simp [introAct, Ne.symm hxy]
  have hagI : ∀ z, z ∈ (introAct W K n.imp x y p q).imp.agents ↔ z = x ∨ z = y := by
    intro z
    show z ∈ (K.withUndertakings n.imp).agents ↔ _
    rw [Contract.withUndertakings_agents]
    exact hag z
  have hb : ∀ lb ∈ n.imp.body, lb.atom.args = [] ∧ (lb.agent = x ∨ lb.agent = y) := by
    intro lb hlb
    rcases (hbody lb).1 hlb with rfl | rfl
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  have hvars : ∀ l ∈ n.imp.head, ∀ t ∈ l.atom.args, ∀ v, t.Occurs (some v) →
      TS.includesAgent (n.imp.ty v) → v = x ∨ v = y := by
    intro l hl t ht v hv hinc
    rcases hwf.w8 l hl (hpos l hl) t ht v hv hinc with h | ⟨u, lb, ⟨hlb, -, -, -⟩, t', ht', -⟩
    · exact (hag v).1 h
    · rw [(hb lb hlb).1] at ht'
      simp at ht'
  have hwt : (introAct W K n.imp x y p q).WellTyped W := by
    intro v _
    show W.hasType (if v = x then Tm.leaf p else if v = y then Tm.leaf q
      else Classical.choose (W.inhabited (n.imp.ty v))) (n.imp.ty v)
    by_cases h1 : v = x
    · subst h1
      simp only [ite_true]
      exact (W.over_iff _ (hwf.form.agents v ((hag v).2 (Or.inl rfl))) _).2 ⟨p, rfl⟩
    · by_cases h2 : v = y
      · subst h2
        simp only [h1, ite_false, ite_true]
        exact (W.over_iff _ (hwf.form.agents v ((hag v).2 (Or.inr rfl))) _).2 ⟨q, rfl⟩
      · simp only [h1, h2, ite_false]
        exact Classical.choose_spec (W.inhabited (n.imp.ty v))
  have hover : ∀ v ∈ (K.withUndertakings n.imp).vars, TS.overAgents (n.imp.ty v) →
      v = x ∨ v = y := by
    intro v hv hov
    rcases hv with (⟨l, hl, h⟩ | ⟨l, hl, h⟩) | h
    · have hl' := (hhead l).1 hl
      rcases h with h | ⟨t, ht, ho⟩
      · exact (hag v).1 (Or.inl ⟨l, hl', h⟩)
      · exact hvars l hl' t ht v ho (TS.over_includes _ hov)
    · have hl' : l ∈ n.imp.body := hl
      rcases h with h | ⟨t, ht, ho⟩
      · rw [← h]; exact (hb l hl').2
      · rw [(hb l hl').1] at ht
        simp at ht
    · exact (hag v).1 (hwf.form.guards v h)
  have hparts : ∀ p', p' ∈ (introAct W K n.imp x y p q).participants W ↔ p' = p ∨ p' = q := by
    intro p'
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases (hagI z).1 hz with rfl | rfl
      · left; rw [hvx]; rfl
      · right; rw [hvy]; rfl
    · rintro (rfl | rfl)
      · exact ⟨x, (hagI x).2 (Or.inl rfl), by rw [hvx]; rfl⟩
      · exact ⟨y, (hagI y).2 (Or.inr rfl), by rw [hvy]; rfl⟩
  have hact : (introAct W K n.imp x y p q).IsAct W 𝒢 := by
    refine Act.IsAct.of_injective hS hK (Or.inr ⟨n, hn, rfl⟩) hwt ?_
    intro u hu v hv hou hov hne
    rcases hover u hu hou with rfl | rfl <;> rcases hover v hv hov with rfl | rfl
    · exact absurd rfl hne
    · rw [hvx, hvy]; intro h; injection h with h; exact hpq h
    · rw [hvx, hvy]; intro h; injection h with h; exact hpq h.symm
    · exact absurd rfl hne
  refine ⟨hact, hparts, ⟨x, hxg, by rw [hvx]; rfl⟩, ⟨y, hyg, by rw [hvy]; rfl⟩, ?_, ?_⟩
  · intro V hpV hqV
    constructor
    · intro p' hp'
      rcases (hparts p').1 hp' with rfl | rfl
      · exact hpV
      · exact hqV
    · intro l hl t ht q' hq'
      obtain ⟨l0, hl0, rfl, -⟩ := Act.mem_head.1 hl
      have hl0' := (hhead l0).1 hl0
      obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
      obtain ⟨v, hv, hq'v⟩ := occurs_bodyVal hq'
      by_cases hinc : TS.includesAgent (n.imp.ty v)
      · rcases hvars l0 hl0' t0 ht0 v hv hinc with rfl | rfl
        · rw [hvx] at hq'v
          rw [Tm.occurs_leaf.1 hq'v]; exact hpV
        · rw [hvy] at hq'v
          rw [Tm.occurs_leaf.1 hq'v]; exact hqV
      · exact absurd hq'v (W.no_agent _ hinc _ (hwt v (Act.occurs_vars (Or.inl hl0) ht0 hv)) q')
  · intro c pp pq hup huq
    have hpers : ∀ z, z = x ∨ z = y →
        TrueAt W (sig 𝒢) c (W.agentOf ((introAct W K n.imp x y p q).val z))
          ⟨Pred.person, []⟩ := by
      intro z hz
      have : W.person (W.agentOf ((introAct W K n.imp x y p q).val z)) := by
        rcases hz with rfl | rfl
        · rw [hvx]; exact pp
        · rw [hvy]; exact pq
      exact trueAt_person this
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l hl
      obtain ⟨b, hb', rfl⟩ := Act.mem_body.1 hl
      have hb'' : b ∈ n.imp.body := hb'
      rcases (hbody b).1 hb'' with rfl | rfl
      · exact ⟨fun _ => hpers x (Or.inl rfl), fun h => by cases h⟩
      · exact ⟨fun _ => hpers y (Or.inr rfl), fun h => by cases h⟩
    · intro p' hp'
      rcases (hparts p').1 hp' with rfl | rfl
      · exact Or.inl hup
      · exact Or.inl huq
    · rintro p' ⟨z, hz, -⟩
      exact absurd (Contract.withUndertakings_creates.1 hz) (hncr z)
    · intro p' T hu K' hK' hT
      exfalso
      obtain ⟨l0, hl0, e, -⟩ := Act.mem_head.1 hu
      have hl0' := (hhead l0).1 hl0
      have hpred : l0.atom.pred = Pred.undertake := congrArg (fun l : GLit Ag => l.atom.pred) e
      have h4 := (((hS.wf K hK).c4 n hn l0 hl0' (hpos l0 hl0')).2 hpred).2.1
      rcases (hag l0.agent).1 (Or.inl ⟨l0, hl0', rfl⟩) with hx | hy
      · exact h4 (hx ▸ hxg)
      · exact h4 (hy ▸ hyg)

/-- Theorem (Grassroots), item 2.  "Let `r` be a finite run of `𝒢` over `V`, and `p` and `q` two
persons, neither of whose local states records the other.  …  For each syntactically grassroots
contract `G` of `𝒢`, the run `r` is a prefix of a correct run of `𝒢` over `V` that takes an act
guarded by `p` and `q`, of `G` or of a supercontract of `G`, when both have undertaken `G`."
Difference: widening, reading.  Decisions 15, 106, 139.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `r.Finite` is that `r` is
finite.  The Lean statement does not assume that neither of the local states of `p` and `q` records the
other: the proof does not use it (decision 139).  The run `r'`
is correct and has `r` as a prefix.  It takes in its transition `n` an act `a` guarded by `p` and
`q`, of `G` or of a supercontract of `G`, in a state in which both have undertaken `G`. -/
theorem grassroots_item2 {V : Set Ag} (r : Run W 𝒢 V) (hfin : r.Finite) {p q : Ag}
    (hp : p ∈ V) (hq : q ∈ V) (pp : W.person p) (pq : W.person q) (hpq : p ≠ q)
    {G : Contract TS} (hG : G ∈ 𝒢) (hsg : G.SyntacticallyGrassroots 𝒢) :
    ∃ r' : Run W 𝒢 V, r.IsPrefix r' ∧ r'.Correct ∧ ∃ (n : ℕ) (a : Act TS Ag), r'.Takes n a ∧
      p ∈ a.guards W ∧ q ∈ a.guards W ∧ a.contract ∈ 𝒢 ∧
      (a.contract = G ∨ a.contract.text ∈ G.supers) ∧
      Undertaken (r'.state n).conf p G.text ∧ Undertaken (r'.state n).conf q G.text := by
  obtain ⟨K, hK, hKG, n, hn, x, y, hI⟩ := hsg
  obtain ⟨L, hend, hL⟩ := hfin.exists_length
  obtain ⟨hact, hparts, hgp, hgq, hover, hready⟩ := introAct_facts (W := W) hS hK hn hI hpq
  -- `p` and then `q` undertake `G` and its supercontracts
  obtain ⟨s1, hr1, hg1, hu1, hu1'⟩ := reach_undertake_all hS hp pp _ G hG rfl (r.state L)
  obtain ⟨s2, hr2, hg2, hu2, hu2'⟩ := reach_undertake_all hS hq pq _ G hG rfl s1
  have hg12 := hg1.trans hg2
  have hupG : Undertaken s2.conf p G.text := hg2.undertaken hu1
  have hupK : Undertaken s2.conf p K.text := by
    rcases hKG with rfl | h
    · exact hupG
    · exact hg2.undertaken (hu1' _ h)
  have huqK : Undertaken s2.conf q K.text := by
    rcases hKG with rfl | h
    · exact hu2
    · exact hu2' _ h
  -- each wills the volition of the act
  have hvol : ∀ p' ∈ (introAct W K n.imp x y p q).guards W,
      GuardsVolition W 𝒢 p' ((introAct W K n.imp x y p q).volition W (sig 𝒢)) :=
    fun _ h => ⟨_, hact, rfl, h⟩
  obtain ⟨s3, hr3, hc3, hw3, -⟩ := reach_will (Q := fun _ => True) s2 (hvol p hgp)
    (hover V hp hq) (Or.inl pp)
  obtain ⟨s4, hr4, hc4, hw4, hsub4⟩ :=
    reach_will (Q := fun _ => True) s3 (hvol q hgq) (hover V hp hq) (Or.inl pq)
  have hconf : s4.conf = s2.conf := hc4.trans hc3
  have hm : MayBeTaken W 𝒢 V s4 (introAct W K n.imp x y p q) := by
    refine ⟨hact, ?_, ?_, ?_⟩
    · intro p' hp'
      rcases (hparts p').1 hp' with rfl | rfl
      · exact hp
      · exact hq
    · rw [hconf]
      exact hready s2.conf pp pq hupK huqK
    · intro p' hp'
      have hp'' := Act.guards_subset (W := W) (Contract.ImpIn.form hS hK hact.impIn) hp'
      rcases (hparts p').1 hp'' with rfl | rfl
      · exact hsub4 hw3
      · exact hw4
  obtain ⟨r1, L1, hLL1, hend1, hL1, hs1, hlab1, hst1⟩ :=
    r.exists_reach hend hL (((hr1.reach.trans hr2.reach).trans hr3.reach).trans hr4.reach)
  have hstep : Step W 𝒢 V (r1.state L1) (.act (introAct W K n.imp x y p q)) _ :=
    Step.act (hs1 ▸ hm)
  let r2 := r1.snoc L1 hL1 _ _ hstep
  have hfin2 : r2.Finite := by
    refine ⟨L1 + 1, ?_⟩
    show (if L1 + 1 < L1 then _ else if L1 + 1 = L1 then _ else none) = none
    have h1 : ¬ (L1 + 1 < L1) := by omega
    have h2 : ¬ (L1 + 1 = L1) := by omega
    simp [h1]
  have h2lab : ∀ m, m < L1 → r2.label m = r1.label m := by
    intro m hm
    show (if m < L1 then r1.label m else _) = _
    simp [hm]
  have h2lab' : r2.label L1 = some (.act (introAct W K n.imp x y p q)) := by
    show (if L1 < L1 then _ else if L1 = L1 then _ else none) = _
    simp
  have h2st : ∀ m, m ≤ L1 → r2.state m = r1.state m := by
    intro m hm
    show (if m ≤ L1 then r1.state m else _) = _
    simp [hm]
  obtain ⟨r3, ⟨N, hN, hlab3, hst3⟩, hcorr⟩ := extension hS r2 hfin2
  have hN1 : L1 < N := by
    by_contra hcon
    have hle : N ≤ L1 := Nat.le_of_not_lt hcon
    -- `r2` has no label `none` up to `L1`
    rcases Nat.lt_or_ge N L1 with h | h
    · rw [h2lab N h] at hN
      exact hL1 N h hN
    · have : N = L1 := Nat.le_antisymm hle h
      rw [this, h2lab'] at hN
      cases hN
  refine ⟨r3, ⟨L, hend, ?_, ?_⟩, hcorr, L1, introAct W K n.imp x y p q, ?_, hgp, hgq, hK, ?_, ?_, ?_⟩
  · intro m hm
    rw [← hlab3 m (by omega), h2lab m (by omega), hlab1 m hm]
  · intro m hm
    rw [← hst3 m (by omega), h2st m (by omega), hst1 m hm]
  · show r3.label L1 = _
    rw [← hlab3 L1 hN1, h2lab']
  · rcases hKG with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h
  · rw [← hst3 L1 (Nat.le_of_lt hN1), h2st L1 (Nat.le_refl _), hs1]
    show undertakeAtom G.text ∈ s4.conf p
    rw [hconf]; exact hupG
  · rw [← hst3 L1 (Nat.le_of_lt hN1), h2st L1 (Nat.le_refl _), hs1]
    show undertakeAtom G.text ∈ s4.conf q
    rw [hconf]; exact hu2

end Introduce

end Grassroots.Calculus
