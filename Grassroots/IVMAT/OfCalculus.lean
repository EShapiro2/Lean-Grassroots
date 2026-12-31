/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Sections 2 to 4 over the contracts of
the Calculus: the acts of `𝒢` over `P`, the conditions of an act on a participant, and Lemma
(Locality).
Source: EShapiro2/IVMAT, commit 3547faa, sections/digital-contracts.tex, sections/cvgi.tex and
sections/cvgi-correct.tex.
-/
import Grassroots.Calculus.Records
import Grassroots.Calculus.Same
import Grassroots.Calculus.Wards
import Grassroots.Calculus.VolitionGuarded
import Grassroots.IVMAT.Contracts

namespace Grassroots.IVMAT

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag)

/-- The variables that are not of the implication have the value `0`. -/
def _root_.Grassroots.Calculus.Act.Bare (a : Act TS Ag) : Prop :=
  ∀ v, v ∉ a.imp.vars → a.val v = Tm.const (.int 0)

/-- Each two representations of one ground instance that are bare are equal. -/
theorem _root_.Grassroots.Calculus.Act.Agree.eq {a b : Act TS Ag} (h : a.Agree b) (ha : a.Bare)
    (hb : b.Bare) : a = b := by
  obtain ⟨G, C, f⟩ := a
  obtain ⟨G', C', f'⟩ := b
  obtain ⟨rfl, rfl, h⟩ := h
  have : f = f' := funext fun v => by
    by_cases hv : v ∈ C.vars
    · exact h v hv
    · exact (ha v hv).trans (hb v hv).symm
  rw [this]

open Classical in
/-- The bare representation of a ground instance. -/
noncomputable def _root_.Grassroots.Calculus.Act.bare (a : Act TS Ag) : Act TS Ag :=
  ⟨a.contract, a.imp, fun v => if v ∈ a.imp.vars then a.val v else Tm.const (.int 0)⟩

theorem _root_.Grassroots.Calculus.Act.bare_agree (a : Act TS Ag) : a.Agree a.bare :=
  ⟨rfl, rfl, fun x hx => by simp [Act.bare, hx]⟩

theorem _root_.Grassroots.Calculus.Act.bare_bare (a : Act TS Ag) : a.bare.Bare :=
  fun v hv => by simp only [Act.bare] at hv ⊢; simp [hv]

open Classical in
/-- The ground instance that names an act: one of the bare ground instances that give the act, the same
one for each of them.  "The first of the tuples of an act is its tuple, and the act is proposed with it only."  Decision 158. -/
noncomputable def _root_.Grassroots.Calculus.Act.first (a : Act TS Ag) : Act TS Ag :=
  @Classical.epsilon _ ⟨a⟩ fun b => b.IsAct W 𝒢 ∧ b.Bare ∧ a.Same W (sig 𝒢) b

variable {W 𝒢} in
theorem _root_.Grassroots.Calculus.Act.first_spec (hS : ContractSet.WellFormed 𝒢) {a : Act TS Ag}
    (ha : a.IsAct W 𝒢) : (a.first W 𝒢).IsAct W 𝒢 ∧ (a.first W 𝒢).Bare ∧
      a.Same W (sig 𝒢) (a.first W 𝒢) :=
  Classical.epsilon_spec (p := fun b => b.IsAct W 𝒢 ∧ b.Bare ∧ a.Same W (sig 𝒢) b)
    ⟨a.bare, a.bare_agree.isAct hS ha, a.bare_bare, a.bare_agree.same _⟩

variable {W 𝒢} in
/-- Two ground instances of one act have one first. -/
theorem _root_.Grassroots.Calculus.Act.Same.first {a b : Act TS Ag} (h : a.Same W (sig 𝒢) b) :
    a.first W 𝒢 = b.first W 𝒢 := by
  unfold Act.first
  congr 1
  funext c
  exact propext (and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩)

/-- An act of `𝒢` over `P`, by the ground instance that names it.
"The acts of `𝒢` over `P` are the acts of its contracts whose volition is over `P`"
Difference: representation.  Decisions 147, 158. -/
abbrev ActOver : Type := {a : Act TS Ag // a.IsAct W 𝒢 ∧ (a.volition W (sig 𝒢)).Over P ∧
  a.first W 𝒢 = a}

variable {W 𝒢 P} in
/-- Two ground instances that name an act, and give one act, are equal: an act has one name. -/
theorem ActOver.eq_of_same {g g' : ActOver W 𝒢 P} (h : g.1.Same W (sig 𝒢) g'.1) : g = g' :=
  Subtype.ext (g.2.2.2.symm.trans (h.first.trans g'.2.2.2))

/-- A literal at `m` holds in the local state `s` of `m`. -/
def LitAt (m : Ag) (s : LocalState Ag) (l : PLit Ag) : Prop :=
  (l.neg = false → TrueAt W (sig 𝒢) (fun _ => s) m l.atom) ∧
  (l.neg = true → ¬ TrueAt W (sig 𝒢) (fun _ => s) m l.atom)

/-- The atom `person`. -/
def personAtom {α : Type} : Atom (Tm α) := ⟨Pred.person, []⟩

/-- The act is ready at `m` in the local state `s`: `B_m` holds in `s`.
"`B_x`, the conditions of `C` on `x`, are the literals of `B` at `x`, with the literals of `person`
and of `undertook` by which R2, R3 and R4 of the Calculus hold of `x`."
Difference: none. -/
structure ReadyAt (a : Act TS Ag) (m : Ag) (s : LocalState Ag) : Prop where
  body : ∀ l ∈ a.body W, l.agent = m → LitAt W 𝒢 m s l
  r2 : undertakeAtom a.contract.text ∈ s ∨ a.Undertakes W (sig 𝒢) m a.contract.text
  /-- "`B_z` has `¬person` and `¬undertake(_)`" -/
  r3 : m ∈ a.created W → ¬ TrueAt W (sig 𝒢) (fun _ => s) m personAtom ∧ ∀ T, undertakeAtom T ∉ s
  r4 : ∀ K ∈ 𝒢, a.Undertakes W (sig 𝒢) m K.text →
    (∀ T' ∈ K.supers, undertakeAtom T' ∈ s ∨ a.Undertakes W (sig 𝒢) m T') ∧
    (m ∉ a.guards W → m ∉ a.created W → ¬ TrueAt W (sig 𝒢) (fun _ => s) m personAtom ∧
      undertakeAtom a.contract.text ∈ s)

variable {W 𝒢 P}

section
variable (hS : Setting W 𝒢)
include hS

/-- "In a configuration of a run, an agent that is not a person and has no undertaking has the empty
local state.  The first act with that agent as a participant creates it, and adds an undertaking at
it (the Calculus, Observation “First act”)."  It holds of a person too. -/
theorem empty_of_no_undertaking (r : Run W 𝒢 P) (n : ℕ) {p : Ag}
    (hu : ∀ T, undertakeAtom T ∉ (r.state n).conf p) : (r.state n).conf p = ∅ := by
  classical
  by_contra hne
  have hex : ∃ m, m < n ∧ ∃ b, r.Takes m b ∧ p ∈ b.participants W := by
    by_contra hno
    push Not at hno
    exact hne (r.conf_empty hno)
  obtain ⟨hm, b, hb, hpb⟩ := Nat.find_spec hex
  have hfirst : ∀ m, m < Nat.find hex → ∀ b, r.Takes m b → p ∉ b.participants W :=
    fun m h b h1 h2 => Nat.find_min hex h ⟨h.trans hm, b, h1, h2⟩
  have hready := (r.mayBeTaken hb).ready
  have h0 := r.conf_empty hfirst
  have hund : b.Undertakes W (sig 𝒢) p b.contract.text := (hready.r2 p hpb).resolve_left
    (fun h => by simp [Undertaken, h0] at h)
  refine hu b.contract.text (r.undertaken_mono hS (show Nat.find hex + 1 ≤ n from hm) ?_)
  rw [(r.step _ _ hb).mayBeTaken.2]
  refine (mem_produce_iff (fun _ _ _ _ => sig_not_counted_undertake hS.wf)).2 (Or.inr ?_)
  simpa [Act.Undertakes, Atom.up, undertakeAtom, textTm, Tm.map] using hund

/-- Lemma (Locality).
"An act of `𝒢` over `P` is ready in a configuration `c` of a run of `𝒢` over `P` if and only if it is
ready at each of its participants `x` in `c_x`."
Difference: none. -/
theorem locality (r : Run W 𝒢 P) (n : ℕ) (a : Act TS Ag) :
    Ready W 𝒢 (r.state n).conf a ↔
      ∀ x ∈ a.participants W, ReadyAt W 𝒢 a x ((r.state n).conf x) := by
  have hlit : ∀ (l : PLit Ag), LitAt W 𝒢 l.agent ((r.state n).conf l.agent) l ↔
      (l.neg = false → TrueAt W (sig 𝒢) (r.state n).conf l.agent l.atom) ∧
      (l.neg = true → ¬ TrueAt W (sig 𝒢) (r.state n).conf l.agent l.atom) := by
    intro l
    simp only [LitAt, trueAt_congr (W := W) (S := sig 𝒢) (c := fun _ => (r.state n).conf l.agent)
      (d := (r.state n).conf) (p := l.agent) rfl]
  have hper : ∀ x, TrueAt W (sig 𝒢) (fun _ => (r.state n).conf x) x personAtom ↔ W.person x := by
    intro x
    rw [trueAt_congr (c := fun _ => (r.state n).conf x) (d := (r.state n).conf) rfl]
    exact ⟨TrueAt.person hS.wf (r.noPerson hS.wf n), trueAt_person⟩
  constructor
  · intro h x hx
    refine ⟨?_, h.r2 x hx, fun hc => ⟨by rw [hper]; exact (h.r3 x hc).1, fun T hT => ?_⟩,
      fun K hK hu => by rw [hper]; exact h.r4 x _ hu K hK rfl⟩
    · rintro l hl rfl
      exact (hlit l).2 (h.body l hl)
    · rw [(h.r3 x hc).2] at hT; exact hT
  · intro h
    refine ⟨fun l hl => ?_, fun p hp => (h p hp).r2, fun p hp => ?_, fun p T hu K hK hT => ?_⟩
    · obtain ⟨l0, hl0, rfl⟩ := Act.mem_body.1 hl
      exact (hlit _).1 ((h _ ⟨l0.agent, Or.inr ⟨l0, hl0, rfl⟩, rfl⟩).body _ hl rfl)
    · obtain ⟨h1, h2⟩ := (h p (Act.created_subset hp)).r3 hp
      rw [hper] at h1
      exact ⟨h1, empty_of_no_undertaking hS r n h2⟩
    · subst hT
      have := (h p (Act.head_agent_mem hu)).r4 K hK hu
      rw [hper] at this
      exact this

end

/-! ## The acts of `𝒢` over `P` as a system -/

variable (W 𝒢 P)

/-- What the protocol has of the acts of `𝒢` over `P` in addition to the Calculus: the voters, the
proposer of an act with no guard, the guard that starts the agents that an act creates, and the parts
of `B_x` that the rules name.  Section 6 uses the voters alone. -/
structure Rules where
  voters : ActOver W 𝒢 P → Set P
  initiators : ActOver W 𝒢 P → Set P
  starter : ActOver W 𝒢 P → P
  proposer : ActOver W 𝒢 P → P
  condOther : ActOver W 𝒢 P → P → LocalState Ag → Prop
  condInit : ActOver W 𝒢 P → P → LocalState Ag → Prop
  condHead : ActOver W 𝒢 P → P → LocalState Ag → Prop
  unnamed : ActOver W 𝒢 P → P → Set P
  conflict : ActOver W 𝒢 P → ActOver W 𝒢 P → P → Prop

/-- The local state that the head of the act produces from `s` at `x`. -/
noncomputable def newState (a : Act TS Ag) (x : Ag) (s : LocalState Ag) : LocalState Ag :=
  Calculus.produce (sig 𝒢) (fun _ => s) (a.head W (sig 𝒢)) x

/-- What the act adds at `x` to `s`: the atoms of its head, and an atom of a counted predicate with
its new number. -/
def adds (a : Act TS Ag) (x : Ag) (s : LocalState Ag) : Set (GAtom Ag) :=
  {b | (¬ (sig 𝒢).counted b.pred ∧ (⟨false, x, b.up⟩ : GLit Ag) ∈ a.head W (sig 𝒢)) ∨
    ((sig 𝒢).counted b.pred ∧ b ∈ newState W 𝒢 a x s ∧ b ∉ s)}

/-- What the act removes at `x` from `s`: the instances of its negated atoms, and an atom of a counted
predicate whose number changes. -/
def dels (a : Act TS Ag) (x : Ag) (s : LocalState Ag) : Set (GAtom Ag) :=
  {b | (¬ (sig 𝒢).counted b.pred ∧ ∃ l ∈ a.head W (sig 𝒢), l.neg = true ∧ l.agent = x ∧
      Atom.IsInstance l.atom b) ∨
    ((sig 𝒢).counted b.pred ∧ b ∈ s ∧ b ∉ newState W 𝒢 a x s)}

/-- The acts of `𝒢` over `P`, with what the protocol reads of them. -/
noncomputable def sysOf (R : Rules W 𝒢 P) : Sys P (GAtom Ag) (Volition TS Ag) (ActOver W 𝒢 P) where
  person x := W.person x.1
  operated x := W.operated x.1
  undertaking b := ∃ T, b = undertakeAtom T
  isLocal := IsLocalState (sig 𝒢)
  loose b := (sig 𝒢).primitive b.pred ∧ ¬ (sig 𝒢).functional b.pred ∧ ¬ (sig 𝒢).counted b.pred
  parts g := {x | x.1 ∈ g.1.participants W}
  guards g := {x | x.1 ∈ g.1.guards W}
  voters := R.voters
  initiators := R.initiators
  created g := {x | x.1 ∈ g.1.created W}
  starter := R.starter
  vol g := g.1.volition W (sig 𝒢)
  proposer := R.proposer
  add g x := adds W 𝒢 g.1 x.1
  del g x := dels W 𝒢 g.1 x.1
  cond g x := ReadyAt W 𝒢 g.1 x.1
  condOther := R.condOther
  condInit := R.condInit
  condHead := R.condHead
  unnamed := R.unnamed
  conflict := R.conflict

variable {W 𝒢 P}

/-- The changes at `x` are those of `c ⊕ η`. -/
theorem newState_eq (a : Act TS Ag) (x : Ag) (s : LocalState Ag) :
    (s \ dels W 𝒢 a x s) ∪ adds W 𝒢 a x s = newState W 𝒢 a x s := by
  ext b
  by_cases hc : (sig 𝒢).counted b.pred
  · simp only [Set.mem_union, Set.mem_sdiff, dels, adds, Set.mem_ofPred_eq, hc]
    by_cases h1 : b ∈ s <;> by_cases h2 : b ∈ newState W 𝒢 a x s <;> simp [h1, h2]
  · have := mem_produce_iff (S := sig 𝒢) (c := fun _ => s) (h := a.head W (sig 𝒢)) (p := x) (A := b)
      (fun _ _ _ _ => hc)
    simp only [newState, this, Set.mem_union, Set.mem_sdiff, dels, adds, Set.mem_ofPred_eq, hc]
    push Not
    simp only [true_and, false_and, or_false]
    refine or_congr (and_congr_right fun _ => ?_) Iff.rfl
    exact ⟨fun h l hl hn ha => (h.1 trivial l hl hn ha), fun h => ⟨fun _ => h, fun h => h.elim⟩⟩

theorem sysOf_produce (R : Rules W 𝒢 P) (c : Config Ag) (g : ActOver W 𝒢 P) (x : P) :
    (sysOf W 𝒢 P R).produce (fun x => c x.1) g x =
      Calculus.produce (sig 𝒢) c (g.1.head W (sig 𝒢)) x.1 :=
  (newState_eq g.1 x.1 (c x.1)).trans (produce_congr _ rfl)

/-! ## The runs -/

/-- A state of the system is the state of `𝒢` over `P`. -/
structure SameState (s : SState P (GAtom Ag) (Volition TS Ag)) (t : State TS Ag) : Prop where
  conf : ∀ x : P, s.conf x = t.conf x.1
  wills : ∀ (x : P) i, (x, i) ∈ s.wills ↔ (x.1, i) ∈ t.wills

/-- A finite run with one more transition. -/
theorem exists_snoc (r : Run W 𝒢 P) {n : ℕ} (hn : r.label n = none) {l : Label TS Ag} {t : State TS Ag}
    (h : Step W 𝒢 P (r.state n) l t) :
    ∃ (r' : Run W 𝒢 P) (m : ℕ), r'.state m = t ∧ r'.label m = none := by
  classical
  obtain ⟨k, hk, hlt, hkn⟩ : ∃ k, r.label k = none ∧ (∀ m, m < k → r.label m ≠ none) ∧ k ≤ n := by
    have hex : ∃ m, r.label m = none := ⟨n, hn⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm, Nat.find_min' hex hn⟩
  have hst : r.state n = r.state k := (r.after_stop hk n hkn).1
  rw [hst] at h
  refine ⟨⟨fun m => if m ≤ k then r.state m else t,
    fun m => if m < k then r.label m else if m = k then some l else none, by simp [r.init], ?_, ?_⟩,
    k + 1, by simp, by simp⟩
  · intro m l' hl'
    by_cases hm : m < k
    · have h1 : m ≤ k := hm.le
      have h2 : m + 1 ≤ k := hm
      simp only [hm, ite_true] at hl'
      simp only [h1, h2, ite_true]
      exact r.step m l' hl'
    · by_cases hmk : m = k
      · subst hmk
        simp only [lt_irrefl, ite_false, ite_true, Option.some.injEq] at hl'
        subst hl'
        have h1 : ¬ m + 1 ≤ m := by omega
        simpa only [le_refl, ite_true, h1, ite_false] using h
      · simp [hm, hmk] at hl'
  · intro m hm'
    by_cases hm : m < k
    · simp only [hm, ite_true] at hm'
      exact absurd hm' (hlt m hm)
    · by_cases hmk : m = k
      · simp [hmk] at hm'
      · have h1 : ¬ m ≤ k := by omega
        have h2 : ¬ m + 1 ≤ k := by omega
        have h3 : ¬ m + 1 < k := by omega
        have h4 : m + 1 ≠ k := by omega
        simp [h1, h2, h3, h4]

section
variable (hS : Setting W 𝒢) (R : Rules W 𝒢 P)
include hS

theorem sysOf_ready {t : State TS Ag} (hr : ∃ (r : Run W 𝒢 P) (n : ℕ), r.state n = t)
    {s : SState P (GAtom Ag) (Volition TS Ag)} (h : SameState s t) (g : ActOver W 𝒢 P) :
    (sysOf W 𝒢 P R).Ready s.conf g ↔ Ready W 𝒢 t.conf g.1 := by
  obtain ⟨r, n, rfl⟩ := hr
  rw [locality hS r n g.1]
  constructor
  · intro h1 x hx
    have := h1 ⟨x, g.2.2.1.1 hx⟩ hx
    simpa [sysOf, h.conf] using this
  · intro h1 x hx
    show ReadyAt W 𝒢 g.1 x.1 (s.conf x)
    rw [h.conf]
    exact h1 x.1 hx

/-- Each state that the system reaches is a state of a run of `𝒢` over `P`. -/
theorem sysOf_reach_run {s : SState P (GAtom Ag) (Volition TS Ag)} (h : (sysOf W 𝒢 P R).Reach s) :
    ∃ (r : Run W 𝒢 P) (n : ℕ), r.label n = none ∧ SameState s (r.state n) := by
  classical
  induction h with
  | init =>
    exact ⟨⟨fun _ => .initial, fun _ => none, rfl, by simp, by simp⟩, 0, rfl, ⟨fun _ => rfl, by
      simp [SState.initial, State.initial]⟩⟩
  | step h hstep ih =>
    obtain ⟨r, n, hn, hs⟩ := ih
    suffices H : ∃ l t, Step W 𝒢 P (r.state n) l t ∧ SameState _ t by
      obtain ⟨l, t, h1, h2⟩ := H
      obtain ⟨r', m, h3, h4⟩ := exists_snoc r hn h1
      exact ⟨r', m, h4, h3 ▸ h2⟩
    have hrd := fun g => sysOf_ready hS R ⟨r, n, rfl⟩ hs g
    generalize r.state n = t at *
    cases hstep with
    | @will c w p g h1 h2 h3 =>
      refine ⟨_, ⟨t.conf, insert (p.1, g.1.volition W (sig 𝒢)) t.wills⟩, .will ⟨g.1, g.2.1, rfl, h1⟩
        g.2.2.1 (h2.imp id fun h => ⟨h.1, ?_⟩) (fun h => h3 ((hs.wills p _).2 h)),
        hs.conf, fun x i => ?_⟩
      · have h4 : (c p).Nonempty := h.2
        rw [show c p = t.conf p.1 from hs.conf p] at h4
        exact h4.ne_empty
      · have : (x, i) ∈ w ↔ (x.1, i) ∈ t.wills := hs.wills x i
        simp only [Set.mem_insert_iff, Prod.mk.injEq, this, Subtype.ext_iff]
        rfl
    | @unwill c w p i h1 =>
      refine ⟨_, ⟨t.conf, t.wills \ {(p.1, i)}⟩, .unwill ((hs.wills p _).1 h1), hs.conf, fun x j => ?_⟩
      have : (x, j) ∈ w ↔ (x.1, j) ∈ t.wills := hs.wills x j
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, this, Subtype.ext_iff]
    | @act s₁ g h1 =>
      refine ⟨_, _, .act (a := g.1) ⟨g.2.1, g.2.2.1.1, (hrd g).1 h1.ready, fun q hq => ?_⟩, ?_, ?_⟩
      · have hqP : q ∈ P := g.2.2.1.1 (Act.guards_subset (g.2.1.impIn.form hS.wf g.2.1.mem) hq)
        exact (hs.wills ⟨q, hqP⟩ _).1 (h1.willed ⟨q, hqP⟩ hq)
      · intro x
        exact (congrArg (fun c => (sysOf W 𝒢 P R).produce c g x) (funext hs.conf)).trans
          (sysOf_produce R t.conf g x)
      · intro x i
        exact and_congr (hs.wills x i) Iff.rfl

/-- Each state of a run of `𝒢` over `P` is one that the system reaches. -/
theorem sysOf_run_reach (r : Run W 𝒢 P) (n : ℕ) :
    ∃ s, (sysOf W 𝒢 P R).Reach s ∧ SameState s (r.state n) := by
  induction n with
  | zero =>
    exact ⟨_, .init, by rw [r.init]; exact ⟨fun _ => rfl, by simp [SState.initial, State.initial]⟩⟩
  | succ n ih =>
    obtain ⟨s, h, hs⟩ := ih
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ⟨s, h, hs⟩
    | some l =>
      have hov := Run.isOver hS.wf r n
      have hrec : ∀ p ∈ P, ∀ q, Records ((r.state n).conf p) q → q ∈ P := by
        intro p hp q hq
        exact records hS.wf r P n (fun _ _ b hb => Or.inl (r.mayBeTaken hb).parts) p hp q hq
      have hrd := fun g => sysOf_ready hS R ⟨r, n, rfl⟩ hs g
      have hstep := r.step n l hl
      suffices H : ∃ l s', (sysOf W 𝒢 P R).Step s l s' ∧ SameState s' (r.state (n + 1)) by
        obtain ⟨l, s', h1, h2⟩ := H
        exact ⟨s', h.step h1, h2⟩
      generalize r.state n = t at *
      generalize r.state (n + 1) = t' at *
      obtain ⟨c, w⟩ := s
      cases hstep with
      | @will c' w' p i h1 h2 h3 h4 =>
        obtain ⟨a, ha, rfl, hg, hbare⟩ : ∃ a : Act TS Ag, a.IsAct W 𝒢 ∧ a.volition W (sig 𝒢) = i ∧
            p ∈ a.guards W ∧ a.first W 𝒢 = a := by
          obtain ⟨a, ha, h5, hg⟩ := h1
          obtain ⟨h6, -, h7⟩ := Act.first_spec hS.wf ha
          exact ⟨_, h6, h7.volition ▸ h5, h7.guards ▸ hg, h7.first.symm⟩
        have hpP : p ∈ P := h2.1 (Act.guards_subset (ha.impIn.form hS.wf ha.mem) hg)
        refine ⟨_, _, .will (S := sysOf W 𝒢 P R) (p := ⟨p, hpP⟩) (g := ⟨a, ha, h2, hbare⟩) hg
          (Or.imp (id : W.person p → W.person p) (fun h => ⟨h.1, ?_⟩) h3)
          (fun h => h4 ((hs.wills ⟨p, hpP⟩ _).1 h)), hs.conf, fun x i => ?_⟩
        · rw [show c ⟨p, hpP⟩ = c' p from hs.conf _]
          exact Set.ne_empty_iff_nonempty.1 h.2
        · have : (x, i) ∈ w ↔ (x.1, i) ∈ w' := hs.wills x i
          simp only [Set.mem_insert_iff, Prod.mk.injEq, this, Subtype.ext_iff]
          rfl
      | @unwill c' w' p i h1 =>
        have hpP : p ∈ P := (hov.wills _ h1).1
        refine ⟨_, _, .unwill (p := ⟨p, hpP⟩) ((hs.wills ⟨p, hpP⟩ _).2 h1), hs.conf, fun x j => ?_⟩
        have : (x, j) ∈ w ↔ (x.1, j) ∈ w' := hs.wills x j
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, this, Subtype.ext_iff]
      | @act _ a h1 =>
        obtain ⟨b, hbact, hsame, hbare⟩ : ∃ b : Act TS Ag, b.IsAct W 𝒢 ∧ a.Same W (sig 𝒢) b ∧
            b.first W 𝒢 = b := by
          obtain ⟨h6, -, h7⟩ := Act.first_spec hS.wf h1.isAct
          exact ⟨_, h6, h7, h7.first.symm⟩
        replace h1 := hsame.mayBeTaken hbact h1
        rw [hsame.produce, hsame.volition]
        clear hsame hl
        clear a
        rename' b => a
        have hvo := h1.volition_over hS.wf hov hrec
        have hm : (sysOf W 𝒢 P R).MayBeTaken ⟨c, w⟩ ⟨a, h1.isAct, hvo, hbare⟩ :=
          ⟨(hrd ⟨a, h1.isAct, hvo, hbare⟩).2 h1.ready, fun q hq => (hs.wills q _).2 (h1.willed q.1 hq)⟩
        refine ⟨_, _, .act hm, ?_, ?_⟩
        · intro x
          show (sysOf W 𝒢 P R).produce c _ x = _
          rw [show c = fun x : P => t.conf x.1 from funext hs.conf, sysOf_produce R]
        · intro x i
          exact and_congr (hs.wills x i) Iff.rfl

end

end Grassroots.IVMAT
