/-
Volition-Guarded Multiagent Atomic Transactions, Section 4.1: Grassroots Social Networks via
Befriending and Unfriending.
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/introduction.tex (the befriend and unfriend transactions), sections/platform-sn.tex and
sections/appendix-proofs.tex.
-/
import Grassroots.VMAT.Extending

namespace Grassroots.VMAT.SG

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)

variable {Ag : Type}

/-! ## The befriend and unfriend transactions

"Each agent `p` maintains, as its local state, a finite set `c_p ⊆ P` recording the friends of
`p`; initially `c_p = ∅`." -/

/-- "Befriend: `c'_p := c_p ∪ {q}`, `c'_q := c_q ∪ {p}`, provided `q ∉ c_p` and `p ∉ c_q`."
Difference: representation.  Decision 80. -/
structure IsBefriend (p q : Ag) (t : MTrans Ag (Set Ag)) : Prop where
  ne : p ≠ q
  parts : t.parts = {p, q}
  pre : q ∉ t.src p ∧ p ∉ t.src q
  post : t.tgt p = t.src p ∪ {q} ∧ t.tgt q = t.src q ∪ {p}

/-- "Unfriend: `c'_p := c_p ∖ {q}`, `c'_q := c_q ∖ {p}`, provided `q ∈ c_p` and `p ∈ c_q`."
Difference: representation.  Decision 80. -/
structure IsUnfriend (p q : Ag) (t : MTrans Ag (Set Ag)) : Prop where
  ne : p ≠ q
  parts : t.parts = {p, q}
  pre : q ∈ t.src p ∧ p ∈ t.src q
  post : t.tgt p = t.src p \ {q} ∧ t.tgt q = t.src q \ {p}

theorem IsBefriend.symm {p q : Ag} {t : MTrans Ag (Set Ag)} (h : IsBefriend p q t) :
    IsBefriend q p t :=
  ⟨h.ne.symm, by rw [h.parts, Set.pair_comm], h.pre.symm, h.post.symm⟩

theorem IsUnfriend.symm {p q : Ag} {t : MTrans Ag (Set Ag)} (h : IsUnfriend p q t) :
    IsUnfriend q p t :=
  ⟨h.ne.symm, by rw [h.parts, Set.pair_comm], h.pre.symm, h.post.symm⟩

/-- Befriend is "guarded by `{p, q}`", and Unfriend is "guarded by `p` or `q`".
Difference: none.  Decision 80. -/
def spec (Ag : Type) : VSpec Ag (Set Ag) where
  vg := {g | ∃ p q, (IsBefriend p q g.trans ∧ g.guard = {p, q}) ∨
    (IsUnfriend p q g.trans ∧ g.guard = {p})}
  ite := ∅

/-- "With local-states function `S(P) := 2^P`."
Difference: representation.  Decision 80. -/
def localStates (Ag : Type) : LocalStates Ag (Set Ag) where
  S := fun P => {s | s ⊆ P}
  init := fun P => Set.empty_subset P
  mono := fun _ _ h _ hs => Set.Subset.trans hs h

/-- The befriend transactions of a pair, and the unfriend transactions of a pair. -/
def lab : Bool × Ag × Ag → Set (MTrans Ag (Set Ag))
  | (true, p, q) => {t | IsBefriend p q t}
  | (false, p, q) => {t | IsUnfriend p q t}

/-- "Equivalence `∼` that identifies all befriend transactions of the same pair `{p,q}` with each
other and all unfriend transactions of the same pair with each other."
Difference: reading.  Decision 79. -/
def rel : MTrans Ag (Set Ag) → MTrans Ag (Set Ag) → Prop := labelRel lab

theorem mem_TR {t : MTrans Ag (Set Ag)} : t ∈ (spec Ag).TR ↔ ∃ ℓ, t ∈ lab ℓ := by
  constructor
  · rintro ⟨g, ⟨p, q, h | h⟩, rfl⟩
    · exact ⟨(true, p, q), h.1⟩
    · exact ⟨(false, p, q), h.1⟩
  · rintro ⟨⟨_ | _, p, q⟩, h⟩
    · have h' : IsUnfriend p q t := h
      exact ⟨⟨t, {p}, by rw [h'.parts]; intro z hz; exact Or.inl hz⟩, ⟨p, q, Or.inr ⟨h', rfl⟩⟩, rfl⟩
    · have h' : IsBefriend p q t := h
      exact ⟨⟨t, {p, q}, by rw [h'.parts]⟩, ⟨p, q, Or.inl ⟨h', rfl⟩⟩, rfl⟩

theorem rel_equiv [Countable Ag] : TransEquiv (spec Ag).TR (rel (Ag := Ag)) := by
  refine labelRel_equiv lab _ (fun t => mem_TR) ?_
  rintro ⟨_ | _, p, q⟩ t t' h h'
  · have h1 : IsUnfriend p q t := h
    have h2 : IsUnfriend p q t' := h'
    rw [h1.parts, h2.parts]
  · have h1 : IsBefriend p q t := h
    have h2 : IsBefriend p q t' := h'
    rw [h1.parts, h2.parts]

theorem guard_nonempty {g : VGTrans Ag (Set Ag)} (hg : g ∈ (spec Ag).vg) : g.guard.Nonempty := by
  obtain ⟨p, q, ⟨-, h⟩ | ⟨-, h⟩⟩ := hg
  · rw [h]; exact ⟨p, Or.inl rfl⟩
  · rw [h]; exact ⟨p, rfl⟩

theorem vpSpec [Countable Ag] : VPSpec (localStates Ag) (spec Ag) (rel (Ag := Ag)) :=
  vpSpec_of_guarded rfl (fun _ hg => guard_nonempty hg) rel_equiv

/-- Definition (Grassroots Social Graph): "The grassroots social graph `SG` is the protocol over
the befriend and unfriend volition-guarded transactions of the Introduction, with local-states
function `S(P) := 2^P` and equivalence `∼`."
Difference: none. -/
abbrev SGp (Ag : Type) [Countable Ag] : Protocol Ag (AState Ag (Set Ag)) :=
  vProtocol (localStates Ag) (spec Ag) rel vpSpec

/-! ## The friends after a befriend and after an unfriend -/

section Steps
variable {P : Set Ag} {St : Set (Set Ag)} {M : Set (MTrans Ag (Set Ag))}
  {g : VGTrans Ag (Set Ag)} {c c' : AConfig Ag (Set Ag)} {a b : Ag}

theorem befriend_iff (hb : IsBefriend a b g.trans) (hm : VolMachTrans P St M rel g c c')
    (x y : Ag) : y ∈ (c' x).2 ↔ y ∈ (c x).2 ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have ha : a ∈ g.trans.parts := by rw [hb.parts]; exact Or.inl rfl
  have hb' : b ∈ g.trans.parts := by rw [hb.parts]; exact Or.inr rfl
  by_cases hxa : x = a
  · rw [hxa, hm.post a ha, hb.post.1, ← hm.pre a ha]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hb.ne
  · by_cases hxb : x = b
    · rw [hxb, hm.post b hb', hb.post.2, ← hm.pre b hb']
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
        · exact Or.inl h
        · exact absurd h.symm hb.ne
        · exact Or.inr h
    · have hx : x ∉ g.trans.parts := by
        rw [hb.parts]
        rintro (h | h)
        · exact hxa h
        · exact hxb h
      rw [← hm.mach_eq_of_not_part hx]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd h hxa
        · exact absurd h hxb

theorem unfriend_iff (hb : IsUnfriend a b g.trans) (hm : VolMachTrans P St M rel g c c')
    (x y : Ag) : y ∈ (c' x).2 ↔ y ∈ (c x).2 ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
  have ha : a ∈ g.trans.parts := by rw [hb.parts]; exact Or.inl rfl
  have hb' : b ∈ g.trans.parts := by rw [hb.parts]; exact Or.inr rfl
  by_cases hxa : x = a
  · rw [hxa, hm.post a ha, hb.post.1, ← hm.pre a ha]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, fun hh => h' hh.2, fun hh => hb.ne hh.1⟩
    · rintro ⟨h, h', -⟩
      exact ⟨h, fun hh => h' ⟨rfl, hh⟩⟩
  · by_cases hxb : x = b
    · rw [hxb, hm.post b hb', hb.post.2, ← hm.pre b hb']
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨h, fun hh => hb.ne hh.1.symm, fun hh => h' hh.2⟩
      · rintro ⟨h, -, h'⟩
        exact ⟨h, fun hh => h' ⟨rfl, hh⟩⟩
    · have hx : x ∉ g.trans.parts := by
        rw [hb.parts]
        rintro (h | h)
        · exact hxa h
        · exact hxb h
      rw [← hm.mach_eq_of_not_part hx]
      constructor
      · exact fun h => ⟨h, fun hh => hxa hh.1, fun hh => hxb hh.1⟩
      · exact fun h => h.1

end Steps

/-! ## Invariants -/

section Invariants
variable [Countable Ag]

/-- A transition of `SG(P)`: a volition change, with the machine states unchanged, or a befriend
or an unfriend.  "The graphs induced by two consecutive configurations in `r` are equal if the
step is a volition change, and otherwise differ by exactly one added or removed edge." -/
theorem graph_step {P : Set Ag} {c c' : AConfig Ag (Set Ag)}
    (hT : (c, c') ∈ ((SGp Ag).sys P).T) :
    (∀ x, (c' x).2 = (c x).2) ∨
    (∃ a b, a ≠ b ∧ b ∉ (c a).2 ∧ a ∉ (c b).2 ∧
      ∀ x y, y ∈ (c' x).2 ↔ y ∈ (c x).2 ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∨
    ∃ a b, a ≠ b ∧ b ∈ (c a).2 ∧ a ∈ (c b).2 ∧
      ∀ x y, y ∈ (c' x).2 ↔ y ∈ (c x).2 ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
  rcases hT with ⟨z, hvc⟩ | ⟨t, ⟨g, hg, -, hm⟩ | ⟨i, hi, -⟩⟩
  · left
    intro x
    by_cases hx : x = z
    · rw [hx]; exact hvc.mach.symm
    · exact (congrArg Prod.snd (hvc.others x hx)).symm
  · obtain ⟨a, b, ⟨hb, -⟩ | ⟨hb, -⟩⟩ := hg.1
    · have ha : a ∈ g.trans.parts := by rw [hb.parts]; exact Or.inl rfl
      have hb' : b ∈ g.trans.parts := by rw [hb.parts]; exact Or.inr rfl
      exact Or.inr (Or.inl ⟨a, b, hb.ne, by rw [hm.pre a ha]; exact hb.pre.1,
        by rw [hm.pre b hb']; exact hb.pre.2, befriend_iff hb hm⟩)
    · have ha : a ∈ g.trans.parts := by rw [hb.parts]; exact Or.inl rfl
      have hb' : b ∈ g.trans.parts := by rw [hb.parts]; exact Or.inr rfl
      exact Or.inr (Or.inr ⟨a, b, hb.ne, by rw [hm.pre a ha]; exact hb.pre.1,
        by rw [hm.pre b hb']; exact hb.pre.2, unfriend_iff hb hm⟩)
  · exact hi.1.elim

theorem mutuality_all {P : Set Ag} {u : ℕ → Option (AConfig Ag (Set Ag))}
    (hrun : ((SGp Ag).sys P).IsRun u) (hsafe : ((SGp Ag).sys P).Safe u) :
    ∀ k c, u k = some c → ∀ p q, q ∈ (c p).2 ↔ p ∈ (c q).2 := by
  intro k
  induction k with
  | zero =>
    intro c hc p q
    rw [hrun.2] at hc
    have := Option.some.inj hc
    subst this
    exact ⟨fun h => h.elim, fun h => h.elim⟩
  | succ k ih =>
    intro c' hc' p q
    rcases Option.eq_none_or_eq_some (u k) with hn | ⟨c, hc⟩
    · rw [hrun.1.closed k hn] at hc'
      cases hc'
    · have ih := ih c hc
      rcases graph_step (hsafe k c c' hc hc') with h | ⟨a, b, -, -, -, h⟩ | ⟨a, b, -, -, -, h⟩
      · rw [h p, h q]; exact ih p q
      · rw [h p q, h q p]
        have := ih p q
        tauto
      · rw [h p q, h q p]
        have := ih p q
        tauto

/-- Lemma (Mutuality): "Given a safe run `r` of `SG`, a configuration `c ∈ r`, and agents
`p, q ∈ P`, `q ∈ c_p ⟺ p ∈ c_q`."
Difference: widening.  Decision 81.
Implies: `u` is a safe run of `SG(P)`, `c` its configuration `k`, and `(c p).2` is the machine
state `c_p` of `p` in `c`.  By decision 81 the Lean statement is of each two agents of `P`. -/
theorem mutuality {P : Set Ag} {u : ℕ → Option (AConfig Ag (Set Ag))}
    (hrun : ((SGp Ag).sys P).IsRun u) (hsafe : ((SGp Ag).sys P).Safe u) {k : ℕ}
    {c : AConfig Ag (Set Ag)} (hc : u k = some c) {p q : Ag} (_ : p ∈ P) (_ : q ∈ P) :
    q ∈ (c p).2 ↔ p ∈ (c q).2 :=
  mutuality_all hrun hsafe k c hc p q

end Invariants

/-! ## Corollary: the grassroots social graph is volitionally grassroots -/

section Grassroots
variable [Countable Ag]

omit [Countable Ag] in
/-- "The befriend and unfriend transactions are contained … each changes the friend sets of its
two participants by adding or removing each other." -/
theorem contained : (spec Ag).Contained (localStates Ag) := by
  refine ⟨fun P g hg hparts hsrc => ⟨hg, P, hparts, subset_rfl, fun p hp => ⟨hsrc p hp, ?_⟩⟩,
    fun P i hi => hi.elim⟩
  obtain ⟨a, b, ⟨hb, -⟩ | ⟨hb, -⟩⟩ := hg
  · have ha : a ∈ g.trans.parts := by rw [hb.parts]; exact Or.inl rfl
    have hb' : b ∈ g.trans.parts := by rw [hb.parts]; exact Or.inr rfl
    have hp' : p = a ∨ p = b := by rw [hb.parts] at hp; exact hp
    rcases hp' with h | h
    · rw [h, hb.post.1]
      exact Set.union_subset (hsrc a ha) (Set.singleton_subset_iff.2 (hparts hb'))
    · rw [h, hb.post.2]
      exact Set.union_subset (hsrc b hb') (Set.singleton_subset_iff.2 (hparts ha))
  · have ha : a ∈ g.trans.parts := by rw [hb.parts]; exact Or.inl rfl
    have hb' : b ∈ g.trans.parts := by rw [hb.parts]; exact Or.inr rfl
    have hp' : p = a ∨ p = b := by rw [hb.parts] at hp; exact hp
    rcases hp' with h | h
    · rw [h, hb.post.1]
      exact Set.Subset.trans Set.sdiff_subset (hsrc a ha)
    · rw [h, hb.post.2]
      exact Set.Subset.trans Set.sdiff_subset (hsrc b hb')

/-- "By Corollary (Guarded Obliviousness), `SG` is oblivious." -/
theorem oblivious : (SGp Ag).Oblivious :=
  guarded_oblivious vpSpec contained (fun _ hg _ => guard_nonempty hg)

/-- "The befriend, which changes the local states of both `p` and `q` and takes `c_p` to
`c_p ∪ {q} ∉ S({p})`, and is therefore an interaction between `p` and `q`." -/
theorem befriend_interaction {Q : Set Ag} {a b : Ag} {g : VGTrans Ag (Set Ag)}
    {c c' : AConfig Ag (Set Ag)} (hg : g ∈ ((spec Ag).restrictTo (localStates Ag) Q).vg)
    (hb : IsBefriend a b g.trans)
    (hm : VolMachTrans Q ((localStates Ag).S Q) ((spec Ag).restrictTo (localStates Ag) Q).TR rel
      g c c') : (SGp Ag).Interaction Q a b (c, c') := by
  have ha : a ∈ g.trans.parts := by rw [hb.parts]; exact Or.inl rfl
  have hb' : b ∈ g.trans.parts := by rw [hb.parts]; exact Or.inr rfl
  have h1 : b ∈ (c' a).2 := (befriend_iff hb hm a b).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h2 : a ∈ (c' b).2 := (befriend_iff hb hm b a).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
  refine interaction_of vpSpec (Or.inr ⟨g.trans, Or.inl ⟨g, hg, rfl, hm⟩⟩) (hm.parts ha)
    (hm.parts hb') hb.ne ?_ ?_ ?_
  · intro he
    rw [← he, hm.pre a ha] at h1
    exact hb.pre.1 h1
  · intro he
    rw [← he, hm.pre b hb'] at h2
    exact hb.pre.2 h2
  · intro hs
    exact hb.ne (hs h1).symm

/-- "A befriend of `p` and `q` is an interaction between `P` and `P'` and is the only transaction
that puts `q` in `c_p`": with no interaction between `P` and `P'`, no agent of the one has a
friend of the other. -/
theorem no_cross {Q P P' : Set Ag} {u : ℕ → Option (AConfig Ag (Set Ag))}
    (hrun : ((SGp Ag).sys Q).IsRun u) (hsafe : ((SGp Ag).sys Q).Safe u) (n : ℕ)
    (hno : ∀ m, m < n → ¬ (SGp Ag).InteractsAt Q P P' u m) :
    ∀ k, k ≤ n → ∀ c, u k = some c → ∀ x, x ∈ P → ∀ y, y ∈ P' →
      y ∉ (c x).2 ∧ x ∉ (c y).2 := by
  intro k
  induction k with
  | zero =>
    intro _ c hc x _ y _
    rw [hrun.2] at hc
    have := Option.some.inj hc
    subst this
    exact ⟨fun h => h.elim, fun h => h.elim⟩
  | succ k ih =>
    intro hk c' hc' x hx y hy
    rcases Option.eq_none_or_eq_some (u k) with hn | ⟨c, hc⟩
    · rw [hrun.1.closed k hn] at hc'
      cases hc'
    · have ih := ih (by omega) c hc x hx y hy
      rcases hsafe k c c' hc hc' with ⟨z, hvc⟩ | ⟨t, ⟨g, hg, -, hm⟩ | ⟨i, hi, -⟩⟩
      · have hmach : ∀ w, (c w).2 = (c' w).2 := by
          intro w
          by_cases hw : w = z
          · rw [hw]; exact hvc.mach
          · exact congrArg Prod.snd (hvc.others w hw)
        rw [← hmach x, ← hmach y]
        exact ih
      · obtain ⟨a, b, ⟨hb, -⟩ | ⟨hb, -⟩⟩ := hg.1
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases (befriend_iff hb hm x y).1 h with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
            · exact ih.1 h
            · exact hno k (by omega) ⟨c, c', hc, hc', a, hxa ▸ hx, b, hyb ▸ hy,
                befriend_interaction hg hb hm⟩
            · exact hno k (by omega) ⟨c, c', hc, hc', b, hxb ▸ hx, a, hya ▸ hy,
                befriend_interaction hg hb.symm hm⟩
          · rcases (befriend_iff hb hm y x).1 h with h | ⟨hya, hxb⟩ | ⟨hyb, hxa⟩
            · exact ih.2 h
            · exact hno k (by omega) ⟨c, c', hc, hc', b, hxb ▸ hx, a, hya ▸ hy,
                befriend_interaction hg hb.symm hm⟩
            · exact hno k (by omega) ⟨c, c', hc, hc', a, hxa ▸ hx, b, hyb ▸ hy,
                befriend_interaction hg hb hm⟩
        · exact ⟨fun h => ih.1 ((unfriend_iff hb hm x y).1 h).1,
            fun h => ih.2 ((unfriend_iff hb hm y x).1 h).1⟩
      · exact hi.1.elim

open Classical in
/-- The befriend transaction of `p` and `q` with the friends `sp` of `p` and `sq` of `q`. -/
noncomputable def befriendT (p q : Ag) (sp sq : Set Ag) (hq : q ∉ sp) : MTrans Ag (Set Ag) where
  parts := {p, q}
  src := fun z => if z = p then sp else if z = q then sq else default
  tgt := fun z => if z = p then sp ∪ {q} else if z = q then sq ∪ {p} else default
  finite := Set.toFinite _
  nonempty := ⟨p, Or.inl rfl⟩
  src_out := fun z hz => by
    have h1 : z ≠ p := fun e => hz (Or.inl e)
    have h2 : z ≠ q := fun e => hz (Or.inr e)
    simp only [h1, h2, ↓reduceIte]
  tgt_out := fun z hz => by
    have h1 : z ≠ p := fun e => hz (Or.inl e)
    have h2 : z ≠ q := fun e => hz (Or.inr e)
    simp only [h1, h2, ↓reduceIte]
  ne := fun he => hq (by
    have := congrFun he p
    simp only [↓reduceIte] at this
    rw [this]
    exact Or.inr rfl)

omit [Countable Ag] in
theorem befriendT_is {p q : Ag} {sp sq : Set Ag} (hpq : p ≠ q) (hq : q ∉ sp) (hp : p ∉ sq) :
    IsBefriend p q (befriendT p q sp sq hq) := by
  have h1 : (befriendT p q sp sq hq).src p = sp := by simp [befriendT]
  have h2 : (befriendT p q sp sq hq).src q = sq := by simp [befriendT, hpq.symm]
  have h3 : (befriendT p q sp sq hq).tgt p = sp ∪ {q} := by simp [befriendT]
  have h4 : (befriendT p q sp sq hq).tgt q = sq ∪ {p} := by simp [befriendT, hpq.symm]
  exact ⟨hpq, rfl, ⟨by rw [h1]; exact hq, by rw [h2]; exact hp⟩, by rw [h1, h3], by rw [h2, h4]⟩

/-- "Extend `r̂` by a volition change of `p` adding `[befriend(p,q)]`, one of `q` adding it, and
the befriend …  Thus `SG` is oblivious and interactive, hence grassroots." -/
theorem interactive : (SGp Ag).IsInteractive := by
  apply Protocol.interactive_of_extend
  intro Q P P' _ hP hP' hPn hP'n hd u n c hrun hsafe hn hend hno
  obtain ⟨p, hp⟩ := hPn
  obtain ⟨q, hq⟩ := hP'n
  have hpq : p ≠ q := fun he => Set.disjoint_left.1 hd hp (he ▸ hq)
  have hnc := no_cross hrun hsafe n (fun m _ hI => hno ⟨m, hI⟩) n le_rfl c hn p hp q hq
  have hc := vmSys_agentConfig (vpSpec.valid Q) hrun hsafe n c hn
  have hb : IsBefriend p q (befriendT p q (c p).2 (c q).2 hnc.1) := befriendT_is hpq hnc.1 hnc.2
  have hpm : p ∈ (befriendT p q (c p).2 (c q).2 hnc.1).parts := Or.inl rfl
  have hqm : q ∈ (befriendT p q (c p).2 (c q).2 hnc.1).parts := Or.inr rfl
  have hsp : (befriendT p q (c p).2 (c q).2 hnc.1).src p = (c p).2 := by simp [befriendT]
  have hsq : (befriendT p q (c p).2 (c q).2 hnc.1).src q = (c q).2 := by
    simp [befriendT, hpq.symm]
  have hcp : (c p).2 ⊆ Q := hc.mach p (hP hp)
  have hcq : (c q).2 ⊆ Q := hc.mach q (hP' hq)
  have hg : (⟨befriendT p q (c p).2 (c q).2 hnc.1, {p, q}, subset_rfl⟩ : VGTrans Ag (Set Ag)) ∈
      ((spec Ag).restrictTo (localStates Ag) Q).vg := by
    refine ⟨⟨p, q, Or.inl ⟨hb, rfl⟩⟩, Q, ?_, subset_rfl, ?_⟩
    · intro z hz
      rcases (show z = p ∨ z = q from hz) with h | h
      · rw [h]; exact hP hp
      · rw [h]; exact hP' hq
    · intro z hz
      rcases (show z = p ∨ z = q from hz) with h | h
      · rw [h]
        refine ⟨by rw [hsp]; exact hcp, ?_⟩
        rw [hb.post.1, hsp]
        exact Set.union_subset hcp (Set.singleton_subset_iff.2 (hP' hq))
      · rw [h]
        refine ⟨by rw [hsq]; exact hcq, ?_⟩
        rw [hb.post.2, hsq]
        exact Set.union_subset hcq (Set.singleton_subset_iff.2 (hP hp))
  have hen : (⟨befriendT p q (c p).2 (c q).2 hnc.1, {p, q}, subset_rfl⟩ :
      VGTrans Ag (Set Ag)).MachineEnabled c := by
    intro z hz
    rcases (show z = p ∨ z = q from hz) with h | h
    · rw [h]; exact hsp.symm
    · rw [h]; exact hsq.symm
  obtain ⟨u', n', c₂, c₃, hrun', hsafe', hpre', h1, h2, h3, -, hvm⟩ :=
    will_and_take vpSpec hg hrun hsafe hn hend hen
  exact ⟨u', hrun', hsafe', ⟨n' + 2, fun m hm => hrun'.1.closed.of_le h3 hm⟩, hpre', n', c₂, c₃,
    h1, h2, p, hp, q, hq, befriend_interaction hg hb hvm⟩

/-- "The first interaction … is therefore a befriend or an unfriend between an agent of `P` and
one of `P'`.  An unfriend of `p ∈ P` and `q ∈ P'` requires `q ∈ c_p`, an existing friendship that
only an earlier befriend of `p` and `q`, itself an interaction, can create; so the first
interaction is not an unfriend.  It is therefore a befriend, guarded by both its participants." -/
theorem firstInteractionsWilled : FirstInteractionsWilled (vpSpec (Ag := Ag)) := by
  intro P P' _ _ _ _ _ u hrun hsafe n hfirst s s' hs hs'
  obtain ⟨⟨s0, s0', h0, h0', x, hx, y, hy, hI⟩, hbefore⟩ := hfirst
  rw [hs] at h0
  rw [hs'] at h0'
  have e0 := Option.some.inj h0
  have e0' := Option.some.inj h0'
  subst e0 e0'
  rcases interaction_vmt vpSpec hI with ⟨g, hg, hm, hxg, hyg⟩ | ⟨i, hi⟩
  · have hnc := no_cross hrun hsafe n hbefore n le_rfl s hs x hx y hy
    have hxy : x ≠ y := hI.2.2.2.1
    obtain ⟨a, b, ⟨hb, hgd⟩ | ⟨hb, hgd⟩⟩ := hg.1
    · refine ⟨g, hg, hm, ⟨x, ?_, hx⟩, ⟨y, ?_, hy⟩⟩
      · rw [hgd, ← hb.parts]; exact hxg
      · rw [hgd, ← hb.parts]; exact hyg
    · exfalso
      have ha : a ∈ g.trans.parts := by rw [hb.parts]; exact Or.inl rfl
      have hb' : b ∈ g.trans.parts := by rw [hb.parts]; exact Or.inr rfl
      rw [hb.parts] at hxg hyg
      rcases (show x = a ∨ x = b from hxg) with hxa | hxb
      · rcases (show y = a ∨ y = b from hyg) with hya | hyb
        · exact hxy (hxa.trans hya.symm)
        · apply hnc.1
          rw [hxa, hyb, hm.pre a ha]
          exact hb.pre.1
      · rcases (show y = a ∨ y = b from hyg) with hya | hyb
        · apply hnc.1
          rw [hxb, hya, hm.pre b hb']
          exact hb.pre.2
        · exact hxy (hxb.trans hyb.symm)
  · exact hi.elim

/-- Corollary: "The grassroots social graph `SG` is volitionally grassroots."
Difference: reading.  Decision 78.
Implies: `vpSpec` is what Definition (Volitional Transactions-Based Protocol) assumes, of the
grassroots social graph, and `VolitionallyGrassroots vpSpec` is Definition (Volitionally
Grassroots) of its protocol `SG`.  The agents are countably many, by decision 78. -/
theorem volitionallyGrassroots : VolitionallyGrassroots (vpSpec (Ag := Ag)) :=
  volitionallyGrassroots_of_grassroots _ ⟨oblivious, interactive⟩ firstInteractionsWilled

end Grassroots

end Grassroots.VMAT.SG
