/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 3 (Conflicts): Definition
(Conflict) and Lemma (Acts that do not Conflict).
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi.tex and
sections/cvgi-correct.tex.
-/
import Grassroots.Calculus.NoGuard
import Grassroots.IVMAT.Check

namespace Grassroots.IVMAT

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} (W : World TS Ag) (𝒢 : Set (Contract TS)) (P : Set Ag)

/-- "Two atoms of a counted predicate that differ only in the number are one atom here."
Difference: none. -/
def OneAtom (b b' : GAtom Ag) : Prop :=
  b = b' ∨ ((sig 𝒢).counted b.pred ∧ b.pred = b'.pred ∧
    ∃ ts u u', b.args = ts ++ [u] ∧ b'.args = ts ++ [u'])

/-- "It changes the atoms that it adds or removes."
Difference: none. -/
def ChangesAt (a : Act TS Ag) (m : Ag) (b : GAtom Ag) : Prop := AddsAt W 𝒢 a m b ∨ RemovesAt W 𝒢 a m b

/-- "one of three holds of the other.  It changes `s` at `x`, it requires or forbids at `x` an atom that `s` is
an instance of, or it derives from the predicate of `s` at `x`."
Difference: none. -/
def Concerns (a : Act TS Ag) (m : Ag) (b : GAtom Ag) : Prop :=
  (∃ b', OneAtom 𝒢 b b' ∧ (ChangesAt W 𝒢 a m b' ∨
    ∃ u, (Requires W 𝒢 a m u ∨ Forbids W 𝒢 a m u) ∧ Atom.IsInstance u b')) ∨ DerivesFrom W 𝒢 a m b.pred

/-- Definition (Conflict).  "Two acts conflict at a participant `x` of both if they have the same volition, or if
one of them changes an atom `s` at `x` and one of three holds of the other."
Difference: none. -/
def Conflicts (a b : Act TS Ag) (m : Ag) : Prop :=
  m ∈ a.participants W ∧ m ∈ b.participants W ∧ (a.volition W (sig 𝒢) = b.volition W (sig 𝒢) ∨
    ∃ s, (ChangesAt W 𝒢 a m s ∧ Concerns W 𝒢 b m s) ∨ (ChangesAt W 𝒢 b m s ∧ Concerns W 𝒢 a m s))

variable {W 𝒢 P}

theorem Conflicts.symm {a b : Act TS Ag} {m : Ag} (h : Conflicts W 𝒢 a b m) : Conflicts W 𝒢 b a m :=
  ⟨h.2.1, h.1, h.2.2.imp Eq.symm fun ⟨s, h⟩ => ⟨s, h.symm⟩⟩

theorem OneAtom.symm {b c : GAtom Ag} (h : OneAtom 𝒢 b c) : OneAtom 𝒢 c b := by
  rcases h with rfl | ⟨h1, h2, ts, u, u', h3, h4⟩
  · exact .inl rfl
  · exact .inr ⟨h2 ▸ h1, h2.symm, ts, u', u, h4, h3⟩

theorem OneAtom.trans {b c d : GAtom Ag} (h : OneAtom 𝒢 b c) (h' : OneAtom 𝒢 c d) : OneAtom 𝒢 b d := by
  rcases h with rfl | ⟨h1, h2, ts, u, u', h3, h4⟩
  · exact h'
  rcases h' with rfl | ⟨-, k2, ts', v, v', k3, k4⟩
  · exact .inr ⟨h1, h2, ts, u, u', h3, h4⟩
  · obtain ⟨rfl, -⟩ := append_singleton_inj (h4.symm.trans k3)
    exact .inr ⟨h1, h2.trans k2, ts, u, v', h3, k4⟩

theorem OneAtom.pred {b c : GAtom Ag} (h : OneAtom 𝒢 b c) : b.pred = c.pred := by
  rcases h with rfl | ⟨-, h, -⟩
  · rfl
  · exact h

/-- The atom of a head literal that counts at `c` is one with `c`. -/
theorem CountsAt.one {l : Atom (Tm (Option Ag))} {c : GAtom Ag} {n m : ℤ} (h : CountsAt (sig 𝒢) l c n m) :
    ∃ b : GAtom Ag, l = b.up ∧ OneAtom 𝒢 c b ∧ ∀ k, OneAtom 𝒢 c (c.setLast k) := by
  obtain ⟨h1, h2, ts, h3, h4⟩ := h
  refine ⟨⟨l.pred, ts ++ [Tm.const (.int n)]⟩, ?_, .inr ⟨h2 ▸ h1, h2, ts, _, _, h4, rfl⟩, fun k =>
    .inr ⟨h2 ▸ h1, rfl, ts, _, Tm.const (.int k), h4, by simp [Atom.setLast, h4]⟩⟩
  obtain ⟨p, as⟩ := l
  simp only at h3
  simp [Atom.up, h3, Tm.map]

/-- An atom that an act changes in a local state is one that it changes by Definition (Adds, Removes, Changes,
Derives From). -/
theorem changes_at {a : Act TS Ag} {x : Ag} {s : LocalState Ag} {b : GAtom Ag}
    (h : b ∈ adds W 𝒢 a x s ∪ dels W 𝒢 a x s) : ∃ b', OneAtom 𝒢 b b' ∧ ChangesAt W 𝒢 a x b' := by
  classical
  have cnt : ∀ {l : GLit Ag} {c : GAtom Ag} {n m : ℤ}, l ∈ a.head W (sig 𝒢) → l.agent = x →
      CountsAt (sig 𝒢) l.atom c n m → ∃ b', OneAtom 𝒢 c b' ∧ ChangesAt W 𝒢 a x b' := by
    intro l c n m hl hag hc
    obtain ⟨b', h1, h2, -⟩ := CountsAt.one hc
    refine ⟨b', h2, ?_⟩
    obtain ⟨neg, ag, at_⟩ := l
    simp only at hag h1
    subst hag h1
    cases neg with
    | false => exact .inl hl
    | true => exact .inr ⟨_, hl, rfl, rfl, Atom.isInstance_up b'⟩
  have cnt' : ∀ {l : GLit Ag} {c : GAtom Ag} {n m k : ℤ}, l ∈ a.head W (sig 𝒢) → l.agent = x →
      CountsAt (sig 𝒢) l.atom c n m → ∃ b', OneAtom 𝒢 (c.setLast k) b' ∧ ChangesAt W 𝒢 a x b' := by
    intro l c n m k hl hag hc
    obtain ⟨b', h1, h2⟩ := cnt hl hag hc
    obtain ⟨-, -, -, h3⟩ := CountsAt.one hc
    exact ⟨b', (h3 k).symm.trans h1, h2⟩
  rcases h with (⟨-, h⟩ | ⟨-, h, h'⟩) | (⟨-, h⟩ | ⟨-, h, h'⟩)
  · exact ⟨b, .inl rfl, .inl h⟩
  · rcases h with ⟨⟨h, -⟩ | ⟨l, hl, -, hag, c, -, n, m, hc, -, rfl⟩, -⟩ | ⟨l, hl, hn, hag, he, -⟩ |
      ⟨l, hl, -, hag, c, -, n, m, hc, rfl⟩
    · exact absurd h h'
    · exact cnt' hl hag hc
    · obtain ⟨neg, ag, at_⟩ := l
      simp only at hn hag he
      subst hn hag he
      exact ⟨b, .inl rfl, .inl hl⟩
    · exact cnt' hl hag hc
  · exact ⟨b, .inl rfl, .inr h⟩
  · by_contra hno
    refine h' (.inl ⟨.inl ⟨h, fun l hl hn hag => ⟨fun hi => ?_, fun n m hc => hno (cnt hl hag hc)⟩⟩,
      fun l hl hn hag n m hc => hno (cnt hl hag hc)⟩)
    exact hno ⟨b, .inl rfl, .inr ⟨l, hl, hn, hag, hi⟩⟩

/-- Whether an atom is in the new local state depends only on the atoms that are one with it. -/
theorem newState_one {a : Act TS Ag} {x : Ag} {s s' : LocalState Ag} {b : GAtom Ag}
    (h : ∀ c, OneAtom 𝒢 b c → (c ∈ s → c ∈ s') ∧ (c ∈ s' → c ∈ s)) (hb : b ∈ newState W 𝒢 a x s) :
    b ∈ newState W 𝒢 a x s' := by
  have rem : ∀ {s s' : LocalState Ag}, (∀ c, OneAtom 𝒢 b c → (c ∈ s → c ∈ s') ∧ (c ∈ s' → c ∈ s)) →
      ∀ c, OneAtom 𝒢 b c → c ∈ remove (sig 𝒢) (a.head W (sig 𝒢)) x s →
        c ∈ remove (sig 𝒢) (a.head W (sig 𝒢)) x s' := by
    rintro s s' h c hc (⟨h1, h2⟩ | ⟨l, hl, hn, hag, d, hd, n, m, hct, hlt, rfl⟩)
    · exact .inl ⟨(h c hc).1 h1, h2⟩
    · obtain ⟨-, -, -, h3⟩ := CountsAt.one hct
      exact .inr ⟨l, hl, hn, hag, d, (h d (hc.trans (h3 _).symm)).1 hd, n, m, hct, hlt, rfl⟩
  have r1 := rem h
  have r2 := rem (s := s') (s' := s) fun c hc => (h c hc).symm
  rcases hb with ⟨h1, h2⟩ | ⟨l, hl, hn, hag, he, hc⟩ | ⟨l, hl, hn, hag, d, hd, n, m, hct, rfl⟩
  · exact .inl ⟨r1 b (.inl rfl) h1, h2⟩
  · refine .inr (.inl ⟨l, hl, hn, hag, he, fun hk c hcs n m hct => hc hk c (r2 c ?_ hcs) n m hct⟩)
    obtain ⟨b', h1, h2, -⟩ := CountsAt.one hct
    rw [Atom.up_injective (he.symm.trans h1)]
    exact h2.symm
  · obtain ⟨-, -, -, h3⟩ := CountsAt.one hct
    exact .inr (.inr ⟨l, hl, hn, hag, d, r1 d (h3 _).symm hd, n, m, hct, rfl⟩)

/-- Lemma (Acts that do not Conflict), item 2: "An act that does not conflict with `g` at `x` changes no atom
there that `g` changes there."
Difference: none. -/
theorem not_changes_of_not_conflicts {g g' : Act TS Ag} {x : Ag} (hx : x ∈ g.participants W)
    (hx' : x ∈ g'.participants W) (hn : ¬ Conflicts W 𝒢 g' g x) {s s' : LocalState Ag} {b : GAtom Ag}
    (h : b ∈ adds W 𝒢 g' x s ∪ dels W 𝒢 g' x s) : b ∉ adds W 𝒢 g x s' ∪ dels W 𝒢 g x s' := by
  intro h'
  obtain ⟨c, h1, h2⟩ := changes_at h
  obtain ⟨d, h3, h4⟩ := changes_at h'
  exact hn ⟨hx', hx, .inr ⟨c, .inl ⟨h2, .inl ⟨d, h1.symm.trans h3, .inl h4⟩⟩⟩⟩

/-- An atom that `g` does not concern: some act that does not conflict with `g` changes it. -/
theorem not_concerns {g g' : Act TS Ag} {x : Ag} (hx : x ∈ g.participants W)
    (hx' : x ∈ g'.participants W) (hn : ¬ Conflicts W 𝒢 g' g x) {t : LocalState Ag} {b : GAtom Ag}
    (h : b ∈ adds W 𝒢 g' x t ∪ dels W 𝒢 g' x t) : ¬ Concerns W 𝒢 g x b := by
  obtain ⟨c, h1, h2⟩ := changes_at h
  rintro (⟨d, h3, h4⟩ | h3)
  · exact hn ⟨hx', hx, .inr ⟨c, .inl ⟨h2, .inl ⟨d, h1.symm.trans h3, h4⟩⟩⟩⟩
  · exact hn ⟨hx', hx, .inr ⟨c, .inl ⟨h2, .inr (h1.pred ▸ h3)⟩⟩⟩

/-- An atom that `g` requires or forbids is true with `s` if and only if it is with `s'`, where `g` concerns no
atom in which they differ. -/
theorem trueWith_congr {g : Act TS Ag} {x : Ag} {s s' : LocalState Ag}
    (h : ∀ b, ¬ (b ∈ s ↔ b ∈ s') → ¬ Concerns W 𝒢 g x b) {u : PatAtom Ag}
    (hu : Requires W 𝒢 g x u ∨ Forbids W 𝒢 g x u) : TrueWith W 𝒢 x s u ↔ TrueWith W 𝒢 x s' u := by
  have key : ∀ {s s' : LocalState Ag}, (∀ b, ¬ (b ∈ s ↔ b ∈ s') → ¬ Concerns W 𝒢 g x b) →
      TrueWith W 𝒢 x s u → TrueWith W 𝒢 x s' u := by
    rintro s s' h (⟨b, hb, hi⟩ | ⟨hk, b, hb, hp, ts, us, n, m, h1, h2, h3, h4⟩)
    · refine .inl ⟨b, hb.imp (fun hb => ?_) id, hi⟩
      by_contra hb'
      exact h b (fun e => hb' (e.1 hb)) (.inl ⟨b, .inl rfl, .inr ⟨u, hu, hi⟩⟩)
    · refine .inr ⟨hk, b, hb.imp (fun hb => ?_) id, hp, ts, us, n, m, h1, h2, h3, h4⟩
      by_contra hb'
      refine h b (fun e => hb' (e.1 hb)) (.inl ⟨⟨b.pred, us ++ [Tm.const (.int n)]⟩,
        .inr ⟨hp ▸ hk, rfl, us, _, _, h2, rfl⟩, .inr ⟨u, hu, hp, ?_⟩⟩)
      rw [h1]
      have h5 : Tm.IsInstance (Tm.const (.int n)) (Tm.const (.int n) : Tm Ag) := by
        simpa [Tm.map] using Tm.isInstance_map_some (Tm.const (.int n) : Tm Ag)
      exact List.rel_append h3 (.cons h5 .nil)
  exact ⟨key h, key fun b hb => h b fun e => hb e.symm⟩

/-- Lemma (Acts that do not Conflict), item 1: "Let `s` and `s′` be local states such that some act that does
not conflict with `g` at `x` changes there each atom in which they differ.  Then `g` is ready at `x` in `s` if and
only if it is ready at `x` in `s′`."
Difference: none. -/
theorem ready_iff_of_not_concerns (hS : Setting W 𝒢) {g : Act TS Ag} {x : Ag} (hx : x ∈ g.participants W)
    {s s' : LocalState Ag} (h : ∀ b, ¬ (b ∈ s ↔ b ∈ s') → ¬ Concerns W 𝒢 g x b) :
    ReadyAt W 𝒢 g x s ↔ ReadyAt W 𝒢 g x s' := by
  rw [conditions hS.wf hx, conditions hS.wf hx]
  refine and_congr (and_congr ?_ ?_) ?_
  · exact forall₂_congr fun u hu => trueWith_congr h (.inl hu)
  · exact forall₂_congr fun u hu => not_congr (trueWith_congr h (.inr hu))
  · refine forall₂_congr fun l hl => forall₂_congr fun hag hn => ?_
    have h1 := litAt_union (𝒢 := 𝒢) (a := g) (m := x) (s := s) (D := s' \ s) hS
      (fun d hd hf => h d (fun e => hd.2 (e.2 hd.1)) (.inr hf)) hl hag hn
    have h2 := litAt_union (𝒢 := 𝒢) (a := g) (m := x) (s := s') (D := s \ s') hS
      (fun d hd hf => h d (fun e => hd.2 (e.1 hd.1)) (.inr hf)) hl hag hn
    rw [← h1, ← h2, Set.union_sdiff_self, Set.union_sdiff_self, Set.union_comm]

/-- What an act changes is the same in two local states that differ only in atoms that it does not concern. -/
theorem changes_same {g : Act TS Ag} {x : Ag} {s s' : LocalState Ag}
    (h : ∀ b, ¬ (b ∈ s ↔ b ∈ s') → ¬ Concerns W 𝒢 g x b) :
    adds W 𝒢 g x s = adds W 𝒢 g x s' ∧ dels W 𝒢 g x s = dels W 𝒢 g x s' := by
  have key : ∀ {s s' : LocalState Ag}, (∀ b, ¬ (b ∈ s ↔ b ∈ s') → ¬ Concerns W 𝒢 g x b) →
      ∀ b ∈ adds W 𝒢 g x s ∪ dels W 𝒢 g x s, ∀ c, OneAtom 𝒢 b c → (c ∈ s → c ∈ s') ∧ (c ∈ s' → c ∈ s) := by
    intro s s' h b hb c hc
    obtain ⟨d, h1, h2⟩ := changes_at hb
    have := not_not.1 fun e => h c e (.inl ⟨d, hc.symm.trans h1, .inl h2⟩)
    exact ⟨this.1, this.2⟩
  have add : ∀ {s s' : LocalState Ag}, (∀ b, ¬ (b ∈ s ↔ b ∈ s') → ¬ Concerns W 𝒢 g x b) →
      adds W 𝒢 g x s ⊆ adds W 𝒢 g x s' := by
    intro s s' h b hb
    have k := key h b (.inl hb)
    rcases hb with hb | ⟨h1, h2, h3⟩
    · exact .inl hb
    · exact .inr ⟨h1, newState_one k h2, fun e => h3 ((k b (.inl rfl)).2 e)⟩
  have del : ∀ {s s' : LocalState Ag}, (∀ b, ¬ (b ∈ s ↔ b ∈ s') → ¬ Concerns W 𝒢 g x b) →
      dels W 𝒢 g x s ⊆ dels W 𝒢 g x s' := by
    intro s s' h b hb
    have k := key h b (.inr hb)
    rcases hb with hb | ⟨h1, h2, h3⟩
    · exact .inl hb
    · exact .inr ⟨h1, (k b (.inl rfl)).1 h2, fun e => h3 (newState_one (fun c hc => (k c hc).symm) e)⟩
  have h' : ∀ b, ¬ (b ∈ s' ↔ b ∈ s) → ¬ Concerns W 𝒢 g x b := fun b hb => h b fun e => hb e.symm
  exact ⟨(add h).antisymm (add h'), (del h).antisymm (del h')⟩

/-! ## The conflicts by the atoms that an act requires, and by an atom of which one removes an instance -/

variable (𝒢) in
/-- `b` is an instance of `u`, where "two atoms of a counted predicate that differ only in the number are one
atom". -/
def InstOne (u : PatAtom Ag) (b : GAtom Ag) : Prop :=
  ∃ b', OneAtom 𝒢 b b' ∧ Atom.IsInstance u b'

/-- An atom that makes `u` true is an instance of it. -/
theorem instOne_of_trueIn {u : PatAtom Ag} {b : GAtom Ag} (h : TrueIn (sig 𝒢) {b} u) : InstOne 𝒢 u b := by
  rcases h with ⟨c, hc, h⟩ | ⟨hk, c, hc, hp, ts, us, n, m, h1, h2, h3, h4⟩ <;> obtain rfl : c = b := hc
  · exact ⟨_, .inl rfl, h⟩
  · refine ⟨⟨c.pred, us ++ [Tm.const (.int n)]⟩, .inr ⟨hp ▸ hk, rfl, us, _, _, h2, rfl⟩, hp, ?_⟩
    rw [h1]
    have h5 : Tm.IsInstance (Tm.const (.int n)) (Tm.const (.int n) : Tm Ag) := by
      simpa [Tm.map] using Tm.isInstance_map_some (Tm.const (.int n) : Tm Ag)
    exact List.rel_append h3 (.cons h5 .nil)

/-- An act that changes an instance of an atom that `g` requires conflicts with `g`. -/
theorem conflicts_of_requires {g g' : Act TS Ag} {x : Ag} (hx : x ∈ g.participants W)
    (hx' : x ∈ g'.participants W) {u : PatAtom Ag} (hu : Requires W 𝒢 g x u) {b : GAtom Ag}
    (hb : TrueIn (sig 𝒢) {b} u) {s : LocalState Ag} (h : b ∈ adds W 𝒢 g' x s ∪ dels W 𝒢 g' x s) :
    Conflicts W 𝒢 g' g x := by
  obtain ⟨c, h1, h2⟩ := changes_at h
  obtain ⟨d, h3, h4⟩ := instOne_of_trueIn hb
  exact ⟨hx', hx, .inr ⟨c, .inl ⟨h2, .inl ⟨d, h1.symm.trans h3, .inr ⟨u, .inl hu, h4⟩⟩⟩⟩⟩

/-- An act that changes an atom of a predicate from which `g` derives conflicts with `g`. -/
theorem conflicts_of_derives {g g' : Act TS Ag} {x : Ag} (hx : x ∈ g.participants W)
    (hx' : x ∈ g'.participants W) {b : GAtom Ag} (hu : DerivesFrom W 𝒢 g x b.pred) {s : LocalState Ag}
    (h : b ∈ adds W 𝒢 g' x s ∪ dels W 𝒢 g' x s) : Conflicts W 𝒢 g' g x := by
  obtain ⟨c, h1, h2⟩ := changes_at h
  exact ⟨hx', hx, .inr ⟨c, .inl ⟨h2, .inr (h1.pred ▸ hu)⟩⟩⟩

theorem isInstance_const {y : Tm (Option Ag)} {k : Const} (h : Tm.IsInstance y (Tm.const k)) :
    y = Tm.leaf none ∨ y = Tm.const k := by
  obtain ⟨r, rfl, h⟩ := h
  cases r with
  | leaf a =>
    cases a with
    | inl a => simp at h
    | inr t => left; simp [Tm.map]
  | const c => right; simp at h; subst h; simp [Tm.map]
  | app f as => simp at h

/-- An act after which no atom of the local state makes `u` true, though one did, removes an instance of `u`. -/
theorem removes_of_lost (hS : Setting W 𝒢) {g : Act TS Ag} (hg : g.IsAct W 𝒢) {x : Ag}
    {u : PatAtom Ag} (hu : (sig 𝒢).counted u.pred → ∃ ts y, u.args = ts ++ [y]) {s : LocalState Ag}
    {b : GAtom Ag} (hb : b ∈ s) (ht : TrueIn (sig 𝒢) {b} u)
    (hn : ∀ d ∈ newState W 𝒢 g x s, ¬ TrueIn (sig 𝒢) {d} u) :
    ∃ b', InstOne 𝒢 u b' ∧ RemovesAt W 𝒢 g x b' := by
  by_contra hno
  push Not at hno
  have hr : ∀ b', OneAtom 𝒢 b b' → ¬ RemovesAt W 𝒢 g x b' := fun b' h => by
    obtain ⟨c, h1, h2⟩ := instOne_of_trueIn ht
    exact hno b' ⟨c, h.symm.trans h1, h2⟩
  have h1 : b ∈ remove (sig 𝒢) (g.head W (sig 𝒢)) x s := by
    refine .inl ⟨hb, fun l hl hneg hag => ⟨fun hi => hr b (.inl rfl) ⟨l, hl, hneg, hag, hi⟩, fun n m hc => ?_⟩⟩
    obtain ⟨b', h2, h3, -⟩ := CountsAt.one hc
    exact hr b' h3 ⟨l, hl, hneg, hag, h2 ▸ Atom.isInstance_up b'⟩
  by_cases h2 : ∀ l ∈ g.head W (sig 𝒢), l.neg = false → l.agent = x → ∀ n m, ¬ CountsAt (sig 𝒢) l.atom b n m
  · exact hn b (.inl ⟨h1, h2⟩) ht
  push Not at h2
  obtain ⟨l, hl, hneg, hag, n, m, hc⟩ := h2
  refine hn (b.setLast (m + n)) (.inr (.inr ⟨l, hl, hneg, hag, b, h1, n, m, hc, rfl⟩)) ?_
  -- the number is greater
  obtain ⟨l0, hl0, rfl, -⟩ := Act.mem_head.1 hl
  obtain ⟨i1, i2, i3, i4⟩ := countsAt_iff.1 hc
  have hpos : 0 < n := by
    obtain ⟨ts, y, e, h3⟩ := Act.lit_counted hS.wf hg (Or.inl hl0) i1
    have := (append_singleton_inj (e.symm.trans i3)).2
    subst this
    rcases h3 with h3 | ⟨k, hk, h3⟩
    · cases h3
    · cases h3; exact hk
  have hk : (sig 𝒢).counted b.pred := i2 ▸ i1
  rcases ht with ⟨_, rfl, hp, hi⟩ | ⟨hk', _, rfl, hp, ts, us, n1, m1, j1, j2, j3, j4⟩
  · obtain ⟨ts, y, e⟩ := hu (hp ▸ hk)
    rw [e, i4] at hi
    obtain ⟨ys, z, k1, k2, k3⟩ := forall₂_append_right hi
    obtain ⟨rfl, rfl⟩ := append_singleton_inj k1
    rcases isInstance_const k3 with rfl | rfl
    · refine .inl ⟨_, rfl, hp, ?_⟩
      rw [e]; exact forall₂_append k2 (Tm.isInstance_anon _)
    · exact .inr ⟨hp ▸ hk, _, rfl, hp, ts, _, m, m + n, e, rfl, k2, by omega⟩
  · refine .inr ⟨hk', _, rfl, hp, ts, us, n1, m1 + n, j1, ?_, j3, by omega⟩
    obtain ⟨rfl, h5⟩ := append_singleton_inj (i4.symm.trans j2)
    have h6 : m = m1 := const_int_inj h5
    subst h6; rfl

/-- A computable predicate has no clause. -/
theorem computable_no_clause (hS : ContractSet.WellFormed 𝒢) {φ : Pred} (hp : (sig 𝒢).computable φ)
    (cl : Clause TS) : ¬ (sig 𝒢).clause φ cl := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  obtain ⟨K, hK, d', hd', hpred, hc'⟩ := hp
  rcases sig_decl_eq hS hK hG hd' hd hpred with h | rfl
  · rw [((hS.wf G hG).c2.1 d hd (hpred ▸ h)).2.2.2.2] at hc; cases hc
  · rw [(((hS.wf K hK).decls.1 d' hd').1 hc').2.2.2] at hc; cases hc

/-- A literal of a computable predicate holds in two local states or in none, if they have the same atoms of the
predicates on which it depends. -/
theorem litAt_congr_comp (hS : Setting W 𝒢) {l : PLit Ag} (hc : (sig 𝒢).computable l.atom.pred) {x : Ag}
    {s s' : LocalState Ag} (h : ∀ b : GAtom Ag, DependsOn W 𝒢 l.atom.pred b.pred → (b ∈ s ↔ b ∈ s')) :
    LitAt W 𝒢 x s l ↔ LitAt W 𝒢 x s' l := by
  have hn : ¬ (sig 𝒢).primitive l.atom.pred := fun hp => sig_primitive_not_computable hS.wf hp hc
  have key : ∀ s s' : LocalState Ag, (∀ b : GAtom Ag, DependsOn W 𝒢 l.atom.pred b.pred → (b ∈ s ↔ b ∈ s')) →
      (TrueAt W (sig 𝒢) (fun _ => s ∪ s' \ s) x l.atom ↔ TrueAt W (sig 𝒢) (fun _ => s) x l.atom) := by
    intro s s' h
    refine or_congr (or_congr (iff_of_false (fun h => hn h.1) (fun h => hn h.1))
      (and_congr_right fun hc => exists_congr fun b => and_congr_right fun hb => ?_))
      (exists_congr fun cl => and_congr_right fun hcl => absurd hcl (computable_no_clause hS.wf hc cl))
    have e : b.pred = l.atom.pred := by rw [hb]; rfl
    exact compTrue_union hS hc e fun d hd hdep => hd.2 ((h d hdep).2 hd.1)
  have h1 := key s s' h
  have h2 := key s' s fun b hb => (h b hb).symm
  rw [Set.union_sdiff_self] at h1 h2
  rw [Set.union_comm] at h2
  simp only [LitAt, h1.symm.trans h2]

end Grassroots.IVMAT
