/-
Grassroots Contracts Calculus, Section 3.2: facts of truth, and of the literals of a head, that the
proofs use.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 64788e3b, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Basic

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ x ∈ l1, ∃ y ∈ l2, R x y
  | _, _, List.Forall₂.nil, x, hx => by simp at hx
  | _, _, List.Forall₂.cons h hs, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hr⟩ := forall₂_mem_left hs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

theorem forall₂_append {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β} {x : α} {y : β}
    (h : List.Forall₂ R l1 l2) (hxy : R x y) : List.Forall₂ R (l1 ++ [x]) (l2 ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons h _ ih => exact .cons h ih

theorem forall₂_append_right {α β : Type} {R : α → β → Prop} {xs : List α} {x : α} {l : List β}
    (h : List.Forall₂ R (xs ++ [x]) l) : ∃ ys y, l = ys ++ [y] ∧ List.Forall₂ R xs ys ∧ R x y := by
  induction xs generalizing l with
  | nil =>
    cases h with
    | cons h1 h2 => cases h2; exact ⟨[], _, rfl, .nil, h1⟩
  | cons a xs ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨ys, y, rfl, h3, h4⟩ := ih h2
      exact ⟨_ :: ys, y, rfl, .cons h1 h3, h4⟩

/-! ## Truth -/

/-- Truth at `p` is by the local state of `p`. -/
theorem trueAt_congr {S : Sig TS} {c d : Config Ag} {p : Ag} (h : c p = d p)
    (s : Atom (Tm (Option Ag))) : TrueAt W S c p s ↔ TrueAt W S d p s := by
  simp only [TrueAt, herbrand, base, model, h]

/-- An atom is true at `p` if it has an instance among items 1 to 3, or is a defined atom by item 4. -/
theorem trueAt_iff {S : Sig TS} {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))} :
    TrueAt W S c p s ↔ TrueIn (base W S c p) s ∨ ∃ cl, S.clause s.pred cl ∧ ∃ g : Var → Tm Ag,
      (∀ x, W.hasType (g x) (cl.ty x)) ∧ g cl.self = Tm.leaf p ∧
        List.Forall₂ Tm.IsInstance s.args (cl.params.map g) ∧ ∀ b ∈ cl.body, TrueIn (base W S c p) (b.at g) := by
  constructor
  · rintro ⟨a, ha | ⟨cl, h1, g, h2, h3, h4, h5⟩, hi⟩
    · exact Or.inl ⟨a, ha, hi⟩
    · exact Or.inr ⟨cl, hi.1 ▸ h1, g, h2, h3, h4 ▸ hi.2, h5⟩
  · rintro (⟨a, ha, hi⟩ | ⟨cl, h1, g, h2, h3, h4, h5⟩)
    · exact ⟨a, Or.inl ha, hi⟩
    · exact ⟨⟨s.pred, cl.params.map g⟩, Or.inr ⟨cl, h1, g, h2, h3, rfl, h5⟩, rfl, h4⟩

/-- An atom is true in a union if it is true in one of the two. -/
theorem trueIn_base {S : Sig TS} {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))} :
    TrueIn (base W S c p) s ↔ TrueIn (model W S c p) s ∨ TrueIn (counts S (c p)) s ∨
      (S.computable s.pred ∧ ∃ a, W.compTrue p (c p) a ∧ Atom.IsInstance s a) := by
  constructor
  · rintro ⟨a, ha | ha | ⟨h1, h2⟩, hi⟩
    · exact Or.inl ⟨a, ha, hi⟩
    · exact Or.inr (Or.inl ⟨a, ha, hi⟩)
    · exact Or.inr (Or.inr ⟨hi.1 ▸ h1, a, h2, hi⟩)
  · rintro (⟨a, ha, hi⟩ | ⟨a, ha, hi⟩ | ⟨h1, a, h2, hi⟩)
    · exact ⟨a, Or.inl ha, hi⟩
    · exact ⟨a, Or.inr (Or.inl ha), hi⟩
    · exact ⟨a, Or.inr (Or.inr ⟨hi.1 ▸ h1, h2⟩), hi⟩

section
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- A primitive atom is true at `p` if it has an instance among items 1 and 2. -/
theorem trueAt_primitive {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (hp : (sig 𝒢).primitive s.pred) :
    TrueAt W (sig 𝒢) c p s ↔ TrueIn (model W (sig 𝒢) c p) s ∨ TrueIn (counts (sig 𝒢) (c p)) s := by
  rw [trueAt_iff, trueIn_base]
  constructor
  · rintro ((h | h | ⟨h, -⟩) | ⟨cl, h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (sig_primitive_not_computable hS hp)
    · exact absurd h (sig_primitive_no_clause hS hp cl)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))

/-- A primitive atom that is not counted is true at `p` if it has an instance by item 1. -/
theorem trueAt_uncounted {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (hp : (sig 𝒢).primitive s.pred) (hc : ¬ (sig 𝒢).counted s.pred) :
    TrueAt W (sig 𝒢) c p s ↔ TrueIn (model W (sig 𝒢) c p) s := by
  rw [trueAt_primitive hS hp, or_iff_left]
  rintro ⟨a, ha, hi⟩
  exact hc (hi.1 ▸ ha.1)

omit hS in
/-- A term with an instance that is a constant is that constant, or the anonymous variable. -/
theorem _root_.Grassroots.Calculus.Tm.IsInstance.of_const {z : Tm (Option Ag)} {k : Const}
    (h : Tm.IsInstance z (Tm.const k)) : z = Tm.leaf none ∨ z = Tm.const k := by
  obtain ⟨r, rfl, h⟩ := h
  cases r with
  | leaf x =>
    cases x with
    | inl a => simp at h
    | inr t => left; simp [Tm.map]
  | const c => right; simpa [Tm.map] using h.symm
  | app f ts => simp at h

/-- A primitive atom is true at `p` if an atom that `p` has by item 1 is an instance of it, or, for a counted
predicate, has a number that is not smaller. -/
theorem trueAt_split {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (hp : (sig 𝒢).primitive s.pred) :
    TrueAt W (sig 𝒢) c p s ↔
      (∃ A ∈ model W (sig 𝒢) c p, s.pred = A.pred ∧ List.Forall₂ Tm.IsInstance s.args A.args) ∨
      ((sig 𝒢).counted s.pred ∧ ∃ A ∈ model W (sig 𝒢) c p, s.pred = A.pred ∧
        ∃ (ts : List (Tm (Option Ag))) (us : List (Tm Ag)) (n m : ℤ), s.args = ts ++ [Tm.const (.int n)] ∧
          A.args = us ++ [Tm.const (.int m)] ∧ List.Forall₂ Tm.IsInstance ts us ∧ n ≤ m ∧ 1 ≤ n) := by
  rw [trueAt_primitive hS hp]
  refine or_congr_right' fun hno => ?_
  constructor
  · rintro ⟨a, ⟨h1, b, hb, hbp, ts, m, n, h2, h3, h4, h5⟩, h6, h7⟩
    rw [h4] at h7
    obtain ⟨ys, y, h8, h9, h10⟩ := forall₂_append_right h7.flip
    rcases Tm.IsInstance.of_const h10 with rfl | rfl
    · refine absurd ⟨b, Or.inl hb, h6.trans hbp.symm, ?_⟩ hno
      rw [h8, h5]
      exact forall₂_append h9.flip (Tm.isInstance_anon _)
    · exact ⟨h6 ▸ h1, b, Or.inl hb, h6.trans hbp.symm, ys, ts, m, n, h8, h5, h9.flip, h3, h2⟩
  · rintro ⟨hc, A, hA, h1, ts, us, n, m, h2, h3, h4, h5, h6⟩
    rcases hA with hA | ⟨hA, -⟩ | ⟨-, hA, hA'⟩
    · refine ⟨⟨s.pred, us ++ [Tm.const (.int n)]⟩, ⟨hc, A, hA, h1.symm, us, n, m, h6, h5, rfl, h3⟩, rfl, ?_⟩
      rw [h2]
      exact forall₂_append h4 (by simpa [Tm.map] using Tm.isInstance_map_some (Tm.const (.int n) : Tm Ag))
    · exact absurd (h1 ▸ hA) (sig_counted_not_reflexive hS hc)
    · rw [h3] at hA'; simp at hA'

omit hS in
/-- An agent of an atom that is true in a model is in an atom of the model. -/
theorem TrueIn.agents {M : Set (GAtom Ag)} {s : Atom (Tm (Option Ag))}
    (h : TrueIn M s) : ∃ A ∈ M, s.pred = A.pred ∧ ∀ t ∈ s.args, ∀ q, t.Occurs (some q) →
      ∃ u ∈ A.args, u.Occurs q := by
  obtain ⟨A, hA, hp, hi⟩ := h
  refine ⟨A, hA, hp, fun t ht q hq => ?_⟩
  obtain ⟨u, hu, hr⟩ := forall₂_mem_left hi t ht
  exact ⟨u, hu, hr.occurs hq⟩

omit hS in
/-- An atom of item 2 has the agents of an atom of the local state. -/
theorem counts_agents {S : Sig TS} {s : LocalState Ag} {a : GAtom Ag} (h : a ∈ counts S s) :
    ∃ b ∈ s, b.pred = a.pred ∧ ∀ t ∈ a.args, ∀ q, t.Occurs q → ∃ u ∈ b.args, u.Occurs q := by
  obtain ⟨-, b, hb, hp, ts, m, n, -, -, h1, h2⟩ := h
  refine ⟨b, hb, hp, fun t ht q hq => ?_⟩
  rw [h1, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact ⟨t, by rw [h2]; exact List.mem_append_left _ ht, hq⟩
  · simp at hq

/-- An agent of a primitive atom that is true at `p` is in an atom that `p` has by item 1. -/
theorem TrueAt.agents {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (hp : (sig 𝒢).primitive s.pred) (h : TrueAt W (sig 𝒢) c p s) :
    ∃ A ∈ model W (sig 𝒢) c p, s.pred = A.pred ∧ ∀ t ∈ s.args, ∀ q, t.Occurs (some q) →
      ∃ u ∈ A.args, u.Occurs q := by
  rcases (trueAt_primitive hS hp).1 h with h | h
  · exact h.agents
  · obtain ⟨A, hA, h1, h2⟩ := h.agents
    obtain ⟨B, hB, h3, h4⟩ := counts_agents hA
    refine ⟨B, Or.inl hB, h1.trans h3.symm, fun t ht q hq => ?_⟩
    obtain ⟨u, hu, hq'⟩ := h2 t ht q hq
    exact h4 u hu q hq'

omit hS in
/-- An atom of item 1 is true at its agent. -/
theorem trueAt_of_model {S : Sig TS} {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    {A : GAtom Ag} (hA : A ∈ model W S c p) (h : Atom.IsInstance s A) : TrueAt W S c p s :=
  ⟨A, Or.inl (Or.inl hA), h⟩

omit hS in
/-- An atom of a local state is true at its agent. -/
theorem trueAt_of_mem {S : Sig TS} {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    {A : GAtom Ag} (hA : A ∈ c p) (h : Atom.IsInstance s A) :
    TrueAt W S c p s := trueAt_of_model (Or.inl hA) h

omit hS in
/-- A counted atom with the number `n` is true at an agent that has it with the number `m`, `n ≤ m`. -/
theorem trueAt_of_count {S : Sig TS} {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (hc : S.counted s.pred) {A : GAtom Ag} (hA : A ∈ c p) (hp : s.pred = A.pred) {ts : List (Tm (Option Ag))}
    {us : List (Tm Ag)} {n m : ℤ} (h1 : s.args = ts ++ [Tm.const (.int n)]) (h2 : A.args = us ++ [Tm.const (.int m)])
    (h3 : List.Forall₂ Tm.IsInstance ts us) (h4 : 1 ≤ n) (h5 : n ≤ m) : TrueAt W S c p s := by
  refine ⟨⟨s.pred, us ++ [Tm.const (.int n)]⟩,
    Or.inl (Or.inr (Or.inl ⟨hc, A, hA, hp.symm, us, n, m, h4, h5, rfl, h2⟩)), rfl, ?_⟩
  rw [h1]
  exact forall₂_append h3 (by simpa [Tm.map] using Tm.isInstance_map_some (Tm.const (.int n) : Tm Ag))

omit hS in
/-- `person` is true at a person. -/
theorem trueAt_person {c : Config Ag} {p : Ag} (h : W.person p) :
    TrueAt W (sig 𝒢) c p ⟨Pred.person, []⟩ :=
  trueAt_of_model (A := ⟨Pred.person, []⟩) (Or.inr (Or.inr ⟨h, rfl, rfl⟩)) ⟨rfl, .nil⟩

/-- "with `person` if `p` is a person": by C4, `person` is true at a person only. -/
theorem TrueAt.person {c : Config Ag} (hc : ∀ p, ∀ A ∈ c p, A.pred ≠ Pred.person) {q : Ag}
    (h : TrueAt W (sig 𝒢) c q ⟨Pred.person, []⟩) : W.person q := by
  obtain ⟨a, ha, hp, hargs⟩ := (trueAt_uncounted hS sig_primitive_person (sig_not_counted_person hS)).1 h
  simp only at hp hargs
  have hnil : a.args = [] := List.forall₂_nil_left_iff.1 hargs
  rcases ha with h1 | ⟨-, h2⟩ | ⟨h3, -, -⟩
  · exact absurd hp.symm (hc q a h1)
  · rw [hnil] at h2
    cases h2
  · exact h3

/-- `undertake(T)` is true at an agent that has undertaken it. -/
theorem trueAt_undertake {c : Config Ag} {p : Ag} {T : String} :
    TrueAt W (sig 𝒢) c p (undertakeAtom T) ↔ Undertaken c p T := by
  have he : (undertakeAtom T : Atom (Tm (Option Ag))) = (undertakeAtom T : GAtom Ag).up := by
    simp [Atom.up, undertakeAtom, textTm, Tm.map]
  constructor
  · intro h
    obtain ⟨a, ha, hi⟩ := (trueAt_uncounted hS (s := undertakeAtom T) sig_primitive_undertake
      (sig_not_counted_undertake hS)).1 h
    rw [he] at hi
    obtain rfl := hi.eq_of_up
    rcases ha with h1 | ⟨h1, -⟩ | ⟨-, h1, -⟩
    · exact h1
    · exact absurd h1 (sig_not_reflexive_undertake hS)
    · cases h1
  · intro h
    exact trueAt_of_mem h (by rw [he]; exact Atom.isInstance_up _)

/-! ## The literals of a head -/

/-- Each literal of the head of an act is of a primitive predicate. -/
theorem Act.head_primitive {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag}
    (hl : l ∈ a.head W (sig 𝒢)) : (sig 𝒢).primitive l.atom.pred := by
  obtain ⟨l0, hl0, rfl, -⟩ := Act.mem_head.1 hl
  exact (ha.impIn.wf hS ha.mem).w1.1 l0 hl0

omit hS in
theorem bodyLit_ground {a : Act TS Ag} {l : BLit} (h : ∀ t ∈ l.atom.args, ¬ t.Occurs none) :
    ∃ A : GAtom Ag, (a.bodyLit W l).atom = A.up := by
  obtain ⟨us, hus⟩ := exists_eq_map_some_list h
  refine ⟨⟨l.atom.pred, us.map (Tm.bind a.val)⟩, ?_⟩
  simp only [Act.bodyLit, Atom.up, hus, List.map_map, Atom.mk.injEq, true_and]
  exact List.map_congr_left (fun t _ => bind_bodyVal_map_some a.val t)

/-- An atom of the head of an act is ground. -/
theorem Act.head_ground {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag}
    (hl : l ∈ a.head W (sig 𝒢)) (hn : l.neg = false) : ∃ A : GAtom Ag, l.atom = A.up := by
  obtain ⟨l0, hl0, rfl, -⟩ := Act.mem_head.1 hl
  exact bodyLit_ground ((ha.impIn.form hS ha.mem).anon l0 hl0 hn)

/-- The last argument of a counted predicate is a positive integer, or the anonymous variable. -/
theorem Act.lit_counted {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : BLit}
    (hl : l ∈ a.imp.head ∨ l ∈ a.imp.body) (hc : (sig 𝒢).counted l.atom.pred) :
    ∃ ts u, (a.bodyLit W l).atom.args = ts ++ [u] ∧
      (u = Tm.leaf none ∨ ∃ n : ℤ, 0 < n ∧ u = Tm.const (.int n)) := by
  obtain ⟨ts, u, h1, h2⟩ := ((ha.impIn.wf hS ha.mem).typed l hl).1 hc
  refine ⟨ts.map (Tm.bind (bodyVal a.val)), Tm.bind (bodyVal a.val) u, by simp [Act.bodyLit, h1], ?_⟩
  rcases h2 with rfl | ⟨n, hn, rfl⟩ | ⟨v, rfl, hv⟩
  · left; simp [bodyVal]
  · right; exact ⟨n, hn, by simp⟩
  · right
    obtain ⟨n, hn, he⟩ := W.count_val _ hv _ (ha.wellTyped v
      (Act.occurs_vars hl (t := Tm.leaf (some v)) (by simp [h1]) (by simp)))
    exact ⟨n, hn, by simp [bodyVal, he, Tm.map]⟩

omit hS in
/-- Two atoms with a common ground instance have a common instance. -/
theorem commonInstance_of_ground (val : Var → Tm Ag) {s s' : Atom (Tm (Option Var))}
    (hp : s.pred = s'.pred) {A : List (Tm Ag)}
    (h : List.Forall₂ Tm.IsInstance (s.args.map (Tm.bind (bodyVal val))) A)
    (h' : List.Forall₂ Tm.IsInstance (s'.args.map (Tm.bind (bodyVal val))) A) :
    Imp.CommonInstance s s' := by
  have key : ∀ s : Atom (Tm (Option Var)),
      List.Forall₂ Tm.IsInstance (s.args.map (Tm.bind (bodyVal val))) A →
      List.Forall₂ Tm.IsInstance
        (s.args.map (Tm.bind (bodyVal fun v => Tm.map (fun _ => ("x" : Var)) (val v))))
        (A.map (Tm.map (fun _ => ("x" : Var)))) := by
    intro s h
    rw [List.forall₂_map_left_iff] at h
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine h.imp (fun t u h => ?_)
    have h2 := h.map (fun _ => ("x" : Var))
    rw [Tm.map_bind] at h2
    convert h2 using 3
    rename_i o
    cases o <;> simp [bodyVal, Tm.map, Tm.bind_bind]
  exact ⟨hp, _, _, _, key s h, key s' h'⟩

/-- By W3 two atoms, or two negated atoms, of a counted predicate in the head of an act at one agent
have different arguments before the last. -/
theorem Act.counted_unique {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l l' : GLit Ag}
    (hl : l ∈ a.head W (sig 𝒢)) (hl' : l' ∈ a.head W (sig 𝒢)) (hn : l.neg = l'.neg)
    (hag : l.agent = l'.agent) (hp : l.atom.pred = l'.atom.pred) (hc : (sig 𝒢).counted l.atom.pred)
    {ts : List (Tm Ag)} {u u' : Tm (Option Ag)} (h : l.atom.args = ts.map (Tm.map some) ++ [u])
    (h' : l'.atom.args = ts.map (Tm.map some) ++ [u']) : l = l' := by
  have hf := ha.impIn.form hS ha.mem
  obtain ⟨m, hm, rfl⟩ := Act.mem_head_merged hf ha.wellTyped hl
  obtain ⟨m', hm', rfl⟩ := Act.mem_head_merged hf ha.wellTyped hl'
  have hx : m.agent = m'.agent := Act.agent_inj hf ha.wellTyped (Or.inl ⟨m, hm, rfl⟩)
    (Or.inl ⟨m', hm', rfl⟩) hag
  by_contra hne
  have hne' : m ≠ m' := fun h => hne (by rw [h])
  obtain ⟨t1, v1, e1, -⟩ := (ha.wf.typed m (Or.inl hm)).1 hc
  obtain ⟨t2, v2, e2, -⟩ := (ha.wf.typed m' (Or.inl hm')).1 (hp ▸ hc)
  refine ha.wf.w3.2 m hm m' hm' hn hx hp hc hne' t1 v1 t2 v2 e1 e2 ?_
  have aux : ∀ {m : BLit} {t1 v1 u}, m.atom.args = t1 ++ [v1] →
      (a.bodyLit W m).atom.args = ts.map (Tm.map some) ++ [u] →
      List.Forall₂ Tm.IsInstance ((t1 ++ [Tm.leaf none]).map (Tm.bind (bodyVal a.val)))
        (ts ++ [Tm.const (.int 0)]) := by
    intro m t1 v1 u e h
    simp only [Act.bodyLit, e, List.map_append, List.map_cons, List.map_nil] at h
    rw [List.map_append, (append_singleton_inj h).1]
    refine forall₂_append (List.forall₂_map_left_iff.2
      (List.forall₂_same.2 (fun t _ => Tm.isInstance_map_some t))) ?_
    simpa [bodyVal] using Tm.isInstance_anon _
  exact commonInstance_of_ground a.val rfl (aux e1 h) (aux e2 h')

end

/-! ## Counted atoms -/

theorem countsAt_iff {S : Sig TS} {s : Atom (Tm (Option Ag))} {A : GAtom Ag} {n m : ℤ} :
    CountsAt S s A n m ↔ S.counted s.pred ∧ A.pred = s.pred ∧
      s.args = A.args.dropLast.map (Tm.map some) ++ [Tm.const (.int n)] ∧
      A.args = A.args.dropLast ++ [Tm.const (.int m)] := by
  constructor
  · rintro ⟨h1, h2, ts, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩ <;> simp [h3, h4]
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, _, h3, h4⟩

end Grassroots.Calculus
