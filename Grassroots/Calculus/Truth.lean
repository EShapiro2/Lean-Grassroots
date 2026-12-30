/-
Grassroots Contracts Calculus, Section 3.2: facts of truth, and of the literals of a head, that the
proofs use.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 568615b4, sections/01b-contract-object.tex.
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

/-! ## Truth -/

/-- Truth at `p` is by the local state of `p`. -/
theorem trueAt_congr {S : Sig TS} {c d : Config Ag} {p : Ag} (h : c p = d p)
    (s : Atom (Tm (Option Ag))) : TrueAt W S c p s ↔ TrueAt W S d p s := by
  simp only [TrueAt, TrueDerived, TrueBase, model, h]

section
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- A primitive atom is true at `p` if it is true in the model of `p`. -/
theorem trueAt_primitive {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (hp : (sig 𝒢).primitive s.pred) :
    TrueAt W (sig 𝒢) c p s ↔ TrueIn (sig 𝒢) (model W (sig 𝒢) c p) s := by
  constructor
  · rintro ((⟨-, h⟩ | ⟨h, -⟩) | ⟨cl, h, -⟩)
    · exact h
    · exact absurd h (sig_primitive_not_computable hS hp)
    · exact absurd h (sig_primitive_no_clause hS hp cl)
  · exact fun h => Or.inl (Or.inl ⟨hp, h⟩)

omit hS in
/-- An agent of an atom that is true in a model is in an atom of the model. -/
theorem TrueIn.agents {S : Sig TS} {M : Set (GAtom Ag)} {s : Atom (Tm (Option Ag))}
    (h : TrueIn S M s) : ∃ A ∈ M, s.pred = A.pred ∧ ∀ t ∈ s.args, ∀ q, t.Occurs (some q) →
      ∃ u ∈ A.args, u.Occurs q := by
  rcases h with ⟨A, hA, hp, hi⟩ | ⟨-, A, hA, hp, ts, us, n, m, h1, h2, h3, -⟩
  · refine ⟨A, hA, hp, fun t ht q hq => ?_⟩
    obtain ⟨u, hu, hr⟩ := forall₂_mem_left hi t ht
    exact ⟨u, hu, hr.occurs hq⟩
  · refine ⟨A, hA, hp, fun t ht q hq => ?_⟩
    rw [h1, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · obtain ⟨u, hu, hr⟩ := forall₂_mem_left h3 t ht
      exact ⟨u, by rw [h2]; exact List.mem_append_left _ hu, hr.occurs hq⟩
    · simp at hq

omit hS in
/-- An atom of a local state is true at its agent. -/
theorem trueAt_of_mem {S : Sig TS} {c : Config Ag} {p : Ag} {s : Atom (Tm (Option Ag))}
    (hp : S.primitive s.pred) {A : GAtom Ag} (hA : A ∈ c p) (h : Atom.IsInstance s A) :
    TrueAt W S c p s := Or.inl (Or.inl ⟨hp, Or.inl ⟨A, Or.inl hA, h⟩⟩)

omit hS in
/-- `person` is true at a person. -/
theorem trueAt_person {c : Config Ag} {p : Ag} (h : W.person p) :
    TrueAt W (sig 𝒢) c p ⟨Pred.person, []⟩ :=
  Or.inl (Or.inl ⟨sig_primitive_person, Or.inl ⟨⟨Pred.person, []⟩, Or.inr (Or.inr ⟨h, rfl, rfl⟩),
    rfl, .nil⟩⟩)

/-- "with `person` if `p` is a person": by C4, `person` is true at a person only. -/
theorem TrueAt.person {c : Config Ag} (hc : ∀ p, ∀ A ∈ c p, A.pred ≠ Pred.person) {q : Ag}
    (h : TrueAt W (sig 𝒢) c q ⟨Pred.person, []⟩) : W.person q := by
  rcases (trueAt_primitive hS sig_primitive_person).1 h with ⟨a, ha, hp, hargs⟩ | ⟨h, -⟩
  · simp only at hp hargs
    have hnil : a.args = [] := List.forall₂_nil_left_iff.1 hargs
    rcases ha with h1 | ⟨-, h2⟩ | ⟨h3, -, -⟩
    · exact absurd hp.symm (hc q a h1)
    · rw [hnil] at h2
      cases h2
    · exact h3
  · exact absurd h (sig_not_counted_person hS)

/-- `undertake(T)` is true at an agent that has undertaken it. -/
theorem trueAt_undertake {c : Config Ag} {p : Ag} {T : String} :
    TrueAt W (sig 𝒢) c p (undertakeAtom T) ↔ Undertaken c p T := by
  have he : (undertakeAtom T : Atom (Tm (Option Ag))) = (undertakeAtom T : GAtom Ag).up := by
    simp [Atom.up, undertakeAtom, textTm, Tm.map]
  constructor
  · intro h
    rcases (trueAt_primitive hS (s := undertakeAtom T) sig_primitive_undertake).1 h with
      ⟨a, ha, hi⟩ | ⟨h, -⟩
    · rw [he] at hi
      obtain rfl := hi.eq_of_up
      rcases ha with h1 | ⟨h1, -⟩ | ⟨-, h1, -⟩
      · exact h1
      · exact absurd h1 (sig_not_reflexive_undertake hS)
      · cases h1
    · exact absurd h (sig_not_counted_undertake hS)
  · intro h
    exact trueAt_of_mem sig_primitive_undertake h (by rw [he]; exact Atom.isInstance_up _)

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
