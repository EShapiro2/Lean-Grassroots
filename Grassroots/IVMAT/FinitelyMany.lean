/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct), of the proof of Lemma (Own Acts): the acts that an agent may propose in a local state are
finitely many, by W7 of the Calculus.
Source: EShapiro2/IVMAT, commit 32623e3, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.Assumptions
import Grassroots.IVMAT.Rest
import Grassroots.Calculus.Countable

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

open Grassroots.Calculus

/-! ## Terms in terms, and functions of finitely many values -/

/-- The term `u` is the term `t` or in it. -/
inductive Sub {α : Type} (u : Tm α) : Tm α → Prop
  | refl : Sub u u
  | app {f : String} {ts : List (Tm α)} {t : Tm α} : t ∈ ts → Sub u t → Sub u (.app f ts)

theorem Sub.finite {α : Type} (t : Tm α) : {u | Sub u t}.Finite := by
  induction t using Tm.induct with
  | hleaf a =>
    refine (Set.finite_singleton (Tm.leaf a)).subset fun u hu => ?_
    cases hu; rfl
  | hconst c =>
    refine (Set.finite_singleton (Tm.const c)).subset fun u hu => ?_
    cases hu; rfl
  | happ f ts ih =>
    refine ((Set.finite_singleton (Tm.app f ts)).union
      ((List.finite_toSet ts).biUnion fun t ht => ih t ht)).subset fun u hu => ?_
    cases hu with
    | refl => exact .inl rfl
    | app h1 h2 => exact .inr (Set.mem_biUnion h1 h2)

theorem Sub.bind {α β : Type} {σ : α → Tm β} {a : α} {t : Tm α} (h : t.Occurs a) :
    Sub (σ a) (t.bind σ) := by
  induction t using Tm.induct with
  | hleaf b => rw [Tm.occurs_leaf] at h; subst h; rw [Tm.bind_leaf]; exact .refl
  | hconst c => exact absurd h Tm.not_occurs_const
  | happ f ts ih =>
    obtain ⟨t, ht, h⟩ := Tm.occurs_app.1 h
    rw [Tm.bind_app]
    exact .app (List.mem_map_of_mem ht) (ih t ht h)

/-- The value of a variable of a term is in each instance of its value. -/
theorem Sub.of_instance {α : Type} {g : Var → Tm α} {v : Var} {t : Tm (Option Var)}
    (h : t.Occurs (some v)) {u : Tm α} (hu : Tm.IsInstance (t.bind (bodyVal g)) u) : Sub (g v) u := by
  induction t using Tm.induct generalizing u with
  | hleaf b =>
    rw [Tm.occurs_leaf] at h; subst h
    rw [Tm.bind_leaf] at hu
    rw [show u = g v from Tm.IsInstance.eq_of_some hu]; exact .refl
  | hconst c => exact absurd h Tm.not_occurs_const
  | happ f ts ih =>
    obtain ⟨t, ht, h⟩ := Tm.occurs_app.1 h
    obtain ⟨r, h1, rfl⟩ := hu
    rw [Tm.bind_app] at h1
    cases r with
    | leaf a => cases a <;> simp [Tm.map] at h1
    | const c => simp [Tm.map] at h1
    | app f' rs =>
      simp only [Tm.map, Tm.bind_app, Tm.app.injEq] at h1
      obtain ⟨-, h1⟩ := h1
      have : t.bind (bodyVal g) ∈ rs.map (Tm.bind fun a => Tm.leaf (Sum.elim some (fun _ => none) a)) :=
        h1 ▸ List.mem_map_of_mem ht
      obtain ⟨r, hr, he⟩ := List.mem_map.1 this
      rw [Tm.bind_app]
      exact .app (List.mem_map_of_mem hr) (ih t ht h ⟨r, he.symm, rfl⟩)

/-- The lists of values are finitely many. -/
theorem lists_finite {V X : Type} (F : V → Set X) (L : List V) (hF : ∀ v ∈ L, (F v).Finite) :
    {l : List X | ∃ f : V → X, (∀ v ∈ L, f v ∈ F v) ∧ L.map f = l}.Finite := by
  induction L with
  | nil =>
    refine (Set.finite_singleton []).subset ?_
    rintro l ⟨f, -, rfl⟩; rfl
  | cons v L ih =>
    have h1 := ih fun w hw => hF w (List.mem_cons_of_mem _ hw)
    refine ((hF v List.mem_cons_self).biUnion fun x _ => h1.image (List.cons x)).subset ?_
    rintro l ⟨f, hf, rfl⟩
    refine Set.mem_biUnion (hf v List.mem_cons_self) ⟨L.map f, ⟨f, fun w hw => hf w (List.mem_cons_of_mem _ hw), rfl⟩, rfl⟩

/-- What depends on the values of finitely many variables, each one of finitely many, is one of finitely
many. -/
theorem values_finite {V X Y : Type} (F : V → Set X) (L : List V) (hF : ∀ v ∈ L, (F v).Finite)
    (h : (V → X) → Y) (hext : ∀ f g, (∀ v ∈ L, f v = g v) → h f = h g) :
    {y | ∃ f : V → X, (∀ v ∈ L, f v ∈ F v) ∧ h f = y}.Finite := by
  classical
  by_cases h0 : Nonempty (V → X)
  · obtain ⟨f0⟩ := h0
    refine ((lists_finite F L hF).image fun l =>
      if e : ∃ f : V → X, L.map f = l then h e.choose else h f0).subset ?_
    rintro y ⟨f, hf, rfl⟩
    refine ⟨L.map f, ⟨f, hf, rfl⟩, ?_⟩
    have e : ∃ f' : V → X, L.map f' = L.map f := ⟨f, rfl⟩
    simp only [e, dite_true]
    exact hext _ _ fun v hv => List.map_inj_left.1 e.choose_spec v hv
  · refine Set.finite_empty.subset ?_
    rintro y ⟨f, -⟩; exact (h0 ⟨f⟩).elim

/-! ## The values that an initiator is given -/

section
variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}

/-- An act with the implication `C`, with one variable for each set of variables with one value, in which
`v₀` has the value `x`; the atoms of its body at `x` hold in `s`; and its head variables and its
agents have values of `H`, if it has a guard. -/
structure HasValues (W : World TS Ag) (𝒢 : Set (Contract TS)) (C : Imp TS) (v₀ : Var) (x : Ag)
    (s : LocalState Ag) (H : Set (Tm Ag)) (a : Act TS Ag) : Prop where
  isAct : a.IsAct W 𝒢
  merged : a.merged (sig 𝒢) = C
  agent : W.agentOf (a.val v₀) = x
  lits : ∀ l ∈ C.body, (a.bodyLit W l).agent = x → LitAt W 𝒢 x s (a.bodyLit W l)
  head : C.guards ≠ [] → ∀ v, v ∈ C.headVars ∨ v ∈ C.agents → a.val v ∈ H

theorem map_some_inj {l l' : List (Tm Ag)} (h : l.map (Tm.map some) = l'.map (Tm.map some)) : l = l' :=
  List.map_injective_iff.2 Tm.map_some_injective h

/-- A derived predicate is not computable. -/
theorem sig_clause_not_computable (hS : ContractSet.WellFormed 𝒢) {φ : Pred} {cl : Clause TS}
    (h : (sig 𝒢).clause φ cl) : ¬ (sig 𝒢).computable φ := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  obtain ⟨K, hK, d', hd', hp, hcl⟩ := h
  rcases sig_decl_eq hS hG hK hd hd' hp.symm with h1 | rfl
  · rw [((hS.wf G hG).c2.1 d hd h1).1] at hc; cases hc
  · rw [((hS.wf G hG).decls.1 d hd).1 hc |>.2.2.2] at hcl; cases hcl

/-- A computable predicate is not counted. -/
theorem sig_computable_not_counted (hS : ContractSet.WellFormed 𝒢) {φ : Pred} (hp : (sig 𝒢).computable φ) :
    ¬ (sig 𝒢).counted φ := by
  rintro ⟨G, hG, d, hd, rfl, hc⟩
  obtain ⟨K, hK, d', hd', hpred, hc'⟩ := hp
  rcases sig_decl_eq hS hK hG hd' hd hpred with h | rfl
  · rw [((hS.wf K hK).c2.1 d' hd' h).1] at hc'; cases hc'
  · have := ((hS.wf K hK).decls.1 d' hd').1 hc'
    simp_all

/-- A computable atom that is true at an agent is an instance of one that its local state has or that the algorithm gives. -/
theorem trueAt_comp (hS : ContractSet.WellFormed 𝒢) {c : Config Ag} {p : Ag}
    {s : Atom (Tm (Option Ag))} (hc : (sig 𝒢).computable s.pred) (h : TrueAt W (sig 𝒢) c p s) :
    ∃ A : GAtom Ag, Atom.IsInstance s A ∧ (A ∈ c p ∨ W.compTrue p (c p) A) := by
  have hp : ¬ (sig 𝒢).primitive s.pred := fun h => sig_primitive_not_computable hS h hc
  rcases trueAt_iff.1 h with h | ⟨cl, h, -⟩
  · rcases trueIn_base.1 h with ⟨A, hA | ⟨hA, -⟩ | ⟨-, hA, -⟩, hi⟩ | ⟨A, hA, hi⟩ | ⟨-, A, hA, hi⟩
    · exact ⟨A, hi, .inl hA⟩
    · exact absurd (show (sig 𝒢).reflexive s.pred from hi.1 ▸ hA) (sig_computable_not_reflexive hS hc)
    · exact absurd (by rw [hi.1, hA]; exact sig_primitive_person) hp
    · exact absurd (hi.1 ▸ hA.1) (sig_computable_not_counted hS hc)
    · exact ⟨A, hi, .inr hA⟩
  · exact absurd hc (sig_clause_not_computable hS h)

variable (hS : Setting W 𝒢) {C : Imp TS} {v₀ : Var} {x : Ag} {s : LocalState Ag} {H : Set (Tm Ag)}
include hS

/-- "A value is in a primitive atom that is true at the agent, is given by an equation, or is the last
argument of a functional computable atom, which the algorithm of its predicate determines from the other
arguments." -/
theorem given_finite (hs : s.Finite) (hH : H.Finite) {v : Var} (h₀ : v₀ ∈ C.agents)
    (h : C.GivenBy (sig 𝒢) v₀ v) : ∃ F : Set (Tm Ag), F.Finite ∧ ∀ a, HasValues W 𝒢 C v₀ x s H a → a.val v ∈ F := by
  classical
  induction h with
  | @head v h1 h2 _ => exact ⟨H, hH, fun a ha => ha.head (List.ne_nil_of_mem h1) v (.inl h2)⟩
  | @body l t v hl ht ho =>
    let Fs : Set (Tm Ag) := ⋃ A ∈ s, ⋃ t ∈ {t | t ∈ A.args}, {u | Sub u t}
    let Fn : Set (Tm Ag) := ⋃ A ∈ s, ⋃ t ∈ {t | t ∈ A.args},
      {u | ∃ n m : ℤ, 0 < n ∧ n ≤ m ∧ t = Tm.const (.int m) ∧ u = Tm.const (.int n)}
    refine ⟨Fs ∪ Fn ∪ {Tm.leaf x}, ((hs.biUnion fun A _ => (List.finite_toSet A.args).biUnion
      fun t _ => Sub.finite t).union (hs.biUnion fun A _ => (List.finite_toSet A.args).biUnion
        fun t _ => ?_)).union (Set.finite_singleton _), fun a ha => ?_⟩
    · by_cases hm : ∃ m : ℤ, t = Tm.const (.int m)
      · obtain ⟨m, rfl⟩ := hm
        refine ((Finset.finite_toSet (Finset.range (m.toNat + 1))).image
          fun n : ℕ => (Tm.const (.int n) : Tm Ag)).subset ?_
        rintro u ⟨n, m', h1, h2, h3, rfl⟩
        injection h3 with h3; injection h3 with h3; subst h3
        refine ⟨n.toNat, by simp; omega, ?_⟩
        show Tm.const (.int (n.toNat : ℤ)) = _
        rw [Int.toNat_of_nonneg (by omega)]
      · refine Set.finite_empty.subset ?_
        rintro u ⟨n, m, -, -, h, -⟩; exact (hm ⟨m, h⟩).elim
    · obtain ⟨hl1, hl2, hl3, hl4⟩ := hl
      have hag : (a.bodyLit W l).agent = x := by
        show W.agentOf (a.val l.agent) = x
        rw [hl3]; exact ha.agent
      have h1 := (ha.lits _ hl1 hag).1 hl2
      have h2 := (trueAt_split hS.wf (s := (a.bodyLit W l).atom) hl4).1 h1
      rcases h2 with ⟨A, hA, hp, hi⟩ | ⟨hc, A, hA, hp, ts, us, n, m, e1, e2, hi, hnm, hk⟩
      · obtain ⟨u, hu, hiu⟩ : ∃ u ∈ A.args, Tm.IsInstance (t.bind (bodyVal a.val)) u := by
          exact forall₂_mem_left hi _ (List.mem_map_of_mem ht)
        have h3 := Sub.of_instance ho hiu
        rcases hA with hA | ⟨-, hA⟩ | ⟨-, -, hA⟩
        · exact .inl (.inl (Set.mem_biUnion hA (Set.mem_biUnion hu h3)))
        · rw [hA, List.mem_singleton] at hu; subst hu
          refine .inr ?_
          generalize a.val v = w at h3
          cases h3; rfl
        · rw [hA] at hu; simp at hu
      · -- a counted predicate
        have hs' : A ∈ s := by
          rcases hA with hA | ⟨-, hA⟩ | ⟨-, -, hA⟩
          · exact hA
          · rw [hA] at e2
            have := congrArg List.getLast? e2
            simp at this
          · rw [hA] at e2; simp at e2
        have ht' : t.bind (bodyVal a.val) ∈ ts ++ [Tm.const (.int n)] := e1 ▸ List.mem_map_of_mem ht
        have hty0 : C.Typed (sig 𝒢) := by rw [← ha.merged]; exact ha.isAct.wf.typed
        obtain ⟨ts0, u0, e3, h4⟩ := (hty0 l (.inr hl1)).1 hc
        have e4 : ts0.map (Tm.bind (bodyVal a.val)) ++ [u0.bind (bodyVal a.val)] =
            ts ++ [Tm.const (.int n)] := by
          rw [← e1]; show _ = l.atom.args.map _; rw [e3]; simp
        obtain ⟨e5, e6⟩ := append_singleton_inj e4
        rw [e3] at ht
        rcases List.mem_append.1 ht with ht | ht
        · obtain ⟨u, hu, hiu⟩ := forall₂_mem_left hi _ (e5 ▸ List.mem_map_of_mem ht)
          exact .inl (.inl (Set.mem_biUnion hs' (Set.mem_biUnion
            (show u ∈ A.args by rw [e2]; exact List.mem_append_left _ hu) (Sub.of_instance ho hiu))))
        · rw [List.mem_singleton] at ht; subst ht
          rcases h4 with rfl | ⟨k, -, rfl⟩ | ⟨w, rfl, hw⟩
          · simp at ho
          · simp at ho
          · rw [Tm.occurs_leaf] at ho; injection ho with ho; subst ho
            rw [Tm.bind_leaf] at e6
            have e7 : a.val v = Tm.const (.int n) := Tm.map_some_injective (by
              rw [show Tm.map some (Tm.const (.int n) : Tm Ag) = Tm.const (.int n) by simp [Tm.map]]
              exact e6)
            refine .inl (.inr (Set.mem_biUnion hs' (Set.mem_biUnion
              (show Tm.const (.int m) ∈ A.args by rw [e2]; simp) ⟨n, m, by omega, hnm, rfl, e7⟩)))
  | @comp l ts u v hl hneg hag hc hf hargs _ hgiv ho ih =>
    let G : Var → Set (Tm Ag) := fun w =>
      if e : ∃ t, ∃ ht : t ∈ ts, t.Occurs (some w) then
        (ih e.choose e.choose_spec.choose w e.choose_spec.choose_spec).choose else ∅
    have hG : ∀ w, (G w).Finite := by
      intro w; simp only [G]; split
      · rename_i e
        exact (ih e.choose e.choose_spec.choose w e.choose_spec.choose_spec).choose_spec.1
      · exact Set.finite_empty
    have hGa : ∀ a, HasValues W 𝒢 C v₀ x s H a → ∀ t ∈ ts, ∀ w, t.Occurs (some w) → a.val w ∈ G w := by
      intro a ha t ht w hw
      have e : ∃ t, ∃ ht : t ∈ ts, t.Occurs (some w) := ⟨t, ht, hw⟩
      simp only [G, e, dite_true]
      exact (ih e.choose e.choose_spec.choose w e.choose_spec.choose_spec).choose_spec.2 a ha
    obtain ⟨L0, hL0⟩ := exists_list_of_mem (fun (t : Tm (Option Var)) w => t.Occurs (some w)) ts
      (fun t _ => by
        obtain ⟨L, hL⟩ := t.exists_leaves
        exact ⟨L.filterMap id, fun y hy => List.mem_filterMap.2 ⟨some y, hL _ hy, rfl⟩⟩)
    let L := L0.filter fun w => decide (∃ t ∈ ts, t.Occurs (some w))
    let K : Set (List (Tm (Option Ag))) := {k | ∃ f : Var → Tm Ag, (∀ w ∈ L, f w ∈ G w) ∧
      ts.map (Tm.bind (bodyVal f)) = k}
    have hK : K.Finite := values_finite G L (fun w _ => hG w) _ fun f g hfg => by
      refine List.map_congr_left fun t ht => Tm.bind_congr fun o ho => ?_
      cases o with
      | none => rfl
      | some w =>
        have : w ∈ L := List.mem_filter.2 ⟨hL0 t ht w ho, by simpa using ⟨t, ht, ho⟩⟩
        simp only [bodyVal, hfg w this]
    let Q : List (Tm (Option Ag)) → Set (Tm Ag) := fun k =>
      {w : Tm Ag | ∃ as : List (Tm Ag), List.map (Tm.map (some : Ag → Option Ag)) as = k ∧
        W.compTrue x s (Atom.mk l.atom.pred (as ++ [w]))}
    have hQ : ∀ k, (Q k).Finite := by
      refine fun k => Set.Subsingleton.finite ?_
      rintro w ⟨as, rfl, h1⟩ w' ⟨as', h2, h3⟩
      have e := map_some_inj h2
      subst e
      exact hS.comp_functional x s (Atom.mk l.atom.pred (as' ++ [w])) (Atom.mk l.atom.pred (as' ++ [w']))
        hc hf rfl h1 h3 _ _ _ rfl rfl
    refine ⟨(⋃ k ∈ K, ⋃ w ∈ Q k, {u | Sub u w}) ∪
        ⋃ A ∈ s, ⋃ t ∈ {t | t ∈ A.args}, {u | Sub u t},
      (hK.biUnion fun k _ => (hQ k).biUnion fun w _ => Sub.finite w).union
        (hs.biUnion fun A _ => (List.finite_toSet A.args).biUnion fun t _ => Sub.finite t), fun a ha => ?_⟩
    · have hag' : (a.bodyLit W l).agent = x := by
        show W.agentOf (a.val l.agent) = x
        rw [hag]; exact ha.agent
      have h1 := (ha.lits _ hl hag').1 hneg
      obtain ⟨A, hA1, hA2⟩ : ∃ A : GAtom Ag, (a.bodyLit W l).atom = A.up ∧ (A ∈ s ∨ W.compTrue x s A) := by
        obtain ⟨A, hi, hA⟩ := trueAt_comp hS.wf (s := (a.bodyLit W l).atom) hc h1
        obtain ⟨A', hA'⟩ := bodyLit_ground (W := W) (a := a)
          ((show C.W4 (sig 𝒢) from ha.merged ▸ ha.isAct.wf.w4).1 l hl hc)
        exact ⟨A, by rw [hA'] at hi ⊢; rw [hi.eq_of_up], hA⟩
      have e1 : ts.map (Tm.bind (bodyVal a.val)) ++ [u.bind (bodyVal a.val)] =
          A.args.map (Tm.map some) := by
        have := congrArg Atom.args hA1
        rw [show (a.bodyLit W l).atom.args = l.atom.args.map (Tm.bind (bodyVal a.val)) from rfl,
          hargs] at this
        simpa [Atom.up] using this
      obtain ⟨as, bs, e2, e3, e4⟩ := List.map_eq_append_iff.1 e1.symm
      obtain ⟨w, rfl, e5⟩ := List.map_eq_singleton_iff.1 e4
      have hsub : Sub (a.val v) w := Sub.of_instance ho (e5 ▸ Tm.isInstance_map_some w)
      rcases hA2 with hA2 | hA2
      · exact .inr (Set.mem_biUnion hA2 (Set.mem_biUnion (show w ∈ A.args by rw [e2]; simp) hsub))
      refine .inl <| Set.mem_biUnion (show ts.map (Tm.bind (bodyVal a.val)) ∈ K from ⟨a.val, fun w hw => ?_, rfl⟩)
        (Set.mem_biUnion (x := w) ⟨as, e3, ?_⟩ ?_)
      · obtain ⟨t, ht, hw⟩ := of_decide_eq_true (List.mem_filter.1 hw).2
        exact hGa a ha t ht w hw
      · have : (⟨l.atom.pred, as ++ [w]⟩ : GAtom Ag) = A := by
          obtain ⟨p, args⟩ := A
          have hp := congrArg Atom.pred hA1
          simp only [Atom.up, Act.bodyLit] at hp e2 ⊢
          rw [hp, e2]
        rw [this]; exact hA2
      · exact hsub

end

/-! ## The acts -/

section
variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- The values that a volition has. -/
def headVals (i : Volition TS Ag) : Set (Tm Ag) :=
  (Tm.leaf '' i.parts) ∪ {u | ∃ l ∈ i.head, ∃ t ∈ l.atom.args, Sub (Tm.map some u) t}

theorem headVals_finite (a : Act TS Ag) : (headVals (a.volition W (sig 𝒢))).Finite := by
  have h1 : (a.participants W).Finite := by
    refine (a.imp.agents_finite.image fun x => W.agentOf (a.val x)).subset ?_
    rintro p ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  refine (h1.image _).union ?_
  have h2 : (⋃ l ∈ (a.volition W (sig 𝒢)).head, ⋃ t ∈ {t | t ∈ l.atom.args}, {u | Sub u t}).Finite :=
    (a.volition_finite W (sig 𝒢)).biUnion fun l _ => (List.finite_toSet _).biUnion fun t _ => Sub.finite t
  refine (h2.preimage (f := Tm.map some) (Tm.map_some_injective.injOn)).subset ?_
  rintro u ⟨l, hl, t, ht, h⟩
  exact Set.mem_biUnion hl (Set.mem_biUnion ht h)

variable (hS : Setting W 𝒢)
include hS

/-- The volition of an act has the value of each variable of the head of its implication. -/
theorem head_value {a : Act TS Ag} (ha : a.IsAct W 𝒢) {v : Var} (hv : v ∈ a.imp.headVars) :
    a.val v ∈ headVals (a.volition W (sig 𝒢)) := by
  have hf := ha.impIn.form hS.wf ha.mem
  obtain ⟨l, hl, hv⟩ := hv
  have hag : a.val l.agent ∈ headVals (a.volition W (sig 𝒢)) :=
    .inl ⟨_, ⟨l.agent, .inl ⟨l, hl, rfl⟩, rfl⟩, (Act.val_agent hf ha.wellTyped (.inl ⟨l, hl, rfl⟩)).symm⟩
  rcases hv with rfl | ⟨t, ht, ho⟩
  · exact hag
  · by_cases hr : (a.bodyLit W l).IsReflexive (sig 𝒢)
    · obtain ⟨-, -, h⟩ := hr
      have h1 : t.bind (bodyVal a.val) ∈ [Tm.leaf (some (W.agentOf (a.val l.agent)))] :=
        h ▸ List.mem_map_of_mem ht
      rw [List.mem_singleton] at h1
      have h2 : a.val v = Tm.leaf (W.agentOf (a.val l.agent)) := by
        have h3 : Sub (Tm.map some (a.val v)) (t.bind (bodyVal a.val)) := Sub.bind (σ := bodyVal a.val) ho
        rw [h1] at h3
        generalize hw : Tm.map some (a.val v) = w at h3
        cases h3
        exact Tm.map_some_injective (hw.trans (by simp [Tm.map]))
      rw [h2, ← Act.val_agent hf ha.wellTyped (.inl ⟨l, hl, rfl⟩)]
      exact hag
    · exact .inr ⟨_, Act.head_subset_volition (Act.mem_head.2 ⟨l, hl, rfl, hr⟩), _, List.mem_map_of_mem ht,
        Sub.bind (σ := bodyVal a.val) ho⟩

/-- Where a variable is in no literal of `C′`, its value is that of the initiator, or the head of an
implication with a guard has it. -/
theorem value_cases {a : Act TS Ag} (ha : a.IsAct W 𝒢) {v₀ v : Var}
    (h0 : v₀ ∈ (a.merged (sig 𝒢)).agents) (hv : v ∈ a.imp.vars) :
    (∃ w ∈ (a.merged (sig 𝒢)).vars, a.val v = a.val w) ∨
      (a.imp.guards ≠ [] ∧ v ∈ a.imp.headVars) ∨ a.val v = a.val v₀ := by
  have hf := ha.impIn.form hS.wf ha.mem
  have hwf := ha.impIn.wf hS.wf ha.mem
  have hbody : ∀ w ∈ a.imp.bodyVars, ∃ w' ∈ (a.merged (sig 𝒢)).vars, a.val w = a.val w' := by
    rintro w ⟨l, hl, h⟩
    refine ⟨a.imp.rep a.val w, .inl (.inr ⟨Lit.ren (a.imp.rep a.val) l, Imp.mem_merge_body.2 ⟨l, hl, rfl⟩, ?_⟩),
      (Imp.val_rep (val := a.val) w).symm⟩
    rcases h with rfl | ⟨t, ht, ho⟩
    · exact .inl rfl
    · exact .inr ⟨_, List.mem_map_of_mem ht, Tm.occurs_map_of_occurs (f := Option.map _) ho⟩
  rcases hv with (hv | hv) | hv
  · by_cases hg : a.imp.guards = []
    · obtain ⟨l, hl, hv⟩ := hv
      by_cases hself : (Lit.ren (a.imp.rep a.val) l).IsSelf (sig 𝒢)
      · -- the literal is `x:φ(x)`, and the value is that of its agent
        have hval : a.val v = a.val l.agent := by
          rcases hv with rfl | ⟨t, ht, ho⟩
          · rfl
          · obtain ⟨-, -, h⟩ := hself
            have h1 : t.map (Option.map (a.imp.rep a.val)) ∈ [Tm.leaf (some (a.imp.rep a.val l.agent))] :=
              h ▸ List.mem_map_of_mem ht
            rw [List.mem_singleton] at h1
            have h2 := Tm.occurs_map_of_occurs (f := Option.map (a.imp.rep a.val)) ho
            rw [h1, Tm.occurs_leaf] at h2
            injection h2 with h2
            rw [← Imp.val_rep (C := a.imp) (val := a.val) v, h2, Imp.val_rep (val := a.val)]
        have hla : l.agent ∈ a.imp.agents := .inl ⟨l, hl, rfl⟩
        obtain ⟨y, hy, hy0⟩ := Imp.merge_agents h0
        have hy1 : a.val v₀ = a.val y := by rw [← hy0, Imp.val_rep (val := a.val)]
        rw [hval]
        by_cases hey : l.agent = y
        · exact .inr (.inr (by rw [hy1, hey]))
        · -- the graph of the implication is connected
          left
          have hc : a.imp.Connected (sig 𝒢) l.agent y := by
            rcases hwf.w9 with h | h
            · exact h _ hla _ hy
            · obtain ⟨w, -, h | h⟩ := h _ hla
              · rw [hg] at h; simp at h
              · exact absurd hg h.1
          refine hbody _ ?_
          rcases Relation.ReflTransGen.cases_head hc with h | ⟨b, h, -⟩
          · exact absurd h hey
          · rcases h with h | h
            · obtain ⟨-, -, -, l', h1, -⟩ := h
              exact ⟨l', h1.1, .inl h1.2.2.1⟩
            · obtain ⟨-, -, -, l', h1, h2⟩ := h
              exact ⟨l', h1.1, .inr h2⟩
      · refine .inl ⟨a.imp.rep a.val v, .inl (.inl ⟨_, Imp.mem_merge_head.2 ⟨l, hl, rfl, hself⟩, ?_⟩),
          (Imp.val_rep (val := a.val) v).symm⟩
        rcases hv with rfl | ⟨t, ht, ho⟩
        · exact .inl rfl
        · exact .inr ⟨_, List.mem_map_of_mem ht, Tm.occurs_map_of_occurs (f := Option.map _) ho⟩
    · exact .inr (.inl ⟨hg, hv⟩)
  · exact .inl (hbody v hv)
  · exact .inl ⟨a.imp.rep a.val v, .inr (Imp.mem_merge_guards.2 ⟨v, hv, rfl⟩),
      (Imp.val_rep (val := a.val) v).symm⟩

omit hS in
theorem vars_finite (C : Imp TS) : C.vars.Finite := by
  obtain ⟨L, hL⟩ := C.exists_vars
  exact (List.finite_toSet L).subset hL

omit hS in
/-- An implication has finitely many implications `C′`. -/
theorem merged_finite (C : Imp TS) :
    {C' : Imp TS | ∃ a : Act TS Ag, a.imp = C ∧ a.merged (sig 𝒢) = C'}.Finite := by
  classical
  let L := (vars_finite C).toFinset.toList
  have hL : ∀ v, v ∈ L ↔ v ∈ C.vars := fun v => by simp [L]
  refine (values_finite (X := Var) (fun _ => C.vars) L (fun _ _ => vars_finite C)
    (fun f => ({ head := (C.head.map (Lit.ren fun v => if v ∈ C.vars then f v else v)).filter
                  (fun l => decide (¬ l.IsSelf (sig 𝒢)))
                 body := C.body.map (Lit.ren fun v => if v ∈ C.vars then f v else v)
                 guards := C.guards.map fun v => if v ∈ C.vars then f v else v
                 ty := C.ty
                 one := C.one } : Imp TS)) fun f g h => ?_).subset ?_
  · have : (fun v => if v ∈ C.vars then f v else v) = fun v => if v ∈ C.vars then g v else v := by
      funext v; split
      · rename_i hv; exact h v ((hL v).2 hv)
      · rfl
    simp only [this]
  · rintro C' ⟨a, rfl, rfl⟩
    have hr : (fun v => if v ∈ a.imp.vars then a.imp.rep a.val v else v) = a.imp.rep a.val := by
      funext v; split
      · rfl
      · rename_i hv; exact (Imp.rep_of_not fun h => hv h.1).symm
    refine ⟨a.imp.rep a.val, fun v hv => ?_, ?_⟩
    · by_cases h : TS.overAgents (a.imp.ty v)
      · exact (Imp.rep_spec ((hL v).1 hv) h).1
      · rw [Imp.rep_of_not fun h' => h h'.2]; exact (hL v).1 hv
    · simp only [hr]; rfl

/-- "So its acts that are ready at the agent in an agent state are finitely many": the acts of finitely many
contracts, of which the agent is an initiator, whose conditions on it hold, and with one of finitely many volitions if they have a guard. -/
theorem acts_finite (h𝒢 : 𝒢.Finite) (p : P) {s : LocalState Ag} (hs : s.Finite)
    {I : Set (Volition TS Ag)} (hI : I.Finite) :
    {g : ActOver W 𝒢 P | InitiatorAt W 𝒢 g.1 p.1 ∧ ReadyAt W 𝒢 g.1 p.1 s ∧
      (g.1.guards W ≠ ∅ → g.1.volition W (sig 𝒢) ∈ I)}.Finite := by
  classical
  obtain ⟨x, hx⟩ := p
  let I' : Set (Volition TS Ag) := {i | i ∈ I ∧ ∃ a : Act TS Ag, a.volition W (sig 𝒢) = i}
  let H : Set (Tm Ag) := ⋃ i ∈ I', headVals i
  have hH : H.Finite := (hI.subset fun i (h : i ∈ I') => h.1).biUnion fun i hi => by
    obtain ⟨-, a, rfl⟩ := hi; exact headVals_finite a
  -- the acts of one implication, with one `C′` and one initiator
  let T : Contract TS → Imp TS → Imp TS → Var → Set (Act TS Ag) := fun G C C' v₀ =>
    {a | a.contract = G ∧ a.imp = C ∧ HasValues W 𝒢 C' v₀ x s H a ∧ C'.Initiator (sig 𝒢) v₀ ∧ a.Bare ∧
      (a.imp.guards ≠ [] → a.volition W (sig 𝒢) ∈ I')}
  have hT : ∀ G C C' v₀, (T G C C' v₀).Finite := by
    intro G C C' v₀
    by_cases hin : C'.Initiator (sig 𝒢) v₀
    swap
    · refine Set.finite_empty.subset ?_
      rintro a ⟨-, -, -, h, -⟩; exact (hin h).elim
    have hF : ∀ w, ∃ F : Set (Tm Ag), F.Finite ∧
        (w ∈ C'.vars → ∀ a, HasValues W 𝒢 C' v₀ x s H a → a.val w ∈ F) := by
      intro w
      by_cases hw : w ∈ C'.vars
      · by_cases hne : w = v₀
        · subst hne
          exact ⟨{Tm.leaf x}, Set.finite_singleton _, fun _ a ha => by
            rw [Set.mem_singleton_iff, merged_val ha.isAct (ha.merged ▸ hin.1), ha.agent]⟩
        · obtain ⟨F, h1, h2⟩ := given_finite (x := x) hS hs hH hin.1 (hin.2 w hw hne)
          exact ⟨F, h1, fun _ => h2⟩
      · exact ⟨∅, Set.finite_empty, fun h => absurd h hw⟩
    choose F hF1 hF2 using hF
    let U : Set (Tm Ag) := (⋃ w ∈ C'.vars, F w) ∪ H ∪ {Tm.leaf x}
    have hU : U.Finite := (((vars_finite C').biUnion fun w _ => hF1 w).union hH).union
      (Set.finite_singleton _)
    let L := (vars_finite C).toFinset.toList
    have hL : ∀ v, v ∈ L ↔ v ∈ C.vars := fun v => by simp [L]
    refine (values_finite (fun _ => U) L (fun _ _ => hU)
      (fun f => (⟨G, C, fun v => if v ∈ C.vars then f v else Tm.const (.int 0)⟩ : Act TS Ag))
      fun f g h => ?_).subset ?_
    · congr 1; funext v; split
      · rename_i hv; exact h v ((hL v).2 hv)
      · rfl
    · rintro a ⟨rfl, rfl, ha, -, hb, hgi⟩
      refine ⟨a.val, fun v hv => ?_, ?_⟩
      · have h0 : v₀ ∈ (a.merged (sig 𝒢)).agents := by rw [ha.merged]; exact hin.1
        rcases value_cases hS ha.isAct h0 ((hL v).1 hv) with ⟨w, hw, h⟩ | ⟨h1, h2⟩ | h
        · rw [h]; rw [ha.merged] at hw
          exact .inl (.inl (Set.mem_biUnion hw (hF2 w hw a ha)))
        · exact .inl (.inr (Set.mem_biUnion (hgi h1) (head_value hS ha.isAct h2)))
        · rw [h, merged_val ha.isAct h0, ha.agent]; exact .inr rfl
      · obtain ⟨G, C, f⟩ := a
        congr 1; funext v; split
        · rfl
        · rename_i hv; exact (hb v hv).symm
  have hC : ∀ G : Contract TS, {C | G.ImpIn C}.Finite := by
    intro G
    refine ((Set.finite_singleton G.impliedUndertaking).union
      ((List.finite_toSet G.imps).image fun n => G.withUndertakings n.imp)).subset ?_
    rintro C (h | ⟨n, hn, h⟩)
    · exact .inl h
    · exact .inr ⟨n, hn, h.symm⟩
  have hall : (⋃ G ∈ 𝒢, ⋃ C ∈ {C | G.ImpIn C},
      ⋃ C' ∈ {C' : Imp TS | ∃ a : Act TS Ag, a.imp = C ∧ a.merged (sig 𝒢) = C'},
        ⋃ v₀ ∈ C'.vars, T G C C' v₀).Finite :=
    h𝒢.biUnion fun G _ => (hC G).biUnion fun C _ => (merged_finite C).biUnion fun C' _ =>
      (vars_finite C').biUnion fun v₀ _ => hT G C C' v₀
  refine (hall.preimage (f := fun g : ActOver W 𝒢 P => g.1) Subtype.val_injective.injOn).subset ?_
  rintro ⟨a, ha, ho, hf⟩ ⟨⟨v₀, h1, h2⟩, h3, h4⟩
  have hb : a.Bare := hf ▸ (Act.first_spec hS.wf ha).2.1
  have hgi : a.imp.guards ≠ [] → a.volition W (sig 𝒢) ∈ I' := by
    intro h
    refine ⟨h4 fun h' => ?_, a, rfl⟩
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h
    exact (Set.eq_empty_iff_forall_notMem.1 h') _ ⟨y, hy, rfl⟩
  refine Set.mem_biUnion ha.mem (Set.mem_biUnion ha.impIn (Set.mem_biUnion ⟨a, rfl, rfl⟩
    (Set.mem_biUnion (Imp.agents_subset_vars h1.1)
      ⟨rfl, rfl, ⟨ha, rfl, h2, fun l hl => h3.body _ (Act.mem_body_merged.2 ⟨l, hl, rfl⟩), ?_⟩, h1, hb, hgi⟩)))
  intro hg v hv
  have hg' : a.imp.guards ≠ [] := by
    rintro h; exact hg (by simp [Act.merged, Imp.merge, h])
  rcases hv with hv | hv
  swap
  · refine Set.mem_biUnion (hgi hg') (.inl ⟨W.agentOf (a.val v), ?_, (merged_val ha hv).symm⟩)
    obtain ⟨y, hy, rfl⟩ := Imp.merge_agents hv
    exact ⟨y, hy, by rw [Imp.val_rep (C := a.imp) (val := a.val)]⟩
  obtain ⟨w, hw, he⟩ : ∃ w ∈ a.imp.headVars, a.val v = a.val w := by
    obtain ⟨l, hl, h⟩ := hv
    obtain ⟨l0, hl0, rfl, -⟩ := Imp.mem_merge_head.1 hl
    rcases h with rfl | ⟨t, ht, h⟩
    · exact ⟨l0.agent, ⟨l0, hl0, .inl rfl⟩, Imp.val_rep (val := a.val) _⟩
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
      obtain ⟨o, ho, h⟩ := Tm.occurs_map.1 h
      cases o with
      | none => simp at h
      | some w =>
        injection h with h
        exact ⟨w, ⟨l0, hl0, .inr ⟨t0, ht0, ho⟩⟩, by rw [h, Imp.val_rep (val := a.val)]⟩
  rw [he]
  exact Set.mem_biUnion (hgi hg') (head_value hS ha hw)

end

section
variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- W7 of the Calculus gives what `Sys.Finitary` has, where `𝒢` is finite. -/
theorem contracts_finitary (hS : Setting W 𝒢) (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P) :
    (sysOf W 𝒢 P Ch.rules).Finitary := by
  intro x s I hs hI
  refine (acts_finite hS h𝒢 x hs hI).subset ?_
  rintro g ⟨h1, h2, h3⟩
  exact ⟨h1, h2, fun h => h3 fun h' => h (guards_empty hS Ch h')⟩

/-- Proposition (Rest), of the contracts of the Calculus: "A correct run of `M(𝒢)` over `P` with finitely many
transitions by Will and by Decide with the commit is finite."
Difference: reading.  Decision 219. -/
theorem rest_contracts [Finite P] [LinearOrder P] (hS : Setting W 𝒢) (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P)
    (r : PRun (sysOf W 𝒢 P Ch.rules)) (hr : r.CorrectWith ∅)
    (hw : Ev fun n => ∀ x v, r.label n ≠ some (.will x v))
    (hc : Ev fun n => ∀ x e g, r.label n ≠ some (.loc x (.commit e g))) : ∃ n, r.label n = none :=
  rest (contracts_wf hS Ch) (contracts_acts hS Ch) (contracts_finitary hS h𝒢 Ch) hr hw hc

end

end Grassroots.IVMAT
