/-
Grassroots Contracts Calculus, Appendix A, proof of Lemma (Extension): "the ground terms" are
countably many, and "so the acts with participants in `P` are countably many".
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 081d6300,
sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Same
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Nat.Pairing

namespace Grassroots.Calculus

instance : Countable Char :=
  Function.Injective.countable (f := Char.toNat)
    (Function.LeftInverse.injective (g := Char.ofNat) Char.ofNat_toNat)

instance : Countable String :=
  Function.Injective.countable (f := String.toList) (fun _ _ h => String.toList_inj.1 h)

deriving instance Countable for Const
deriving instance Countable for Pred

/-- A term as a tree with no list, for counting. -/
inductive TmCode (α : Type) : Type
  | leaf (a : α)
  | const (c : Const)
  | app (f : String) (args : TmCode α)
  | nil
  | cons (t ts : TmCode α)
  deriving Countable

namespace TmCode
variable {α : Type}

mutual
/-- The term of a code. -/
def toTm : TmCode α → Tm α
  | leaf a => Tm.leaf a
  | const c => Tm.const c
  | app f args => Tm.app f (toList args)
  | nil => Tm.const (Const.int 0)
  | cons _ _ => Tm.const (Const.int 0)
/-- The list of terms of a code. -/
def toList : TmCode α → List (Tm α)
  | cons t ts => toTm t :: toList ts
  | _ => []
end

theorem toTm_surjective : Function.Surjective (toTm : TmCode α → Tm α) := by
  intro t
  induction t using Tm.induct with
  | hleaf a => exact ⟨leaf a, by simp [toTm]⟩
  | hconst c => exact ⟨const c, by simp [toTm]⟩
  | happ f ts ih =>
    have : ∃ b : TmCode α, toList b = ts := by
      induction ts with
      | nil => exact ⟨nil, by simp [toList]⟩
      | cons t ts iht =>
        obtain ⟨bt, hbt⟩ := ih t List.mem_cons_self
        obtain ⟨bts, hbts⟩ := iht (fun t ht => ih t (List.mem_cons_of_mem _ ht))
        exact ⟨cons bt bts, by simp [toList, hbt, hbts]⟩
    obtain ⟨b, hb⟩ := this
    exact ⟨app f b, by simp [toTm, hb]⟩

end TmCode

instance {α : Type} [Countable α] : Countable (Tm α) :=
  TmCode.toTm_surjective.countable

instance {τ : Type} [Countable τ] : Countable (Atom τ) :=
  Function.Injective.countable (f := fun a : Atom τ => (a.pred, a.args))
    (fun a b h => by cases a; cases b; simp_all)

instance {A τ : Type} [Countable A] [Countable τ] : Countable (Lit A τ) :=
  Function.Injective.countable (f := fun l : Lit A τ => (l.neg, l.agent, l.atom))
    (fun a b h => by cases a; cases b; simp_all)

/-! ## The acts -/

/-- A term has finitely many leaves. -/
theorem Tm.exists_leaves {α : Type} (t : Tm α) : ∃ L : List α, ∀ a, t.Occurs a → a ∈ L := by
  induction t using Tm.induct with
  | hleaf b => exact ⟨[b], fun a h => by simpa using h⟩
  | hconst c => exact ⟨[], fun a h => absurd h Tm.not_occurs_const⟩
  | happ f ts ih =>
    have : ∃ L : List α, ∀ t ∈ ts, ∀ a, t.Occurs a → a ∈ L := by
      induction ts with
      | nil => exact ⟨[], fun t ht => by simp at ht⟩
      | cons t ts iht =>
        obtain ⟨L1, h1⟩ := ih t List.mem_cons_self
        obtain ⟨L2, h2⟩ := iht (fun t ht => ih t (List.mem_cons_of_mem _ ht))
        refine ⟨L1 ++ L2, fun u hu a ha => ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · exact List.mem_append_left _ (h1 a ha)
        · exact List.mem_append_right _ (h2 u hu a ha)
    obtain ⟨L, hL⟩ := this
    refine ⟨L, fun a h => ?_⟩
    obtain ⟨t, ht, ha⟩ := Tm.occurs_app.1 h
    exact hL t ht a ha

theorem exists_list_of_mem {α β : Type} (R : α → β → Prop) (l : List α)
    (h : ∀ x ∈ l, ∃ L : List β, ∀ y, R x y → y ∈ L) : ∃ L : List β, ∀ x ∈ l, ∀ y, R x y → y ∈ L := by
  induction l with
  | nil => exact ⟨[], fun x hx => by simp at hx⟩
  | cons x l ih =>
    obtain ⟨L1, h1⟩ := h x List.mem_cons_self
    obtain ⟨L2, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨L1 ++ L2, fun u hu y hy => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact List.mem_append_left _ (h1 y hy)
    · exact List.mem_append_right _ (h2 u hu y hy)

/-- An implication has finitely many universally quantified variables. -/
theorem Imp.exists_vars {TS : TypeSystem} (C : Imp TS) : ∃ L : List Var, ∀ x ∈ C.vars, x ∈ L := by
  have key : ∀ l : BLit, ∃ L : List Var, ∀ x,
      (l.agent = x ∨ ∃ t ∈ l.atom.args, t.Occurs (some x)) → x ∈ L := by
    intro l
    obtain ⟨L, hL⟩ := exists_list_of_mem (fun (t : Tm (Option Var)) x => t.Occurs (some x))
      l.atom.args (fun t _ => by
        obtain ⟨L, hL⟩ := t.exists_leaves
        exact ⟨L.filterMap id, fun y hy => List.mem_filterMap.2 ⟨some y, hL _ hy, rfl⟩⟩)
    refine ⟨l.agent :: L, fun x hx => ?_⟩
    rcases hx with rfl | ⟨t, ht, hx⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hL t ht x hx)
  obtain ⟨L1, h1⟩ := exists_list_of_mem
    (fun (l : BLit) x => l.agent = x ∨ ∃ t ∈ l.atom.args, t.Occurs (some x)) C.head
    (fun l _ => key l)
  obtain ⟨L2, h2⟩ := exists_list_of_mem
    (fun (l : BLit) x => l.agent = x ∨ ∃ t ∈ l.atom.args, t.Occurs (some x)) C.body
    (fun l _ => key l)
  refine ⟨L1 ++ L2 ++ C.guards, ?_⟩
  rintro x ((⟨l, hl, hx⟩ | ⟨l, hl, hx⟩) | hx)
  · simp [h1 l hl x hx]
  · simp [h2 l hl x hx]
  · have : x ∈ C.guards := hx
    simp [this]

section
variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)}

open Classical in
/-- The contract with a canonical text. -/
noncomputable def contractOf (𝒢 : Set (Contract TS)) (T : String) : Contract TS :=
  if h : ∃ G ∈ 𝒢, G.text = T then Classical.choose h else ⟨"", "", [], [], []⟩

/-- An implication of a contract in a set of contracts, by its place. -/
noncomputable def impOf (G : Contract TS) : ℕ → Imp TS
  | 0 => G.impliedUndertaking
  | k + 1 => match G.imps[k]? with
    | some n => G.withUndertakings n.imp
    | none => G.impliedUndertaking

/-- The act of a canonical text, a place of an implication, and the values of its variables. -/
noncomputable def actOf (𝒢 : Set (Contract TS)) (x : String × ℕ × List (Tm Ag)) :
    Act TS Ag :=
  let C := impOf (contractOf 𝒢 x.1) x.2.1
  ⟨contractOf 𝒢 x.1, C,
    fun v => x.2.2.getD ((Classical.choose C.exists_vars).idxOf v) (Tm.const (.int 0))⟩

theorem exists_actOf (hS : ContractSet.WellFormed 𝒢) {a : Act TS Ag} (ha : a.IsAct W 𝒢) :
    ∃ x, a.Agree (actOf 𝒢 x) := by
  have h1 : contractOf 𝒢 a.contract.text = a.contract := by
    have hex : ∃ G ∈ 𝒢, G.text = a.contract.text := ⟨_, ha.mem, rfl⟩
    simp only [contractOf, hex, dite_true]
    exact hS.s1 _ (Classical.choose_spec hex).1 _ ha.mem (Classical.choose_spec hex).2
  have h2 : ∃ k, impOf a.contract k = a.imp := by
    rcases ha.impIn with h | ⟨n, hn, h⟩
    · exact ⟨0, h.symm⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hn
      exact ⟨k + 1, by simp only [impOf, hk]; exact h.symm⟩
  obtain ⟨k, hk⟩ := h2
  obtain ⟨G, C, g⟩ := a
  simp only at h1 hk
  subst hk
  refine ⟨(G.text, k, (Classical.choose (impOf G k).exists_vars).map g), ?_⟩
  refine ⟨h1.symm, ?_, ?_⟩
  · simp only [actOf, h1]
  · intro x hx
    simp only [actOf, h1]
    have hm := Classical.choose_spec (impOf G k).exists_vars x hx
    have hlt := List.idxOf_lt_length_of_mem hm
    simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt]

/-- "Let `g₁, g₂, …` enumerate them, with repetitions": each act is at infinitely many places of the
enumeration. -/
theorem exists_schedule (hS : ContractSet.WellFormed 𝒢) (W : World TS Ag) :
    ∃ σ : ℕ → Act TS Ag, ∀ a : Act TS Ag, a.IsAct W 𝒢 → ∀ N, ∃ k, N ≤ k ∧ a.Agree (σ k) := by
  have := W.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (String × ℕ × List (Tm Ag))
  refine ⟨fun k => actOf 𝒢 (f (Nat.unpair k).1), fun a ha N => ?_⟩
  obtain ⟨x, hx⟩ := exists_actOf hS ha
  obtain ⟨j, rfl⟩ := hf x
  exact ⟨Nat.pair j N, Nat.right_le_pair j N, by simpa using hx⟩

end

end Grassroots.Calculus
