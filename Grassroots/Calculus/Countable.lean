/-
Grassroots Contracts Calculus, Appendix A, proof of Lemma (Extension): "the ground terms" are
countably many, and "so the volitions over `P` are countably many".
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5,
sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Semantics
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.DeriveCountable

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

/-- The volitions with finitely many participants and a finite head are countably many. -/
theorem countable_finite_volitions {Ag : Type} [Countable Ag] :
    {i : Volition Ag | i.parts.Finite ∧ i.head.Finite}.Countable := by
  have h1 : {s : Set Ag | s.Finite ∧ s ⊆ Set.univ}.Countable :=
    Set.countable_ofPred_finite_subset Set.countable_univ
  have h2 : {s : Set (GLit Ag) | s.Finite ∧ s ⊆ Set.univ}.Countable :=
    Set.countable_ofPred_finite_subset Set.countable_univ
  refine ((h1.prod h2).image (fun x : Set Ag × Set (GLit Ag) => (⟨x.1, x.2⟩ : Volition Ag))).mono ?_
  rintro ⟨A, h⟩ ⟨hA, hh⟩
  exact ⟨(A, h), ⟨⟨hA, Set.subset_univ _⟩, ⟨hh, Set.subset_univ _⟩⟩, rfl⟩

end Grassroots.Calculus
