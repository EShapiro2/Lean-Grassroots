/-
Grassroots Contracts Calculus, Section 3.1, Definition (Syntax): terms, atoms and literals.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 05102100, sections/01b-contract-object.tex.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Use
import Mathlib.Tactic.Push

namespace Grassroots.Calculus

/-- A variable, by its name.  The anonymous variable has no name; see `Tm`.
"Variables are written `x, y, z, …`, and each occurrence of the anonymous variable `_` is a
different variable."
Difference: representation.  Decision 93. -/
abbrev Var := String

/-- "A constant is an integer, a rational number or a string."  A string that is a value of the
type contract, the canonical text of a contract, is `text s`; any other string is `str s`.
Difference: representation.  Decision 38. -/
inductive Const
  | int (n : Int)
  | rat (q : Rat)
  | str (s : String)
  | text (s : String)
  deriving DecidableEq

/-- Terms with leaves in `α`: a leaf, a constant, or a compound term `f(t₁, …, tₖ)`.
* `Tm Var`: a term of a head; its leaves are variables.
* `Tm (Option Var)`: a term of a body; the leaf `none` is the anonymous variable.
* `Tm Ag`: a ground term; its leaves are agents.
* `Tm (Option Ag)`: a term of the body of a ground instance.
"With `f` a functor and `φ` the name of a predicate, of arity `k`:" "term `t ::= x | _ | constant | f(t₁, …,
tₖ)` atom `s ::= φ(t₁, …, tₖ)` agent literal `ℓ ::= x:s | ¬x:s` implication `C ::= H ← B` guarded
by `Q`"
Difference: representation.  Decision 93. -/
inductive Tm (α : Type) : Type
  | leaf (a : α)
  | const (c : Const)
  | app (f : String) (args : List (Tm α))

namespace Tm
variable {α β γ : Type}

/-- Substitution of terms for leaves. -/
def bind (σ : α → Tm β) : Tm α → Tm β
  | leaf a => σ a
  | const c => const c
  | app f ts => app f (ts.map (bind σ))

@[simp] theorem bind_leaf (σ : α → Tm β) (a : α) : bind σ (leaf a) = σ a := by simp [bind]
@[simp] theorem bind_const (σ : α → Tm β) (c : Const) : bind σ (const c) = const c := by
  simp [bind]
@[simp] theorem bind_app (σ : α → Tm β) (f : String) (ts : List (Tm α)) :
    bind σ (app f ts) = app f (ts.map (bind σ)) := by simp [bind]

/-- Renaming of leaves. -/
def map (f : α → β) (t : Tm α) : Tm β := bind (fun a => leaf (f a)) t

theorem induct {motive : Tm α → Prop} (hleaf : ∀ a, motive (leaf a))
    (hconst : ∀ c, motive (const c))
    (happ : ∀ f ts, (∀ t ∈ ts, motive t) → motive (app f ts)) : ∀ t, motive t
  | leaf a => hleaf a
  | const c => hconst c
  | app f ts => happ f ts (fun t _ => induct hleaf hconst happ t)

/-- `a` occurs in the term. -/
inductive Occurs (a : α) : Tm α → Prop
  | leaf : Occurs a (leaf a)
  | app {f : String} {ts : List (Tm α)} {t : Tm α} : t ∈ ts → Occurs a t → Occurs a (app f ts)

@[simp] theorem occurs_leaf {a b : α} : Occurs a (leaf b) ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .leaf

@[simp] theorem not_occurs_const {a : α} {c : Const} : ¬ Occurs a (const c) := by
  intro h; cases h

theorem occurs_app {a : α} {f : String} {ts : List (Tm α)} :
    Occurs a (app f ts) ↔ ∃ t ∈ ts, Occurs a t := by
  constructor
  · intro h; cases h with | app hm ho => exact ⟨_, hm, ho⟩
  · rintro ⟨t, hm, ho⟩; exact .app hm ho

theorem occurs_bind {σ : α → Tm β} {b : β} {t : Tm α} :
    Occurs b (bind σ t) ↔ ∃ a, Occurs a t ∧ Occurs b (σ a) := by
  induction t using induct with
  | hleaf a => simp
  | hconst c => simp
  | happ f ts ih =>
    simp only [bind_app, occurs_app, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, ho⟩
      obtain ⟨a, h1, h2⟩ := (ih t ht).1 ho
      exact ⟨a, ⟨t, ht, h1⟩, h2⟩
    · rintro ⟨a, ⟨t, ht, h1⟩, h2⟩
      exact ⟨_, ⟨t, ht, rfl⟩, (ih t ht).2 ⟨a, h1, h2⟩⟩

theorem occurs_map {f : α → β} {b : β} {t : Tm α} :
    Occurs b (map f t) ↔ ∃ a, Occurs a t ∧ b = f a := by
  simp [map, occurs_bind]

theorem occurs_map_of_occurs {f : α → β} {a : α} {t : Tm α} (h : Occurs a t) :
    Occurs (f a) (map f t) := occurs_map.2 ⟨a, h, rfl⟩

theorem bind_bind (σ : α → Tm β) (τ : β → Tm γ) (t : Tm α) :
    bind τ (bind σ t) = bind (fun a => bind τ (σ a)) t := by
  induction t using induct with
  | hleaf a => simp
  | hconst c => simp
  | happ f ts ih =>
    simp only [bind_app, List.map_map, app.injEq, true_and]
    exact List.map_congr_left (fun t ht => ih t ht)

theorem bind_congr {σ τ : α → Tm β} {t : Tm α} (h : ∀ a, Occurs a t → σ a = τ a) :
    bind σ t = bind τ t := by
  induction t using induct with
  | hleaf a => simpa using h a .leaf
  | hconst c => simp
  | happ f ts ih =>
    simp only [bind_app, app.injEq, true_and]
    exact List.map_congr_left (fun t ht => ih t ht (fun a ha => h a (.app ht ha)))

theorem bind_leaf_eq (t : Tm α) : bind leaf t = t := by
  induction t using induct with
  | hleaf a => simp
  | hconst c => simp
  | happ f ts ih =>
    simp only [bind_app, app.injEq, true_and]
    conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left (fun t ht => by simpa using ih t ht)

/-- A term with the anonymous variable `none`, and a term that is an instance of it:
each occurrence of the anonymous variable has a term in its place.
The term `r` has a leaf `Sum.inr u` at each occurrence, with `u` the term in its place. -/
def IsInstance (pat : Tm (Option α)) (t : Tm α) : Prop :=
  ∃ r : Tm (α ⊕ Tm α), pat = map (Sum.elim some (fun _ => none)) r ∧ t = bind (Sum.elim leaf id) r

theorem isInstance_map_some (t : Tm α) : IsInstance (map some t) t := by
  refine ⟨map Sum.inl t, ?_, ?_⟩
  · simp only [map, bind_bind, bind_leaf, Sum.elim_inl]
  · simp only [map, bind_bind, bind_leaf, Sum.elim_inl, bind_leaf_eq]

theorem isInstance_anon (t : Tm α) : IsInstance (leaf none) t :=
  ⟨leaf (Sum.inr t), by simp [map], by simp⟩

theorem IsInstance.occurs {pat : Tm (Option α)} {t : Tm α} (h : IsInstance pat t) {a : α}
    (ha : Occurs (some a) pat) : Occurs a t := by
  obtain ⟨r, rfl, rfl⟩ := h
  obtain ⟨x, hx, hxa⟩ := occurs_map.1 ha
  cases x with
  | inl a' =>
    simp only [Sum.elim_inl, Option.some.injEq] at hxa
    subst hxa
    exact occurs_bind.2 ⟨_, hx, by simp⟩
  | inr u => simp at hxa

/-! ### Renaming of leaves -/

theorem map_map (f : α → β) (g : β → γ) (t : Tm α) :
    map g (map f t) = map (fun a => g (f a)) t := by
  simp only [map, bind_bind, bind_leaf]

theorem map_id (t : Tm α) : map (fun a => a) t = t := bind_leaf_eq t

theorem map_eq_map {f g : α → β} {t : Tm α} (h : map f t = map g t) :
    ∀ a, t.Occurs a → f a = g a := by
  induction t using induct with
  | hleaf b =>
    intro a ha
    simp only [map, bind_leaf, leaf.injEq] at h
    rw [occurs_leaf] at ha
    rw [ha]
    exact h
  | hconst c => intro a ha; exact absurd ha not_occurs_const
  | happ n ts ih =>
    intro a ha
    simp only [map, bind_app, app.injEq, true_and] at h
    obtain ⟨t, ht, ho⟩ := occurs_app.1 ha
    exact ih t ht (List.map_inj_left.1 h t ht) a ho

theorem map_bind (f : β → γ) (σ : α → Tm β) (t : Tm α) :
    map f (bind σ t) = bind (fun a => map f (σ a)) t := by
  simp only [map, bind_bind]

theorem bind_map (f : α → β) (σ : β → Tm γ) (t : Tm α) :
    bind σ (map f t) = bind (fun a => σ (f a)) t := by
  simp only [map, bind_bind, bind_leaf]

theorem map_cancel {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a) (t : Tm α) :
    map g (map f t) = t := by
  rw [map_map]
  simp only [h]
  exact map_id t

theorem map_injective {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a) :
    Function.Injective (map f : Tm α → Tm β) :=
  Function.LeftInverse.injective (g := map g) (map_cancel h)

theorem map_eq_leaf {f : α → β} {t : Tm α} {b : β} :
    map f t = leaf b ↔ ∃ a, t = leaf a ∧ f a = b := by
  cases t <;> simp [map]

/-- An instance of a term with the anonymous variable, with its leaves renamed. -/
theorem IsInstance.map (f : α → β) {pat : Tm (Option α)} {t : Tm α} (h : IsInstance pat t) :
    IsInstance (Tm.map (Option.map f) pat) (Tm.map f t) := by
  obtain ⟨r, rfl, rfl⟩ := h
  refine ⟨Tm.map (Sum.map f (Tm.map f)) r, ?_, ?_⟩
  · rw [map_map, map_map]
    congr 1
    funext x
    cases x <;> rfl
  · rw [map_bind, bind_map]
    congr 1
    funext x
    cases x <;> simp [Tm.map]

end Tm

/-- A predicate.  `person` and `undertake` are of every set of contracts.  By S3, each other
predicate that a contract declares is a pair of the canonical text of that contract and a name.
"Each predicate that a contract `G` of `𝒢` declares, other than `person`, is a pair of the canonical
text of `G` and the name of the predicate."
Difference: representation.  Decision 93. -/
inductive Pred
  | person
  | undertake
  | decl (text name : String)
  deriving DecidableEq

/-- An atom `φ(t₁, …, tₖ)` with terms in `τ`.
"term `t` atom `s ::= φ(t₁, …, tₖ)` agent literal"
Difference: representation.  Decision 93. -/
structure Atom (τ : Type) where
  pred : Pred
  args : List τ

/-- An agent literal: `x:s` if `neg = false`, and `¬x:s` if `neg = true`.
An agent literal `x:s` is an agent atom.
"In an agent literal, `x` is a variable over agents, and `x:s` is an agent atom."
Difference: representation.  Decision 93. -/
structure Lit (A τ : Type) where
  neg : Bool
  agent : A
  atom : Atom τ

end Grassroots.Calculus
