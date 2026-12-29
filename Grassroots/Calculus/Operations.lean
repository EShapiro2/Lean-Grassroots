/-
Grassroots Contracts Calculus, Section 4.1: the operations on well-formed contracts, inheritance, and
Proposition "The operations produce syntactically grassroots contracts".
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 29b5f61d, sections/01c-algebra.tex.
-/
import Grassroots.Calculus.Syntax
import Mathlib.Data.List.InsertIdx

namespace Grassroots.Calculus

variable {TS : TypeSystem}

/-! ## Implications: augmenting is transitive, and kept by a renaming -/

namespace Imp

theorem Augments.trans {C D E : Imp TS} (h : C.Augments D) (h' : D.Augments E) : C.Augments E := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  refine ⟨fun l hl => h1 l (k1 l hl), fun l hl => h2 l (k2 l hl), fun x hx => h3 x (k3 x hx),
    fun x hx => (h4 x ?_).trans (k4 x hx)⟩
  exact hx.imp (fun ⟨l, hl, e⟩ => ⟨l, k1 l hl, e⟩) (fun ⟨l, hl, e⟩ => ⟨l, k2 l hl, e⟩)

theorem ren_occurs {ρ : Var → Var} (hρ : Function.Injective ρ) {l : BLit} {x : Var} :
    ((Lit.ren ρ l).agent = ρ x ∨ ∃ t ∈ (Lit.ren ρ l).atom.args, t.Occurs (some (ρ x))) ↔
      (l.agent = x ∨ ∃ t ∈ l.atom.args, t.Occurs (some x)) := by
  refine or_congr hρ.eq_iff ⟨?_, ?_⟩
  · rintro ⟨t, ht, ho⟩
    obtain ⟨t, ht', rfl⟩ := List.mem_map.1 ht
    obtain ⟨u, hu, e⟩ := Tm.occurs_map.1 ho
    cases u with
    | none => simp at e
    | some u =>
      simp only [Option.map_some, Option.some.injEq] at e
      exact ⟨t, ht', hρ e ▸ hu⟩
  · rintro ⟨t, ht, ho⟩
    exact ⟨_, List.mem_map_of_mem ht, Tm.occurs_map_of_occurs (f := Option.map ρ) ho⟩

theorem rename_creates {C : Imp TS} {ρ : Var → Var} (hρ : Function.Injective ρ) {ty : Var → TS.Ty}
    {x : Var} : (C.rename ρ ty).Creates (ρ x) ↔ C.Creates x := by
  have hb : ρ x ∈ (C.rename ρ ty).bodyVars ↔ x ∈ C.bodyVars := by
    constructor
    · rintro ⟨l, hl, h⟩
      obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
      exact ⟨l, hl', (ren_occurs hρ).1 h⟩
    · rintro ⟨l, hl, h⟩
      exact ⟨_, List.mem_map_of_mem hl, (ren_occurs hρ).2 h⟩
  have ha : ρ x ∈ (C.rename ρ ty).agents ↔ x ∈ C.agents := by
    simp only [agents, rename, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and, Lit.ren,
      hρ.eq_iff]
  have hg : ρ x ∈ (C.rename ρ ty).guards ↔ x ∈ C.guards := by
    simp only [rename, List.mem_map, hρ.eq_iff, exists_eq_right]
  have hq : (C.rename ρ ty).guards ≠ [] ↔ C.guards ≠ [] := by simp [rename]
  unfold Creates
  rw [hb, ha, hg, hq]

theorem Augments.rename {C D : Imp TS} (h : C.Augments D) {ρ : Var → Var}
    (hρ : Function.Injective ρ) (ty ty' : Var → TS.Ty) : (C.rename ρ ty).Augments (D.rename ρ ty') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun l hl => List.map_subset _ h1 hl, fun l hl => List.map_subset _ h2 hl,
    fun x hx => List.map_subset _ h3 hx, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ D.agents, ρ y = x := by
    rcases hx with ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩ <;> obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
    · exact ⟨_, Or.inl ⟨l, hl', rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨l, hl', rfl⟩, rfl⟩
  rw [rename_creates hρ, rename_creates hρ]
  exact h4 y hy

theorem ren_ren (ρ ρ' : Var → Var) (l : BLit) : Lit.ren ρ (Lit.ren ρ' l) = Lit.ren (ρ ∘ ρ') l := by
  simp only [Lit.ren, List.map_map, Function.comp_apply, Lit.mk.injEq, Atom.mk.injEq, true_and]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, Tm.map_map]
  congr 1
  funext o
  cases o <;> rfl

theorem mem_rename_rename {C : Imp TS} {ρ ρ' : Var → Var} {ty ty' ty'' : Var → TS.Ty} {l : BLit} :
    l ∈ ((C.rename ρ' ty').rename ρ ty).head ↔ l ∈ (C.rename (ρ ∘ ρ') ty'').head := by
  simp only [rename, List.map_map, show Lit.ren ρ ∘ Lit.ren ρ' = Lit.ren (ρ ∘ ρ') from
    funext (ren_ren ρ ρ')]

theorem rename_rename (C : Imp TS) (ρ ρ' : Var → Var) (ty ty' : Var → TS.Ty) :
    (C.rename ρ' ty').rename ρ ty = C.rename (ρ ∘ ρ') ty := by
  simp only [rename, List.map_map, show Lit.ren ρ ∘ Lit.ren ρ' = Lit.ren (ρ ∘ ρ') from
    funext (ren_ren ρ ρ')]

end Imp

/-! ## The predicates of the contracts that an operation is applied to -/

/-- The predicate of the result for a predicate of the contracts with the canonical texts `A`: the pair
of the canonical text `T` of the result and the same name (S3).  Each other predicate stays. -/
noncomputable def Pred.own (A : Set String) (T : String) : Pred → Pred
  | .decl U n => open Classical in if U ∈ A then .decl T n else .decl U n
  | φ => φ

/-- A literal with the predicates of the result. -/
noncomputable def ownLit (A : Set String) (T : String) (l : BLit) : BLit :=
  ⟨l.neg, l.agent, ⟨l.atom.pred.own A T, l.atom.args⟩⟩

/-- An implication with `f(l)` for each literal `l`. -/
def Imp.mapLits (f : BLit → BLit) (C : Imp TS) : Imp TS :=
  { C with head := C.head.map f, body := C.body.map f }

/-- What the literals of an implication become by an operation: the predicate is that of the result, and
an argument is added only with a variable that is no agent of the implication. -/
structure Moves (A : Set String) (T : String) (C : Imp TS) (f : BLit → BLit) : Prop where
  neg : ∀ l, (f l).neg = l.neg
  agent : ∀ l, (f l).agent = l.agent
  pred : ∀ l, (f l).atom.pred = l.atom.pred.own A T
  same : ∀ l, l.atom.pred.own A T = l.atom.pred → f l = l
  keeps : ∀ l x, (∃ t ∈ l.atom.args, t.Occurs (some x)) → ∃ t ∈ (f l).atom.args, t.Occurs (some x)
  new : ∀ l x, (∃ t ∈ (f l).atom.args, t.Occurs (some x)) → x ∈ C.agents →
    ∃ t ∈ l.atom.args, t.Occurs (some x)

theorem moves_ownLit (A : Set String) (T : String) (C : Imp TS) : Moves A T C (ownLit A T) where
  neg _ := rfl
  agent _ := rfl
  pred _ := rfl
  same l h := by cases l; simp only [ownLit, h]
  keeps _ _ h := h
  new _ _ h _ := h

namespace Moves
variable {A : Set String} {T : String} {C : Imp TS} {f : BLit → BLit}

theorem creates (h : Moves A T C f) (ty : Var → TS.Ty) {x : Var} (hx : x ∈ C.agents) :
    ({ C.mapLits f with ty := ty } : Imp TS).Creates x ↔ C.Creates x := by
  have ha : x ∈ ({ C.mapLits f with ty := ty } : Imp TS).agents ↔ x ∈ C.agents := by
    simp only [Imp.agents, Imp.mapLits, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and,
      h.agent]
  have hb : x ∈ ({ C.mapLits f with ty := ty } : Imp TS).bodyVars ↔ x ∈ C.bodyVars := by
    simp only [Imp.bodyVars, Imp.mapLits, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and,
      h.agent]
    exact exists_congr fun l => and_congr_right fun _ =>
      or_congr_right ⟨fun k => h.new l x k hx, h.keeps l x⟩
  unfold Imp.Creates
  rw [ha, hb]
  rfl

theorem introductory (h : Moves A T C f) (ty : Var → TS.Ty) (hC : C.Introductory) :
    ({ C.mapLits f with ty := ty } : Imp TS).Introductory := by
  obtain ⟨x, y, hxy, hag, hx, hy, hb, hneg, h1, h2⟩ := hC
  have hp : ∀ z, f (Imp.personLit z) = Imp.personLit z := fun z => h.same _ rfl
  refine ⟨x, y, hxy, ?_, hx, hy, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [← hag z]
    simp only [Imp.agents, Imp.mapLits, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and,
      h.agent]
  · intro l
    simp only [Imp.mapLits, List.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rcases (hb l).1 hl with rfl | rfl
      · exact Or.inl (hp _)
      · exact Or.inr (hp _)
    · rintro (rfl | rfl)
      · exact ⟨_, (hb _).2 (Or.inl rfl), hp _⟩
      · exact ⟨_, (hb _).2 (Or.inr rfl), hp _⟩
  all_goals
    intro l hl
    obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hl
  · rw [h.neg]; exact hneg l hl'
  · rw [h.agent]; exact fun e => h.keeps l y (h1 l hl' e)
  · rw [h.agent]; exact fun e => h.keeps l x (h2 l hl' e)

end Moves

/-! ## The operations -/

section
variable (𝒢 : Set (Contract TS))

/-- "Each operation is defined if the implications of the result are well-formed and of its predicates and
`undertake`, and C2, C3 and C4 hold of the result."  Here also the clauses of the declarations of the
result are well-formed and of its predicates, and its declarations have the form of S3.
Difference: narrowing.  Decision 153. -/
structure Contract.Defined (R : Contract TS) : Prop where
  imps : ∀ n ∈ R.imps, n.imp.WellFormed (sig 𝒢)
  preds : ∀ n ∈ R.imps, (∀ l ∈ n.imp.head, R.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) ∧
    (∀ l ∈ n.imp.body, R.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake)
  clauses : ∀ d ∈ R.decls, ∀ cl, d.clause = some cl → cl.WellFormed (sig 𝒢) ∧
    ∀ s ∈ cl.body, R.HasPred 𝒢 s.pred ∨ s.pred = Pred.undertake
  decls : R.DeclForm
  c2 : R.C2
  c3 : R.C3 𝒢
  c4 : R.C4 𝒢

/-- "The head of the implication added, or of the implication that augments, is as C1 requires of the
result."
Difference: none. -/
def Contract.HeadAsC1 (R : Contract TS) (C : Imp TS) : Prop :=
  (∀ l ∈ C.head, R.Declares l.atom.pred ∨ l.atom.pred = Pred.undertake) ∨
  ∃ K, R.IsSuper 𝒢 K ∧ ∃ m ∈ K.imps, ∃ ρ : Var → Var, Function.Injective ρ ∧
    C.Augments (m.imp.rename ρ C.ty) ∧
    ∀ l ∈ C.head, R.Declares l.atom.pred ∨ l.atom.pred = Pred.undertake ∨
      l ∈ (m.imp.rename ρ C.ty).head

/-- The implication of the result for the implication `n` of a contract with a text of `A`: the same, with
the predicates of the result, in it and in its origin. -/
noncomputable def NamedImp.own (A : Set String) (T : String) (n : NamedImp TS) : NamedImp TS :=
  { n with imp := n.imp.mapLits (ownLit A T), originImp := n.originImp.mapLits (ownLit A T) }

/-- The declaration of the result for a declaration `d` of a contract with a text of `A`.  "A predicate
declared or lifted by an operation has the result as its origin, and each other predicate of the result has
the origin that it has in `G`, in `G′` or in `S`."
Difference: none. -/
noncomputable def Decl.own (A : Set String) (T : String) (d : Decl TS) : Decl TS :=
  { d with
    pred := d.pred.own A T
    clause := d.clause.map fun cl =>
      { cl with body := cl.body.map fun s => ⟨s.pred.own A T, s.args⟩ } }

/-- The predicate `φ` occurs in the implication `C`. -/
def Imp.HasPred (C : Imp TS) (φ : Pred) : Prop :=
  (∃ l ∈ C.head, l.atom.pred = φ) ∨ ∃ l ∈ C.body, l.atom.pred = φ

/-- "It has the declarations of `G`, and declarations of the predicates of `C`, other than `undertake`,
that are not predicates of `G`."
Difference: representation.  Decision 152. -/
def Contract.DeclaresWith (G : Contract TS) (C : Imp TS) (R : Contract TS) : Prop :=
  (∀ d ∈ G.decls, d.own {G.text} R.text ∈ R.decls) ∧
  ∀ d ∈ R.decls, (∃ d₀ ∈ G.decls, d = d₀.own {G.text} R.text) ∨
    (C.HasPred d.pred ∧ d.pred ≠ Pred.undertake ∧ d.origin = R.text)

/-- Item 1, Adding an implication.
"`G` with an implication `C` added has the implications of `G` and `C`, with a name and an origin.  It has
the declarations of `G`, and declarations of the predicates of `C`, other than `undertake`, that are not
predicates of `G`.  The origin of `C` is `C`, or the origin of an implication of a supercontract of `G`
that `C` augments."
Difference: representation.  Decision 152. -/
structure Adding (G : Contract TS) (c : NamedImp TS) (R : Contract TS) : Prop where
  defined : R.Defined 𝒢
  imps : ∀ n, n ∈ R.imps ↔ (∃ n₀ ∈ G.imps, n = n₀.own {G.text} R.text) ∨ n = c
  decls : G.DeclaresWith c.imp R
  supers : ∀ T, T ∈ R.supers ↔ T ∈ G.supers
  origin : c.originImp = c.imp ∨ ∃ K, G.IsSuper 𝒢 K ∧ ∃ m ∈ K.imps, c.originImp = m.originImp
  head : R.HeadAsC1 𝒢 c.imp

/-- Item 2, Augmenting an implication.
"Let `C` be an implication of `G` that is not introductory, and let `C′` augment `C`.  Then `G` with `C`
augmented has `C′` in place of `C`, with the origin of `C`.  It has the declarations of `G`, and
declarations of the predicates of `C′`, other than `undertake`, that are not predicates of `G`."
Difference: representation.  Decision 152. -/
structure Augmenting (G : Contract TS) (n₁ c : NamedImp TS) (R : Contract TS) : Prop where
  defined : R.Defined 𝒢
  mem : n₁ ∈ G.imps
  other : ¬ n₁.imp.Introductory
  augments : c.imp.Augments (n₁.own {G.text} R.text).imp
  origin : c.originImp = (n₁.own {G.text} R.text).originImp ∧
    c.originContract = n₁.originContract ∧ c.originName = n₁.originName
  imps : ∀ n, n ∈ R.imps ↔ (∃ n₀ ∈ G.imps, n₀ ≠ n₁ ∧ n = n₀.own {G.text} R.text) ∨ n = c
  decls : G.DeclaresWith c.imp R
  supers : ∀ T, T ∈ R.supers ↔ T ∈ G.supers
  head : R.HeadAsC1 𝒢 c.imp

open Classical in
/-- A literal with one more argument, the variable `v`, at the position of each predicate of `F`, and with
the predicates of the result. -/
noncomputable def liftLit (F : Set Pred) (pos : Pred → ℕ) (A : Set String) (T : String) (v : Var)
    (l : BLit) : BLit :=
  if l.atom.pred ∈ F then
    ⟨l.neg, l.agent, ⟨l.atom.pred.own A T, l.atom.args.insertIdx (pos l.atom.pred) (Tm.leaf (some v))⟩⟩
  else ownLit A T l

/-- `C′` is `C` lifted: "In each implication and in its origin, that argument is one variable, new to the
implication, in every atom of a predicate of `F`."  "of type `τ`"
Difference: representation.  Decision 152. -/
def Imp.LiftedTo (F : Set Pred) (pos : Pred → ℕ) (τ : TS.Ty) (A : Set String) (T : String) (v : Var)
    (C C' : Imp TS) : Prop :=
  v ∉ C.vars ∧ ∃ ty : Var → TS.Ty, ty v = τ ∧ (∀ x, x ≠ v → ty x = C.ty x) ∧
    C' = { C.mapLits (liftLit F pos A T v) with ty := ty }

/-- `n′` is the implication `n` lifted, with its origin. -/
def NamedImp.LiftedTo (F : Set Pred) (pos : Pred → ℕ) (τ : TS.Ty) (A : Set String) (T : String)
    (n n' : NamedImp TS) : Prop :=
  n'.name = n.name ∧ n'.originContract = n.originContract ∧ n'.originName = n.originName ∧
  ∃ v, n.imp.LiftedTo F pos τ A T v n'.imp ∧ n.originImp.LiftedTo F pos τ A T v n'.originImp

/-- `d′` is the declaration `d` lifted: "So it is in each clause, with a variable new to the clause."
Difference: representation.  Decision 152. -/
def Decl.LiftedTo (F : Set Pred) (pos : Pred → ℕ) (τ : TS.Ty) (A : Set String) (T : String)
    (d d' : Decl TS) : Prop :=
  d'.pred = d.pred.own A T ∧ d'.computable = d.computable ∧ d'.reflexive = d.reflexive ∧
  d'.persistent = d.persistent ∧ d'.functional = d.functional ∧ d'.counted = d.counted ∧
  (d.pred ∈ F → d'.origin = T) ∧ (d.pred ∉ F → d'.origin = d.origin) ∧
  (d.clause = none → d'.clause = none) ∧
  ∀ cl, d.clause = some cl → ∃ cl' v, d'.clause = some cl' ∧ cl'.self = cl.self ∧
    v ≠ cl.self ∧ v ∉ cl.params ∧ (∀ s ∈ cl.body, ∀ t ∈ s.args, ¬ t.Occurs (some v)) ∧
    (d.pred ∈ F → cl'.params = cl.params.insertIdx (pos d.pred) v) ∧
    (d.pred ∉ F → cl'.params = cl.params) ∧ cl'.ty v = τ ∧ (∀ x, x ≠ v → cl'.ty x = cl.ty x) ∧
    cl'.body = cl.body.map fun s => (liftLit F pos A T v ⟨false, cl.self, s⟩).atom

/-- Item 3, Lifting.
"Let `F` be a set of primitive and derived predicates that `G` declares, other than `person`, none of them
reflexive.  For a type `τ` and a position in each predicate of `F`, `G′` is the lift of `G` at `F` if it is
`G` with one more argument, of type `τ`, at that position of each predicate of `F`."  "The lift is defined
if its implications and its clauses are as Section requires."
Difference: representation.  Decision 152. -/
structure Lifting (G : Contract TS) (F : Set Pred) (pos : Pred → ℕ) (τ : TS.Ty) (R : Contract TS) :
    Prop where
  defined : R.Defined 𝒢
  lifted : ∀ φ ∈ F, φ ≠ Pred.person ∧ ∃ d ∈ G.decls, d.pred = φ ∧ d.computable = false ∧
    d.reflexive = false
  imps : (∀ n ∈ G.imps, ∃ n' ∈ R.imps, n.LiftedTo F pos τ {G.text} R.text n') ∧
    ∀ n' ∈ R.imps, ∃ n ∈ G.imps, n.LiftedTo F pos τ {G.text} R.text n'
  decls : (∀ d ∈ G.decls, ∃ d' ∈ R.decls, d.LiftedTo F pos τ {G.text} R.text d') ∧
    ∀ d' ∈ R.decls, ∃ d ∈ G.decls, d.LiftedTo F pos τ {G.text} R.text d'
  supers : ∀ T, T ∈ R.supers ↔ T ∈ G.supers

/-- Item 4, Including a supercontract.
"`G` with `S` included has the declarations and the implications of `G` and of `S`, and the supercontracts
of `G` other than `S`.  It is defined if no other supercontract of `G` is a subcontract of `S`."
Difference: representation.  Decision 152. -/
structure Including (G S R : Contract TS) : Prop where
  defined : R.Defined 𝒢
  super : G.IsSuper 𝒢 S
  last : ∀ K, G.IsSuper 𝒢 K → K ≠ S → S.text ∉ K.supers
  imps : ∀ n, n ∈ R.imps ↔ ∃ K, (K = G ∨ K = S) ∧ ∃ n₀ ∈ K.imps, n = n₀.own {G.text, S.text} R.text
  decls : ∀ d, d ∈ R.decls ↔ ∃ K, (K = G ∨ K = S) ∧ ∃ d₀ ∈ K.decls, d = d₀.own {G.text, S.text} R.text
  supers : ∀ T, T ∈ R.supers ↔ T ∈ G.supers ∧ T ≠ S.text

/-- Item 5, Union.
"`G₁ ∪ ⋯ ∪ Gₖ` has the declarations, the implications and the supercontracts of `G₁, …, Gₖ`.  It is
defined if it has one declaration of each predicate name, with one origin."
Difference: representation.  Decision 152. -/
structure Union (Gs : Set (Contract TS)) (R : Contract TS) : Prop where
  defined : R.Defined 𝒢
  nonempty : Gs.Nonempty
  sub : Gs ⊆ 𝒢
  imps : ∀ n, n ∈ R.imps ↔ ∃ K ∈ Gs, ∃ n₀ ∈ K.imps, n = n₀.own (Contract.text '' Gs) R.text
  decls : ∀ d, d ∈ R.decls ↔ ∃ K ∈ Gs, ∃ d₀ ∈ K.decls, d = d₀.own (Contract.text '' Gs) R.text
  supers : ∀ T, T ∈ R.supers ↔ ∃ K ∈ Gs, T ∈ K.supers

end

/-! ## The proof -/

/-- The setting of the proposition: `𝒢` has the result `R` and the contracts that the operation is applied
to, and each contract of `𝒢` other than `R` is well-formed. -/
structure Around (𝒢 : Set (Contract TS)) (R : Contract TS) : Prop where
  mem : R ∈ 𝒢
  wf : ∀ K ∈ 𝒢, K ≠ R → K.WellFormed 𝒢
  s1 : ∀ G ∈ 𝒢, ∀ K ∈ 𝒢, G.text = K.text → G = K
  s2 : ∀ G ∈ 𝒢, ∀ T ∈ G.supers, ∃ K ∈ 𝒢, K.text = T ∧ ∀ T' ∈ K.supers, T' ∈ G.supers
  irrefl : ∀ G ∈ 𝒢, G.text ∉ G.supers

/-- What each operation has: `Gs` are the contracts that it is applied to, with the supercontract that is
included.  An implication of the result is one of `Gs`, with the predicates of the result, or has a head as
C1 requires; and the result has each introductory implication of `Gs`. -/
structure Makes (𝒢 : Set (Contract TS)) (Gs : Set (Contract TS)) (R : Contract TS) : Prop where
  defined : R.Defined 𝒢
  sub : ∀ K ∈ Gs, K ∈ 𝒢 ∧ K ≠ R
  declares : ∀ K ∈ Gs, ∀ φ, K.Declares φ → R.Declares (φ.own (Contract.text '' Gs) R.text)
  supers : ∀ K ∈ Gs, ∀ T ∈ K.supers, T ∈ R.supers ∨ T ∈ Contract.text '' Gs
  imps : ∀ n ∈ R.imps, R.HeadAsC1 𝒢 n.imp ∨ ∃ K ∈ Gs, ∃ n₀ ∈ K.imps, ∃ f ty,
    Moves (Contract.text '' Gs) R.text n₀.imp f ∧ n.imp = { n₀.imp.mapLits f with ty := ty }
  intro : ∀ K ∈ Gs, ∀ n₀ ∈ K.imps, n₀.imp.Introductory → ∃ n ∈ R.imps, ∃ f ty,
    Moves (Contract.text '' Gs) R.text n₀.imp f ∧ n.imp = { n₀.imp.mapLits f with ty := ty }

namespace Makes
variable {𝒢 Gs : Set (Contract TS)} {R : Contract TS}

/-- The predicates of a supercontract of the result are those of the result. -/
theorem own_super (h : Makes 𝒢 Gs R) (hA : Around 𝒢 R) {K : Contract TS} (hK : R.IsSuper 𝒢 K)
    {φ : Pred} (hφ : K.HasPred 𝒢 φ) : φ.own (Contract.text '' Gs) R.text = φ := by
  obtain ⟨K', hK', hd⟩ : ∃ K', R.IsSuper 𝒢 K' ∧ K'.Declares φ := by
    rcases hφ with hd | ⟨K', hK', hd⟩
    · exact ⟨K, hK, hd⟩
    · obtain ⟨K₂, h1, h2, h3⟩ := hA.s2 R hA.mem _ hK.2
      obtain rfl := hA.s1 _ h1 _ hK.1 h2
      exact ⟨K', ⟨hK'.1, h3 _ hK'.2⟩, hd⟩
  cases φ with
  | person => rfl
  | undertake => rfl
  | decl U name =>
    simp only [Pred.own, ite_eq_right_iff]
    rintro ⟨G, hG, rfl⟩
    exfalso
    have hne : K' ≠ R := by rintro rfl; exact hA.irrefl _ hA.mem hK'.2
    obtain ⟨d, hd1, hd2⟩ := hd
    have hform := ((hA.wf K' hK'.1 hne).decls.1 d hd1).2.2.2
    rw [hd2] at hform
    obtain ⟨nm, e⟩ := hform.resolve_left (by simp)
    simp only [Pred.decl.injEq] at e
    obtain rfl := hA.s1 _ (h.sub G hG).1 _ hK'.1 e.1
    have h1 := h.declares G hG _ ⟨d, hd1, hd2⟩
    simp only [Pred.own, Set.mem_image_of_mem _ hG, ite_true] at h1
    have := h.defined.c3.2.2.2 _ _ name (Or.inl h1) (Or.inr ⟨G, hK', ⟨d, hd1, hd2⟩⟩)
    exact (h.sub G hG).2 (hA.s1 _ (h.sub G hG).1 _ hA.mem this.symm)

/-- The predicate `φ` is declared by one of `Gs`, or is `undertake`. -/
def Src (Gs : Set (Contract TS)) (φ : Pred) : Prop := (∃ K ∈ Gs, K.Declares φ) ∨ φ = Pred.undertake

/-- "The head of an implication of `G`, of `G′` or of `S` has only literals of predicates that the result
declares and of `undertake`, and the head literals of one implication of a supercontract of the result
that it augments."  An implication that augments one of an included supercontract augments the one that
this augments. -/
theorem heads (h : Makes 𝒢 Gs R) (hA : Around 𝒢 R) : ∀ (k : ℕ) (K : Contract TS), K ∈ Gs →
    K.supers.toFinset.card ≤ k → ∀ n ∈ K.imps, (∀ l ∈ n.imp.head, Src Gs l.atom.pred) ∨
      ∃ K', R.IsSuper 𝒢 K' ∧ ∃ m ∈ K'.imps, ∃ ρ : Var → Var, Function.Injective ρ ∧
        n.imp.Augments (m.imp.rename ρ n.imp.ty) ∧
        ∀ l ∈ n.imp.head, Src Gs l.atom.pred ∨ l ∈ (m.imp.rename ρ n.imp.ty).head := by
  intro k
  induction k with
  | zero =>
    intro K hK hk n hn
    rcases (hA.wf K (h.sub K hK).1 (h.sub K hK).2).c1.2.2 n hn with h1 | ⟨K', hK', -⟩
    · exact Or.inl fun l hl => (h1 l hl).imp (fun hd => ⟨K, hK, hd⟩) id
    · have : K'.text ∈ K.supers.toFinset := List.mem_toFinset.2 hK'.2
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hk)] at this
      simp at this
  | succ k ih =>
    intro K hK hk n hn
    have hKm := (h.sub K hK).1
    rcases (hA.wf K hKm (h.sub K hK).2).c1.2.2 n hn with h1 | ⟨K', hK', m, hm, ρ, hρ, haug, hl⟩
    · exact Or.inl fun l hl => (h1 l hl).imp (fun hd => ⟨K, hK, hd⟩) id
    have hl' : ∀ l ∈ n.imp.head, Src Gs l.atom.pred ∨ l ∈ (m.imp.rename ρ n.imp.ty).head := by
      intro l hll
      rcases hl l hll with h2 | h2 | h2
      · exact Or.inl (Or.inl ⟨K, hK, h2⟩)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h2
    rcases h.supers K hK _ hK'.2 with hs | ⟨K₂, hK₂, e⟩
    · exact Or.inr ⟨K', ⟨hK'.1, hs⟩, m, hm, ρ, hρ, haug, hl'⟩
    obtain rfl := hA.s1 _ (h.sub K₂ hK₂).1 _ hK'.1 e
    have hcard : K₂.supers.toFinset.card ≤ k := by
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hk)
      obtain ⟨K₃, h1, h2, h3⟩ := hA.s2 K hKm _ hK'.2
      obtain rfl := hA.s1 _ h1 _ hK'.1 h2
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun T hT => List.mem_toFinset.2
        (h3 T (List.mem_toFinset.1 hT)), fun e => ?_⟩
      exact hA.irrefl _ hK'.1 (List.mem_toFinset.1 (e ▸ List.mem_toFinset.2 hK'.2))
    have hren : ∀ l ∈ (m.imp.rename ρ n.imp.ty).head, ∃ l₀ ∈ m.imp.head, l = Lit.ren ρ l₀ := by
      intro l hll
      obtain ⟨l₀, h1, h2⟩ := List.mem_map.1 hll
      exact ⟨l₀, h1, h2.symm⟩
    rcases ih K₂ hK₂ hcard m hm with h1 | ⟨K₄, hK₄, m', hm', ρ', hρ', haug', hl₂⟩
    · refine Or.inl fun l hll => (hl' l hll).elim id fun h2 => ?_
      obtain ⟨l₀, h3, rfl⟩ := hren l h2
      exact h1 l₀ h3
    · refine Or.inr ⟨K₄, hK₄, m', hm', ρ ∘ ρ', hρ.comp hρ', ?_, fun l hll => ?_⟩
      · have := haug.trans (haug'.rename hρ n.imp.ty n.imp.ty)
        rwa [Imp.rename_rename] at this
      · refine (hl' l hll).elim Or.inl fun h2 => ?_
        obtain ⟨l₀, h3, rfl⟩ := hren l h2
        refine (hl₂ l₀ h3).imp id fun h4 => ?_
        obtain ⟨l₁, h5, rfl⟩ := List.mem_map.1 h4
        exact List.mem_map.2 ⟨l₁, h5, (Imp.ren_ren ρ ρ' l₁).symm⟩

/-- "So C1 holds of the result." -/
theorem c1 (h : Makes 𝒢 Gs R) (hA : Around 𝒢 R) : R.C1 𝒢 := by
  refine ⟨h.defined.preds, fun d hd cl hcl => (h.defined.clauses d hd cl hcl).2, fun n hn => ?_⟩
  rcases h.imps n hn with h1 | ⟨K, hK, n₀, hn₀, f, ty, hf, e⟩
  · exact h1
  have src : ∀ l : BLit, Src Gs l.atom.pred →
      R.Declares (f l).atom.pred ∨ (f l).atom.pred = Pred.undertake := by
    intro l hs
    rw [hf.pred]
    rcases hs with ⟨K', hK', hd⟩ | hu
    · exact Or.inl (h.declares K' hK' _ hd)
    · exact Or.inr (by rw [hu]; rfl)
  rw [e]
  rcases h.heads hA _ K hK le_rfl n₀ hn₀ with h1 | ⟨K', hK', m, hm, ρ, hρ, haug, hl⟩
  · refine Or.inl fun l hll => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hll
    exact src l (h1 l hl)
  have hne : K' ≠ R := by rintro rfl; exact hA.irrefl _ hA.mem hK'.2
  have hm1 := (hA.wf K' hK'.1 hne).c1.1 m hm
  -- the literals of the implication of the supercontract stay
  have fix : ∀ l₀ : BLit, (K'.HasPred 𝒢 l₀.atom.pred ∨ l₀.atom.pred = Pred.undertake) →
      f (Lit.ren ρ l₀) = Lit.ren ρ l₀ := by
    intro l₀ hp
    refine hf.same _ ?_
    rcases hp with hp | hp
    · exact h.own_super hA hK' hp
    · show Pred.own _ _ l₀.atom.pred = l₀.atom.pred
      rw [hp]; rfl
  have hhead : ∀ l ∈ (m.imp.rename ρ n₀.imp.ty).head, f l = l := by
    intro l hll
    obtain ⟨l₀, h1, rfl⟩ := List.mem_map.1 hll
    exact fix l₀ (hm1.1 l₀ h1)
  have hbody : ∀ l ∈ (m.imp.rename ρ n₀.imp.ty).body, f l = l := by
    intro l hll
    obtain ⟨l₀, h1, rfl⟩ := List.mem_map.1 hll
    exact fix l₀ (hm1.2 l₀ h1)
  obtain ⟨a1, a2, a3, a4⟩ := haug
  refine Or.inr ⟨K', hK', m, hm, ρ, hρ, ⟨?_, ?_, a3, ?_⟩, ?_⟩
  · intro l hll
    exact List.mem_map.2 ⟨l, a1 l hll, hhead l hll⟩
  · intro l hll
    exact List.mem_map.2 ⟨l, a2 l hll, hbody l hll⟩
  · intro x hx
    refine (hf.creates ty ?_).trans (a4 x hx)
    exact hx.imp (fun ⟨l, hl, e⟩ => ⟨l, a1 l hl, e⟩) (fun ⟨l, hl, e⟩ => ⟨l, a2 l hl, e⟩)
  · intro l hll
    obtain ⟨l, hl1, rfl⟩ := List.mem_map.1 hll
    rcases hl l hl1 with h1 | h1
    · exact (src l h1).imp id Or.inl
    · exact Or.inr (Or.inr (by rw [hhead l h1]; exact h1))

theorem wellFormed (h : Makes 𝒢 Gs R) (hA : Around 𝒢 R) : R.WellFormed 𝒢 where
  imps := h.defined.imps
  decls := h.defined.decls
  clauses d hd cl hcl := (h.defined.clauses d hd cl hcl).1
  c1 := h.c1 hA
  c2 := h.defined.c2
  c3 := h.defined.c3
  c4 := h.defined.c4

theorem grassroots (h : Makes 𝒢 Gs R) (hA : Around 𝒢 R) {G : Contract TS} (hG : G ∈ Gs)
    (hg : G.SyntacticallyGrassroots 𝒢) : R.SyntacticallyGrassroots 𝒢 := by
  obtain ⟨K, hK, hKG, n, hn, hi⟩ := hg
  have key : K ∈ Gs → R.SyntacticallyGrassroots 𝒢 := by
    intro hKs
    obtain ⟨n', hn', f, ty, hf, e⟩ := h.intro K hKs n hn hi
    exact ⟨R, hA.mem, Or.inl rfl, n', hn', e ▸ hf.introductory ty hi⟩
  rcases hKG with rfl | hKG
  · exact key hG
  · rcases h.supers G hG _ hKG with hs | ⟨K', hK', e⟩
    · exact ⟨K, hK, Or.inr hs, n, hn, hi⟩
    · exact key (hA.s1 _ (h.sub K' hK').1 _ hK e ▸ hK')

end Makes

/-! ## The five operations -/

section
variable {𝒢 : Set (Contract TS)} {R : Contract TS}

theorem own_declares {A : Set String} {T : String} {K R : Contract TS}
    (h : ∀ d ∈ K.decls, ∃ d' ∈ R.decls, d'.pred = d.pred.own A T) {φ : Pred} (hφ : K.Declares φ) :
    R.Declares (φ.own A T) := by
  obtain ⟨d, hd, rfl⟩ := hφ
  exact h d hd

theorem moves_liftLit {F : Set Pred} {pos : Pred → ℕ} {T U : String} {v : Var} {C : Imp TS}
    (hF : ∀ φ ∈ F, φ.own {U} T ≠ φ) (hv : v ∉ C.vars) : Moves {U} T C (liftLit F pos {U} T v) where
  neg l := by unfold liftLit; split <;> rfl
  agent l := by unfold liftLit; split <;> rfl
  pred l := by unfold liftLit; split <;> rfl
  same l h := by
    unfold liftLit
    rw [if_neg fun hl => hF _ hl h]
    exact (moves_ownLit {U} T C).same l h
  keeps l x := by
    unfold liftLit
    split
    · rintro ⟨t, ht, ho⟩
      by_cases hp : pos l.atom.pred ≤ l.atom.args.length
      · exact ⟨t, (List.mem_insertIdx hp).2 (Or.inr ht), ho⟩
      · refine ⟨t, ?_, ho⟩
        show t ∈ l.atom.args.insertIdx _ _
        rwa [List.insertIdx_of_length_lt (h := by omega)]
    · exact id
  new l x := by
    unfold liftLit
    split
    · rintro ⟨t, ht, ho⟩ hx
      have ht : t ∈ l.atom.args.insertIdx (pos l.atom.pred) (Tm.leaf (some v)) := ht
      by_cases hp : pos l.atom.pred ≤ l.atom.args.length
      · rcases (List.mem_insertIdx hp).1 ht with rfl | ht
        · obtain rfl : x = v := by simpa using Tm.occurs_leaf.1 ho
          refine absurd (Or.inl ?_) hv
          exact hx.imp (fun ⟨l, hl, e⟩ => ⟨l, hl, Or.inl e⟩) (fun ⟨l, hl, e⟩ => ⟨l, hl, Or.inl e⟩)
        · exact ⟨t, ht, ho⟩
      · rw [List.insertIdx_of_length_lt (h := by omega)] at ht
        exact ⟨t, ht, ho⟩
    · exact fun h _ => h

private theorem image_single (G : Contract TS) : Contract.text '' {G} = {G.text} :=
  Set.image_singleton

theorem Adding.makes {G : Contract TS} {c : NamedImp TS} (h : Adding 𝒢 G c R) (hG : G ∈ 𝒢)
    (hne : G ≠ R) : Makes 𝒢 {G} R where
  defined := h.defined
  sub := by rintro K rfl; exact ⟨hG, hne⟩
  declares := by
    rintro K rfl φ hφ
    rw [image_single]
    exact own_declares (fun d hd => ⟨_, h.decls.1 d hd, rfl⟩) hφ
  supers := by rintro K rfl T hT; exact Or.inl ((h.supers T).2 hT)
  imps n hn := by
    rw [image_single]
    rcases (h.imps n).1 hn with ⟨n₀, hn₀, rfl⟩ | rfl
    · exact Or.inr ⟨G, rfl, n₀, hn₀, _, n₀.imp.ty, moves_ownLit _ _ _, rfl⟩
    · exact Or.inl h.head
  intro := by
    rintro K rfl n₀ hn₀ -
    rw [image_single]
    exact ⟨_, (h.imps _).2 (Or.inl ⟨n₀, hn₀, rfl⟩), _, n₀.imp.ty, moves_ownLit _ _ _, rfl⟩

theorem Augmenting.makes {G : Contract TS} {n₁ c : NamedImp TS} (h : Augmenting 𝒢 G n₁ c R)
    (hG : G ∈ 𝒢) (hne : G ≠ R) : Makes 𝒢 {G} R where
  defined := h.defined
  sub := by rintro K rfl; exact ⟨hG, hne⟩
  declares := by
    rintro K rfl φ hφ
    rw [image_single]
    exact own_declares (fun d hd => ⟨_, h.decls.1 d hd, rfl⟩) hφ
  supers := by rintro K rfl T hT; exact Or.inl ((h.supers T).2 hT)
  imps n hn := by
    rw [image_single]
    rcases (h.imps n).1 hn with ⟨n₀, hn₀, -, rfl⟩ | rfl
    · exact Or.inr ⟨G, rfl, n₀, hn₀, _, n₀.imp.ty, moves_ownLit _ _ _, rfl⟩
    · exact Or.inl h.head
  intro := by
    rintro K rfl n₀ hn₀ hi
    rw [image_single]
    exact ⟨_, (h.imps _).2 (Or.inl ⟨n₀, hn₀, fun e => h.other (e ▸ hi), rfl⟩), _, n₀.imp.ty,
      moves_ownLit _ _ _, rfl⟩

theorem Lifting.makes {G : Contract TS} {F : Set Pred} {pos : Pred → ℕ} {τ : TS.Ty}
    (h : Lifting 𝒢 G F pos τ R) (hA : Around 𝒢 R) (hG : G ∈ 𝒢) (hne : G ≠ R) : Makes 𝒢 {G} R := by
  have hF : ∀ φ ∈ F, φ.own {G.text} R.text ≠ φ := by
    intro φ hφ e
    obtain ⟨hp, d, hd, rfl, -⟩ := h.lifted φ hφ
    obtain ⟨nm, hnm⟩ := (((hA.wf G hG hne).decls.1 d hd).2.2.2).resolve_left hp
    rw [hnm] at e
    simp only [Pred.own, Set.mem_singleton_iff, ite_true, Pred.decl.injEq, and_true] at e
    exact hne (hA.s1 _ hG _ hA.mem e.symm)
  have key : ∀ n n' : NamedImp TS, n.LiftedTo F pos τ {G.text} R.text n' → ∃ f ty,
      Moves {G.text} R.text n.imp f ∧ n'.imp = { n.imp.mapLits f with ty := ty } := by
    rintro n n' ⟨-, -, -, v, ⟨hv, ty, -, -, e⟩, -⟩
    exact ⟨_, ty, moves_liftLit hF hv, e⟩
  refine ⟨h.defined, ?_, ?_, ?_, ?_, ?_⟩
  · rintro K rfl; exact ⟨hG, hne⟩
  · rintro K rfl φ hφ
    rw [image_single]
    refine own_declares (fun d hd => ?_) hφ
    obtain ⟨d', hd', hl⟩ := h.decls.1 d hd
    exact ⟨d', hd', hl.1⟩
  · rintro K rfl T hT; exact Or.inl ((h.supers T).2 hT)
  · intro n' hn'
    rw [image_single]
    obtain ⟨n, hn, hl⟩ := h.imps.2 n' hn'
    exact Or.inr ⟨G, rfl, n, hn, key n n' hl⟩
  · rintro K rfl n hn -
    rw [image_single]
    obtain ⟨n', hn', hl⟩ := h.imps.1 n hn
    exact ⟨n', hn', key n n' hl⟩

theorem Including.makes {G S : Contract TS} (h : Including 𝒢 G S R) (hA : Around 𝒢 R) (hG : G ∈ 𝒢) (hne : G ≠ R)
    (hS : S ≠ R) : Makes 𝒢 {G, S} R := by
  have himg : Contract.text '' {G, S} = {G.text, S.text} := Set.image_pair _ _ _
  refine ⟨h.defined, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [himg]
  · rintro K (rfl | rfl)
    · exact ⟨hG, hne⟩
    · exact ⟨h.super.1, hS⟩
  · intro K hK φ hφ
    exact own_declares (fun d hd => ⟨_, (h.decls _).2 ⟨K, hK, d, hd, rfl⟩, rfl⟩) hφ
  · intro K hK T hT
    by_cases hTS : T = S.text
    · exact Or.inr (Or.inr hTS)
    refine Or.inl ((h.supers T).2 ⟨?_, hTS⟩)
    rcases hK with rfl | rfl
    · exact hT
    · obtain ⟨K', h1, h2, h3⟩ := hA.s2 G hG _ h.super.2
      obtain rfl := hA.s1 _ h1 _ h.super.1 h2
      exact h3 T hT
  · intro n hn
    obtain ⟨K, hK, n₀, hn₀, rfl⟩ := (h.imps n).1 hn
    exact Or.inr ⟨K, hK, n₀, hn₀, _, n₀.imp.ty, moves_ownLit _ _ _, rfl⟩
  · intro K hK n₀ hn₀ _
    exact ⟨_, (h.imps _).2 ⟨K, hK, n₀, hn₀, rfl⟩, _, n₀.imp.ty, moves_ownLit _ _ _, rfl⟩

theorem Union.makes {Gs : Set (Contract TS)} (h : Union 𝒢 Gs R) (hne : R ∉ Gs) : Makes 𝒢 Gs R where
  defined := h.defined
  sub K hK := ⟨h.sub hK, fun e => hne (e ▸ hK)⟩
  declares K hK φ hφ := own_declares (fun d hd => ⟨_, (h.decls _).2 ⟨K, hK, d, hd, rfl⟩, rfl⟩) hφ
  supers K hK T hT := Or.inl ((h.supers T).2 ⟨K, hK, hT⟩)
  imps n hn := by
    obtain ⟨K, hK, n₀, hn₀, rfl⟩ := (h.imps n).1 hn
    exact Or.inr ⟨K, hK, n₀, hn₀, _, n₀.imp.ty, moves_ownLit _ _ _, rfl⟩
  intro K hK n₀ hn₀ _ :=
    ⟨_, (h.imps _).2 ⟨K, hK, n₀, hn₀, rfl⟩, _, n₀.imp.ty, moves_ownLit _ _ _, rfl⟩

variable (𝒢) in
/-- `R` is the result of an operation applied to the contracts `Gs`.  Including is applied to `G` and its
supercontract `S`.
"Let `G`, `G′` and `G₁, …, Gₖ` be well-formed contracts, and `S` a supercontract of `G`."
Difference: none. -/
inductive Operation : Set (Contract TS) → Contract TS → Prop
  | adding {G c R} : Adding 𝒢 G c R → Operation {G} R
  | augmenting {G n c R} : Augmenting 𝒢 G n c R → Operation {G} R
  | lifting {G F pos τ R} : Lifting 𝒢 G F pos τ R → Operation {G} R
  | including {G S R} : Including 𝒢 G S R → Operation {G, S} R
  | union {Gs R} : Union 𝒢 Gs R → Operation Gs R

theorem Operation.makes {Gs : Set (Contract TS)} (h : Operation 𝒢 Gs R) (hA : Around 𝒢 R)
    (hG : Gs ⊆ 𝒢) (hne : R ∉ Gs) : Makes 𝒢 Gs R := by
  cases h with
  | adding h => exact h.makes (hG rfl) fun e => hne e.symm
  | augmenting h => exact h.makes (hG rfl) fun e => hne e.symm
  | lifting h => exact h.makes hA (hG rfl) fun e => hne e.symm
  | including h =>
    exact h.makes hA (hG (Or.inl rfl)) (fun e => hne (Or.inl e.symm)) fun e => hne (Or.inr e.symm)
  | union h => exact h.makes hne

/-- "Adding, augmenting and lifting applied to a subcontract of a contract `H` produce a subcontract of
`H`."
Difference: none. -/
theorem subcontract_keep {G H : Contract TS} (hG : G.IsSuper 𝒢 H)
    (h : (∃ c, Adding 𝒢 G c R) ∨ (∃ n c, Augmenting 𝒢 G n c R) ∨ ∃ F pos τ, Lifting 𝒢 G F pos τ R) :
    R.IsSuper 𝒢 H := by
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> exact ⟨hG.1, (h.supers _).2 hG.2⟩

/-- Proposition (The operations produce syntactically grassroots contracts).
"Each operation of Definition applied to well-formed contracts produces a well-formed
contract, and applied to syntactically grassroots contracts produces a syntactically grassroots contract."
Difference: widening.  Decision 153. -/
theorem operations_keep {Gs : Set (Contract TS)} (h : Operation 𝒢 Gs R) (hA : Around 𝒢 R)
    (hG : Gs ⊆ 𝒢) (hne : R ∉ Gs) : R.WellFormed 𝒢 ∧
      ((∃ G ∈ Gs, G.SyntacticallyGrassroots 𝒢) → R.SyntacticallyGrassroots 𝒢) :=
  ⟨(h.makes hA hG hne).wellFormed hA,
    fun ⟨_, hGs, hg⟩ => (h.makes hA hG hne).grassroots hA hGs hg⟩

/-! ## Inheritance -/

variable (𝒢) in
/-- `R` is obtained from the contracts `Gs`, all of them, by operations, possibly none. -/
inductive Obtained : Set (Contract TS) → Contract TS → Prop
  | self (G : Contract TS) : Obtained {G} G
  | op {Hs : Set (Contract TS)} {R : Contract TS} (X : Contract TS → Set (Contract TS)) :
      Hs ⊆ 𝒢 → R ∈ 𝒢 → Operation 𝒢 Hs R → (∀ H ∈ Hs, Obtained (X H) H) → Obtained (⋃ H ∈ Hs, X H) R

/-- Definition (Inheritance).
"A well-formed contract `G` inherits from well-formed contracts `G₁, …, Gₖ`, `k ≥ 1`, if `G` is obtained
from `G₁, …, Gₖ`, all of them, by the operations."
Difference: reading.  Decision 154. -/
def Contract.Inherits (𝒢 : Set (Contract TS)) (G : Contract TS) (Gs : Set (Contract TS)) : Prop :=
  G ∈ 𝒢 ∧ G ∉ Gs ∧ Gs ⊆ 𝒢 ∧ Gs.Finite ∧ Gs.Nonempty ∧ Obtained 𝒢 Gs G

theorem Obtained.grassroots (h𝒢 : ContractSet.WellFormed 𝒢) {Gs : Set (Contract TS)}
    (h : Obtained 𝒢 Gs R) (hg : ∀ G ∈ Gs, G.SyntacticallyGrassroots 𝒢) :
    R.SyntacticallyGrassroots 𝒢 := by
  induction h with
  | self G => exact hg G rfl
  | @op Hs R X hH hR hop _ ih =>
    have hH' : ∀ H ∈ Hs, H.SyntacticallyGrassroots 𝒢 := fun H hHs =>
      ih H hHs fun G hG => hg G (Set.mem_biUnion hHs hG)
    by_cases hne : R ∈ Hs
    · exact hH' R hne
    have hA : Around 𝒢 R :=
      ⟨hR, fun K hK _ => h𝒢.wf K hK, h𝒢.s1, h𝒢.s2, h𝒢.irrefl⟩
    have : Hs.Nonempty := by
      cases hop with
      | adding _ => exact ⟨_, rfl⟩
      | augmenting _ => exact ⟨_, rfl⟩
      | lifting _ => exact ⟨_, rfl⟩
      | including _ => exact ⟨_, Or.inl rfl⟩
      | union h => exact h.nonempty
    obtain ⟨H, hHs⟩ := this
    exact (operations_keep hop hA hH hne).2 ⟨H, hHs, hH' H hHs⟩

/-- A contract that inherits from syntactically grassroots contracts is syntactically grassroots. -/
theorem Contract.Inherits.grassroots (h𝒢 : ContractSet.WellFormed 𝒢) {Gs : Set (Contract TS)}
    (h : R.Inherits 𝒢 Gs) (hg : ∀ G ∈ Gs, G.SyntacticallyGrassroots 𝒢) :
    R.SyntacticallyGrassroots 𝒢 := h.2.2.2.2.2.grassroots h𝒢 hg

/-- Definition (Grassroots contracts inheritance graph).
"A grassroots contracts inheritance graph has contracts as its nodes, each with a name unique within the
graph.  Each of its hyperedges is from a contract to contracts it inherits from."
Difference: none. -/
structure InheritanceGraph (𝒢 : Set (Contract TS)) where
  nodes : Set (Contract TS)
  edges : Set (Contract TS × Set (Contract TS))
  names : ∀ G ∈ nodes, ∀ K ∈ nodes, G.name = K.name → G = K
  ends : ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2 ⊆ nodes
  inherits : ∀ e ∈ edges, e.1.Inherits 𝒢 e.2

end

end Grassroots.Calculus
