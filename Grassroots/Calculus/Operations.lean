/-
Grassroots Contracts Calculus, Section 4.1: the operations on well-formed contracts, inheritance, and
Proposition "The operations produce syntactically grassroots contracts".
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, branch revision, commit 64788e3b, sections/01c-algebra.tex.
-/
import Grassroots.Calculus.Syntax
import Mathlib.Data.List.InsertIdx

namespace Grassroots.Calculus

variable {TS : TypeSystem}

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

/-- The implication of the result for the implication `n` of a contract with a text of `A`: the same, with
the predicates of the result, in it and in its origin. -/
noncomputable def NamedImp.own (A : Set String) (T : String) (n : NamedImp TS) : NamedImp TS :=
  { n with imp := n.imp.mapLits (ownLit A T), originImp := n.originImp.mapLits (ownLit A T) }

/-- The declaration of the result for a declaration `d` of a contract with a text of `A`.  "with the result
as its origin.  Each other predicate of the result has the origin that it has in `G`, in `G₁, …, Gₖ` or in
`S`."
Difference: none. -/
noncomputable def Decl.own (A : Set String) (T : String) (d : Decl TS) : Decl TS :=
  { d with
    pred := d.pred.own A T
    clause := d.clause.map fun cl =>
      { cl with body := cl.body.map fun s => ⟨s.pred.own A T, s.args⟩ } }

/-- The predicate `φ` occurs in the implication `C`. -/
def Imp.HasPred (C : Imp TS) (φ : Pred) : Prop :=
  (∃ l ∈ C.head, l.atom.pred = φ) ∨ ∃ l ∈ C.body, l.atom.pred = φ

/-- "adding and augmenting keep its declarations.  They also declare each predicate of `C` or `C′`, other
than `undertake`, that is not a predicate of `G`, with the result as its origin."  `C` is that `C` or `C′` has the predicate.
Difference: representation.  Decision 152. -/
def Contract.DeclaresWith (G : Contract TS) (C : Pred → Prop) (R : Contract TS) : Prop :=
  (∀ d ∈ G.decls, d.own {G.text} R.text ∈ R.decls) ∧
  ∀ d ∈ R.decls, (∃ d₀ ∈ G.decls, d = d₀.own {G.text} R.text) ∨
    (C d.pred ∧ d.pred ≠ Pred.undertake ∧ d.origin = R.text)

/-- Item 1, Adding an implication.
"`G` with an implication `C` added has the implications of `G` and `C`, with a name and an origin.  The
origin of `C` is the name of the result and `C`, or the origin of an implication of a supercontract of `G`
that `C` augments."
Difference: representation.  Decision 152. -/
structure Adding (G : Contract TS) (c : NamedImp TS) (R : Contract TS) : Prop where
  defined : R.WellFormed 𝒢
  imps : ∀ n, n ∈ R.imps ↔ (∃ n₀ ∈ G.imps, n = n₀.own {G.text} R.text) ∨ n = c
  decls : G.DeclaresWith c.imp.HasPred R
  supers : ∀ T, T ∈ R.supers ↔ T ∈ G.supers
  origin : (c.originContract = R.name ∧ c.originName = c.name ∧ c.originImp = c.imp) ∨
    ∃ K, G.IsSuper 𝒢 K ∧ ∃ m ∈ K.imps, c.originContract = m.originContract ∧
      c.originName = m.originName ∧ c.originImp = m.originImp

/-- Item 2, Augmenting an implication.
"Let `C′` augment an implication `C` of `G`.  Then `G` with `C` augmented has `C′` in place of `C`, with the
origin of `C`."  "One operation may augment several implications of one named act."  They are `N`, and `c n` is in
place of `n`.
Difference: representation.  Decisions 152, 233. -/
structure Augmenting (G : Contract TS) (N : Set (NamedImp TS)) (c : NamedImp TS → NamedImp TS)
    (R : Contract TS) : Prop where
  defined : R.WellFormed 𝒢
  nonempty : N.Nonempty
  mem : ∀ n ∈ N, n ∈ G.imps
  named : ∀ n ∈ N, ∀ m ∈ N, n.SameAct m
  augments : ∀ n ∈ N, (c n).imp.Augments (n.own {G.text} R.text).imp
  origin : ∀ n ∈ N, (c n).originImp = (n.own {G.text} R.text).originImp ∧
    (c n).originContract = n.originContract ∧ (c n).originName = n.originName
  imps : ∀ n, n ∈ R.imps ↔ (∃ n₀ ∈ G.imps, n₀ ∉ N ∧ n = n₀.own {G.text} R.text) ∨ ∃ n₀ ∈ N, n = c n₀
  decls : G.DeclaresWith (fun φ => ∃ n ∈ N, (c n).imp.HasPred φ) R
  supers : ∀ T, T ∈ R.supers ↔ T ∈ G.supers

/-- The arguments `as` with more arguments: each variable of `ps` at its position, one after the other. -/
def insertAll {α : Type} (g : Var → α) (as : List α) (ps : List (ℕ × Var)) : List α :=
  ps.foldl (fun as p => as.insertIdx p.1 (g p.2)) as

/-- A literal with the new arguments `W φ` of its predicate `φ`, each a position and a variable, and with
the predicates of the result. -/
noncomputable def liftLit (W : Pred → List (ℕ × Var)) (A : Set String) (T : String) (l : BLit) : BLit :=
  ⟨l.neg, l.agent, ⟨l.atom.pred.own A T,
    insertAll (fun x => Tm.leaf (some x)) l.atom.args (W l.atom.pred)⟩⟩

/-- `W` has a variable for each new argument, a position and a type, of a predicate.  "New arguments of two
predicates may be one variable": `W` may have one variable for two predicates.
Difference: representation.  Decision 152. -/
def NewArgs (new : Pred → List (ℕ × TS.Ty)) (W : Pred → List (ℕ × Var)) (ty : Var → TS.Ty) : Prop :=
  ∀ φ, List.Forall₂ (fun p q => q.1 = p.1 ∧ ty q.2 = p.2) (new φ) (W φ)

/-- `C′` is `C` lifted.  "In each named act and in its origins, each new argument of a predicate is one
variable, new to the named act, in every atom of the predicate."  That the implications of one named act have the
same variables is `Lifting.named`.
Difference: representation.  Decisions 152, 233. -/
def Imp.LiftedTo (new : Pred → List (ℕ × TS.Ty)) (W : Pred → List (ℕ × Var)) (A : Set String)
    (T : String) (C C' : Imp TS) : Prop :=
  (∀ φ, ∀ p ∈ W φ, p.2 ∉ C.vars) ∧ NewArgs new W C'.ty ∧ (∀ x ∈ C.vars, C'.ty x = C.ty x) ∧
    C' = { C.mapLits (liftLit W A T) with ty := C'.ty }

/-- `n′` is the implication `n` lifted, with its origin.  `W n` has the variables for `n`. -/
def NamedImp.LiftedTo (new : Pred → List (ℕ × TS.Ty)) (W : NamedImp TS → Pred → List (ℕ × Var))
    (A : Set String) (T : String) (n n' : NamedImp TS) : Prop :=
  n'.name = n.name ∧ n'.originContract = n.originContract ∧ n'.originName = n.originName ∧
  n.imp.LiftedTo new (W n) A T n'.imp ∧
  n.originImp.LiftedTo new (W n) A T n'.originImp

/-- `d′` is the declaration `d` lifted.  "So it is in each clause, with variables new to the clause."
Difference: representation.  Decision 152. -/
def Decl.LiftedTo (new : Pred → List (ℕ × TS.Ty)) (A : Set String) (T : String) (d d' : Decl TS) : Prop :=
  d'.pred = d.pred.own A T ∧ d'.computable = d.computable ∧ d'.reflexive = d.reflexive ∧
  d'.persistent = d.persistent ∧ d'.functional = d.functional ∧ d'.counted = d.counted ∧
  d'.origin = d.origin ∧
  (d.clause = none → d'.clause = none) ∧
  ∀ cl, d.clause = some cl → ∃ (cl' : Clause TS) (W : Pred → List (ℕ × Var)), d'.clause = some cl' ∧
    cl'.self = cl.self ∧ NewArgs new W cl'.ty ∧ (∀ φ, ∀ p ∈ W φ, p.2 ≠ cl.self ∧ p.2 ∉ cl.params ∧
      ∀ s ∈ cl.body, ∀ t ∈ s.args, ¬ t.Occurs (some p.2)) ∧
    cl'.params = insertAll id cl.params (W d.pred) ∧
    (∀ x, (∀ φ, ∀ p ∈ W φ, x ≠ p.2) → cl'.ty x = cl.ty x) ∧
    cl'.body = cl.body.map fun s => (liftLit W A T ⟨false, cl.self, s⟩).atom

/-- Item 3, Lifting.
"Let `F` be a set of primitive and defined predicates that `G` declares, without `person` and the reflexive
ones.  `G′` is a lift of `G` at `F` if it is `G` with new arguments for each predicate of `F`, each with a type
and a position."  These are `new φ` for the predicate `φ`.  `F` has the predicates that have a new argument.  "An operation is
defined if these requirements hold and its result, with a name, is a well-formed contract."
Difference: representation.  Decision 152. -/
structure Lifting (G : Contract TS) (new : Pred → List (ℕ × TS.Ty))
    (W : NamedImp TS → Pred → List (ℕ × Var)) (R : Contract TS) : Prop where
  defined : R.WellFormed 𝒢
  lifted : ∀ φ, new φ ≠ [] → φ ≠ Pred.person ∧ ∃ d ∈ G.decls, d.pred = φ ∧ d.computable = false ∧
    d.reflexive = false
  imps : (∀ n ∈ G.imps, ∃ n' ∈ R.imps, n.LiftedTo new W {G.text} R.text n') ∧
    ∀ n' ∈ R.imps, ∃ n ∈ G.imps, n.LiftedTo new W {G.text} R.text n'
  named : ∀ n ∈ G.imps, ∀ m ∈ G.imps, n.SameAct m → W n = W m
  decls : (∀ d ∈ G.decls, ∃ d' ∈ R.decls, d.LiftedTo new {G.text} R.text d') ∧
    ∀ d' ∈ R.decls, ∃ d ∈ G.decls, d.LiftedTo new {G.text} R.text d'
  supers : ∀ T, T ∈ R.supers ↔ T ∈ G.supers

/-- Item 4, Including a supercontract.
"`G` with `S` included has the declarations and the implications of `G` and of `S`, and the supercontracts
of `G` other than `S`.  It requires that no other supercontract of `G` is a subcontract of `S`."
Difference: representation.  Decision 152. -/
structure Including (G S R : Contract TS) : Prop where
  defined : R.WellFormed 𝒢
  super : G.IsSuper 𝒢 S
  last : ∀ K, G.IsSuper 𝒢 K → K ≠ S → S.text ∉ K.supers
  imps : ∀ n, n ∈ R.imps ↔ ∃ K, (K = G ∨ K = S) ∧ ∃ n₀ ∈ K.imps, n = n₀.own {G.text, S.text} R.text
  decls : ∀ d, d ∈ R.decls ↔ ∃ K, (K = G ∨ K = S) ∧ ∃ d₀ ∈ K.decls, d = d₀.own {G.text, S.text} R.text
  supers : ∀ T, T ∈ R.supers ↔ T ∈ G.supers ∧ T ≠ S.text

/-- `n` and `m` have one origin. -/
def NamedImp.OneOrigin (n m : NamedImp TS) : Prop :=
  n.originContract = m.originContract ∧ n.originName = m.originName ∧ n.originImp.Same m.originImp

/-- The implications of the contracts `Gs`, with the predicates of the result. -/
def ofAll (Gs : Set (Contract TS)) (R : Contract TS) : Set (NamedImp TS) :=
  {m | ∃ K ∈ Gs, ∃ n₀ ∈ K.imps, m = n₀.own (Contract.text '' Gs) R.text}

/-- `n` is one implication for the implications `M` of its origin: "with the literals and the guards of all of
them and the name of one of them". -/
structure NamedImp.OneFor (M : Set (NamedImp TS)) (n : NamedImp TS) : Prop where
  name : ∃ m ∈ M, m.OneOrigin n ∧ n.name = m.name
  head : ∀ l, l ∈ n.imp.head ↔ ∃ m ∈ M, m.OneOrigin n ∧ l ∈ m.imp.head
  body : ∀ l, l ∈ n.imp.body ↔ ∃ m ∈ M, m.OneOrigin n ∧ l ∈ m.imp.body
  guards : ∀ x, x ∈ n.imp.guards ↔ ∃ m ∈ M, m.OneOrigin n ∧ x ∈ m.imp.guards
  ty : ∀ m ∈ M, m.OneOrigin n → ∀ x ∈ m.imp.vars, m.imp.ty x = n.imp.ty x

/-- Item 5, Union.
"`G₁ ∪ ⋯ ∪ Gₖ` has the declarations, the implications and the supercontracts of `G₁, …, Gₖ`.  Implications of
one origin are one implication, with the literals and the guards of all of them and the name of one of them.
The union requires one declaration of each predicate name, with one origin."
Difference: representation.  Decisions 152, 174. -/
structure Union (Gs : Set (Contract TS)) (R : Contract TS) : Prop where
  defined : R.WellFormed 𝒢
  nonempty : Gs.Nonempty
  sub : Gs ⊆ 𝒢
  imps : ∀ n ∈ R.imps, n.OneFor (ofAll Gs R)
  all : ∀ m ∈ ofAll Gs R, ∃ n ∈ R.imps, m.OneOrigin n
  one : ∀ n ∈ R.imps, ∀ n' ∈ R.imps, n.OneOrigin n' → n = n'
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
included.  The result has an introductory implication for each of `Gs`. -/
structure Makes (𝒢 : Set (Contract TS)) (Gs : Set (Contract TS)) (R : Contract TS) : Prop where
  sub : ∀ K ∈ Gs, K ∈ 𝒢 ∧ K ≠ R
  supers : ∀ K ∈ Gs, ∀ T ∈ K.supers, T ∈ R.supers ∨ T ∈ Contract.text '' Gs
  intro : ∀ K ∈ Gs, ∀ n₀ ∈ K.imps, n₀.imp.Introductory → ∃ n ∈ R.imps, n.imp.Introductory

namespace Makes
variable {𝒢 Gs : Set (Contract TS)} {R : Contract TS}

theorem grassroots (h : Makes 𝒢 Gs R) (hA : Around 𝒢 R) {G : Contract TS} (hG : G ∈ Gs)
    (hg : G.SyntacticallyGrassroots 𝒢) : R.SyntacticallyGrassroots 𝒢 := by
  obtain ⟨K, hK, hKG, n, hn, hi⟩ := hg
  have key : K ∈ Gs → R.SyntacticallyGrassroots 𝒢 := by
    intro hKs
    obtain ⟨n', hn', hi'⟩ := h.intro K hKs n hn hi
    exact ⟨R, hA.mem, Or.inl rfl, n', hn', hi'⟩
  rcases hKG with rfl | hKG
  · exact key hG
  · rcases h.supers G hG _ hKG with hs | ⟨K', hK', e⟩
    · exact ⟨K, hK, Or.inr hs, n, hn, hi⟩
    · exact key (hA.s1 _ (h.sub K' hK').1 _ hK e ▸ hK')

end Makes

/-! ## The five operations -/

section
variable {𝒢 : Set (Contract TS)} {R : Contract TS}

theorem mem_insertIdx_or {α : Type} {as : List α} {n : ℕ} {a b : α} (h : b ∈ as.insertIdx n a) :
    b = a ∨ b ∈ as := by
  by_cases hp : n ≤ as.length
  · exact (List.mem_insertIdx hp).1 h
  · rw [List.insertIdx_of_length_lt (h := by omega)] at h
    exact Or.inr h

theorem mem_insertIdx_of {α : Type} {as : List α} {n : ℕ} {a b : α} (h : b ∈ as) :
    b ∈ as.insertIdx n a := by
  by_cases hp : n ≤ as.length
  · exact (List.mem_insertIdx hp).2 (Or.inr h)
  · rwa [List.insertIdx_of_length_lt (h := by omega)]

theorem mem_insertAll_of {α : Type} {g : Var → α} {b : α} : ∀ {ps : List (ℕ × Var)} {as : List α},
    b ∈ as → b ∈ insertAll g as ps
  | [], _, h => h
  | _ :: ps, _, h => mem_insertAll_of (ps := ps) (mem_insertIdx_of h)

theorem mem_insertAll_or {α : Type} {g : Var → α} {b : α} : ∀ {ps : List (ℕ × Var)} {as : List α},
    b ∈ insertAll g as ps → (∃ p ∈ ps, b = g p.2) ∨ b ∈ as
  | [], _, h => Or.inr h
  | p :: ps, _, h => by
    rcases mem_insertAll_or (ps := ps) h with ⟨q, hq, e⟩ | h
    · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, e⟩
    · exact (mem_insertIdx_or h).imp (fun e => ⟨p, List.mem_cons_self, e⟩) id

theorem moves_liftLit {W : Pred → List (ℕ × Var)} {T U : String} {C : Imp TS}
    (hF : ∀ φ, W φ ≠ [] → φ.own {U} T ≠ φ) (hv : ∀ φ, ∀ p ∈ W φ, p.2 ∉ C.vars) :
    Moves {U} T C (liftLit W {U} T) where
  neg _ := rfl
  agent _ := rfl
  pred _ := rfl
  same l h := by
    have h0 : W l.atom.pred = [] := by
      by_contra h1
      exact hF _ h1 h
    obtain ⟨n, a, ⟨φ, as⟩⟩ := l
    simp only at h h0
    simp only [liftLit, h, h0, insertAll, List.foldl_nil]
  keeps l x := fun ⟨t, ht, ho⟩ => ⟨t, mem_insertAll_of (g := fun x => Tm.leaf (some x)) ht, ho⟩
  new l x := by
    rintro ⟨t, ht, ho⟩ hx
    rcases mem_insertAll_or (g := fun x => Tm.leaf (some x)) ht with ⟨p, hp, rfl⟩ | ht
    · obtain rfl : x = p.2 := by simpa using Tm.occurs_leaf.1 ho
      refine absurd (Or.inl ?_) (hv _ p hp)
      exact hx.imp (fun ⟨l, hl, e⟩ => ⟨l, hl, Or.inl e⟩) (fun ⟨l, hl, e⟩ => ⟨l, hl, Or.inl e⟩)
    · exact ⟨t, ht, ho⟩

theorem own_introductory {A : Set String} {T : String} {n : NamedImp TS} (h : n.imp.Introductory) :
    (n.own A T).imp.Introductory := (moves_ownLit A T n.imp).introductory n.imp.ty h

theorem Adding.makes {G : Contract TS} {c : NamedImp TS} (h : Adding 𝒢 G c R) (hG : G ∈ 𝒢)
    (hne : G ≠ R) : Makes 𝒢 {G} R where
  sub := by rintro K rfl; exact ⟨hG, hne⟩
  supers := by rintro K rfl T hT; exact Or.inl ((h.supers T).2 hT)
  intro := by
    rintro K rfl n₀ hn₀ hi
    exact ⟨_, (h.imps _).2 (Or.inl ⟨n₀, hn₀, rfl⟩), own_introductory hi⟩

/-- "By C3 each implication of the result with the origin of `I` is `I`." -/
theorem Augmenting.makes {G : Contract TS} {N : Set (NamedImp TS)} {c : NamedImp TS → NamedImp TS}
    (h : Augmenting 𝒢 G N c R)
    (hA : Around 𝒢 R) (hG : G ∈ 𝒢) (hne : G ≠ R) : Makes 𝒢 {G} R where
  sub := by rintro K rfl; exact ⟨hG, hne⟩
  supers := by rintro K rfl T hT; exact Or.inl ((h.supers T).2 hT)
  intro := by
    rintro K rfl n₀ hn₀ hi
    by_cases e : n₀ ∈ N
    · have h1 : (c n₀).originImp.Introductory := by
        rw [(h.origin n₀ e).1]
        show (n₀.originImp.mapLits _).Introductory
        exact (moves_ownLit _ _ n₀.originImp).introductory n₀.originImp.ty
          (((hA.wf K hG hne).c3.2.1 n₀ hn₀ (Or.inl hi)).introductory.2 hi)
      have hc := (h.imps (c n₀)).2 (Or.inr ⟨n₀, e, rfl⟩)
      exact ⟨c n₀, hc, (h.defined.c3.2.1 _ hc (Or.inr h1)).introductory.1 h1⟩
    · exact ⟨_, (h.imps _).2 (Or.inl ⟨n₀, hn₀, e, rfl⟩), own_introductory hi⟩

theorem Lifting.makes {G : Contract TS} {new : Pred → List (ℕ × TS.Ty)}
    {W : NamedImp TS → Pred → List (ℕ × Var)} (h : Lifting 𝒢 G new W R) (hA : Around 𝒢 R) (hG : G ∈ 𝒢)
    (hne : G ≠ R) : Makes 𝒢 {G} R where
  sub := by rintro K rfl; exact ⟨hG, hne⟩
  supers := by rintro K rfl T hT; exact Or.inl ((h.supers T).2 hT)
  intro := by
    rintro K rfl n hn hi
    have hF : ∀ φ, new φ ≠ [] → φ.own {K.text} R.text ≠ φ := by
      intro φ hφ e
      obtain ⟨hp, d, hd, rfl, -⟩ := h.lifted φ hφ
      obtain ⟨nm, hnm⟩ := (((hA.wf K hG hne).decls.1 d hd).2.2.2).resolve_left hp
      rw [hnm] at e
      simp only [Pred.own, Set.mem_singleton_iff, ite_true, Pred.decl.injEq, and_true] at e
      exact hne (hA.s1 _ hG _ hA.mem e.symm)
    obtain ⟨n', hn', -, -, -, ⟨hv, hw, -, e⟩, -⟩ := h.imps.1 n hn
    refine ⟨n', hn', e ▸ (moves_liftLit (fun φ h1 => hF φ fun h2 => h1 ?_) hv).introductory _ hi⟩
    have := hw φ
    rw [h2] at this
    exact List.forall₂_nil_left_iff.1 this

theorem Including.makes {G S : Contract TS} (h : Including 𝒢 G S R) (hA : Around 𝒢 R) (hG : G ∈ 𝒢)
    (hne : G ≠ R) (hS : S ≠ R) : Makes 𝒢 {G, S} R := by
  refine ⟨?_, ?_, ?_⟩
  · rintro K (rfl | rfl)
    · exact ⟨hG, hne⟩
    · exact ⟨h.super.1, hS⟩
  · intro K hK T hT
    by_cases hTS : T = S.text
    · exact Or.inr ⟨S, Or.inr rfl, hTS.symm⟩
    refine Or.inl ((h.supers T).2 ⟨?_, hTS⟩)
    rcases hK with rfl | rfl
    · exact hT
    · obtain ⟨K', h1, h2, h3⟩ := hA.s2 G hG _ h.super.2
      obtain rfl := hA.s1 _ h1 _ h.super.1 h2
      exact h3 T hT
  · intro K hK n₀ hn₀ hi
    exact ⟨_, (h.imps _).2 ⟨K, hK, n₀, hn₀, rfl⟩, own_introductory hi⟩

/-- "By C3 each implication of the result with the origin of `I` is `I`." -/
theorem Union.makes {Gs : Set (Contract TS)} (h : Union 𝒢 Gs R) (hA : Around 𝒢 R) (hne : R ∉ Gs) :
    Makes 𝒢 Gs R where
  sub K hK := ⟨h.sub hK, fun e => hne (e ▸ hK)⟩
  supers K hK T hT := Or.inl ((h.supers T).2 ⟨K, hK, hT⟩)
  intro K hK n₀ hn₀ hi := by
    obtain ⟨n, hn, -, -, ⟨h1, h2, h3⟩, -⟩ := h.all _ ⟨K, hK, n₀, hn₀, rfl⟩
    have hKR : K ≠ R := fun e => hne (e ▸ hK)
    have h4 : (n₀.own (Contract.text '' Gs) R.text).originImp.Introductory := by
      show (n₀.originImp.mapLits _).Introductory
      exact (moves_ownLit _ _ n₀.originImp).introductory n₀.originImp.ty
        (((hA.wf K (h.sub hK) hKR).c3.2.1 n₀ hn₀ (Or.inl hi)).introductory.2 hi)
    have h5 := h4.congr h1 h2 h3
    exact ⟨n, hn, (h.defined.c3.2.1 n hn (Or.inr h5)).introductory.1 h5⟩

variable (𝒢) in
/-- `R` is the result of an operation applied to the contracts `Gs`.  Including is applied to `G` and its
supercontract `S`.
"Let `G`, `G′` and `G₁, …, Gₖ` be well-formed contracts, and `S` a supercontract of `G`."
Difference: none. -/
inductive Operation : Set (Contract TS) → Contract TS → Prop
  | adding {G c R} : Adding 𝒢 G c R → Operation {G} R
  | augmenting {G N c R} : Augmenting 𝒢 G N c R → Operation {G} R
  | lifting {G new W R} : Lifting 𝒢 G new W R → Operation {G} R
  | including {G S R} : Including 𝒢 G S R → Operation {G, S} R
  | union {Gs R} : Union 𝒢 Gs R → Operation Gs R

theorem Operation.makes {Gs : Set (Contract TS)} (h : Operation 𝒢 Gs R) (hA : Around 𝒢 R)
    (hG : Gs ⊆ 𝒢) (hne : R ∉ Gs) : Makes 𝒢 Gs R := by
  cases h with
  | adding h => exact h.makes (hG rfl) fun e => hne e.symm
  | augmenting h => exact h.makes hA (hG rfl) fun e => hne e.symm
  | lifting h => exact h.makes hA (hG rfl) fun e => hne e.symm
  | including h =>
    exact h.makes hA (hG (Or.inl rfl)) (fun e => hne (Or.inl e.symm)) fun e => hne (Or.inr e.symm)
  | union h => exact h.makes hA hne

/-- "Adding, augmenting and lifting keep the supercontracts of `G`".
Difference: none. -/
theorem subcontract_keep {G H : Contract TS} (hG : G.IsSuper 𝒢 H)
    (h : (∃ c, Adding 𝒢 G c R) ∨ (∃ n c, Augmenting 𝒢 G n c R) ∨ ∃ new W, Lifting 𝒢 G new W R) :
    R.IsSuper 𝒢 H := by
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact ⟨hG.1, (h.supers _).2 hG.2⟩

/-- Proposition (The operations produce syntactically grassroots contracts).
"Each operation of Definition applied to syntactically grassroots contracts produces a syntactically
grassroots contract."
Difference: widening.  Decision 153. -/
theorem operations_keep {Gs : Set (Contract TS)} (h : Operation 𝒢 Gs R) (hA : Around 𝒢 R)
    (hG : Gs ⊆ 𝒢) (hne : R ∉ Gs) (hg : ∃ G ∈ Gs, G.SyntacticallyGrassroots 𝒢) :
    R.SyntacticallyGrassroots 𝒢 :=
  let ⟨_, hGs, hg⟩ := hg
  (h.makes hA hG hne).grassroots hA hGs hg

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
    exact operations_keep hop hA hH hne ⟨H, hHs, hH' H hHs⟩

/-- A contract that inherits from syntactically grassroots contracts is syntactically grassroots. -/
theorem Contract.Inherits.grassroots (h𝒢 : ContractSet.WellFormed 𝒢) {Gs : Set (Contract TS)}
    (h : R.Inherits 𝒢 Gs) (hg : ∀ G ∈ Gs, G.SyntacticallyGrassroots 𝒢) :
    R.SyntacticallyGrassroots 𝒢 := h.2.2.2.2.2.grassroots h𝒢 hg

/-- Not in the paper since a5251bff.  A grassroots contracts inheritance graph has contracts as its nodes, each
with a name unique within the graph.  Each of its hyperedges is from a contract to contracts it inherits
from. -/
structure InheritanceGraph (𝒢 : Set (Contract TS)) where
  nodes : Set (Contract TS)
  edges : Set (Contract TS × Set (Contract TS))
  names : ∀ G ∈ nodes, ∀ K ∈ nodes, G.name = K.name → G = K
  ends : ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2 ⊆ nodes
  inherits : ∀ e ∈ edges, e.1.Inherits 𝒢 e.2

end

end Grassroots.Calculus
