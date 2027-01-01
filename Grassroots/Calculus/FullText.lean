/-
Grassroots Contracts Calculus, Section 2.2, Definitions (Acts and citations of a contract) and (Full text),
as Section 4.2 uses them.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, branch revision, commit 05102100,
sections/01a-english.tex and sections/01c2-english-operations.tex.
-/
import Grassroots.Calculus.Citations
import Mathlib.Logic.Relation

namespace Grassroots.Calculus

variable {TS : TypeSystem}

/-! ## The parts of an act and of an implication, as sets -/

namespace Parts
variable {α β γ δ : Type}

/-- The parts of all of them. -/
def all (s : Set (Parts α β)) : Parts α β :=
  ⟨{x | ∃ p ∈ s, x ∈ p.head}, {x | ∃ p ∈ s, x ∈ p.body}, {x | ∃ p ∈ s, x ∈ p.guards}⟩

/-- The one has the parts of the other. -/
def Sub (p q : Parts α β) : Prop := p.head ⊆ q.head ∧ p.body ⊆ q.body ∧ p.guards ⊆ q.guards

theorem Sub.refl (p : Parts α β) : p.Sub p := ⟨subset_rfl, subset_rfl, subset_rfl⟩

theorem Sub.trans {p q r : Parts α β} (h : p.Sub q) (h' : q.Sub r) : p.Sub r :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem Sub.antisymm {p q : Parts α β} (h : p.Sub q) (h' : q.Sub p) : p = q :=
  Parts.ext (h.1.antisymm h'.1) (h.2.1.antisymm h'.2.1) (h.2.2.antisymm h'.2.2)

theorem Sub.map {p q : Parts α β} (h : p.Sub q) (f : α → γ) (g : β → δ) :
    (p.map f g).Sub (q.map f g) := ⟨Set.image_mono h.1, Set.image_mono h.2.1, h.2.2⟩

theorem sub_all {s : Set (Parts α β)} {p : Parts α β} (h : p ∈ s) : p.Sub (all s) :=
  ⟨fun _ hx => ⟨p, h, hx⟩, fun _ hx => ⟨p, h, hx⟩, fun _ hx => ⟨p, h, hx⟩⟩

theorem all_sub {s : Set (Parts α β)} {q : Parts α β} (h : ∀ p ∈ s, p.Sub q) : (all s).Sub q :=
  ⟨fun _ ⟨p, hp, hx⟩ => (h p hp).1 hx, fun _ ⟨p, hp, hx⟩ => (h p hp).2.1 hx,
    fun _ ⟨p, hp, hx⟩ => (h p hp).2.2 hx⟩

theorem map_congr {f f' : α → γ} {g g' : β → δ} {p : Parts α β} (h : ∀ x ∈ p.head, f x = f' x)
    (h' : ∀ x ∈ p.body, g x = g' x) : p.map f g = p.map f' g' :=
  Parts.ext (Set.image_congr h) (Set.image_congr h') rfl

theorem map_map {ε ζ : Type} (f : α → γ) (g : β → δ) (f' : γ → ε) (g' : δ → ζ) (p : Parts α β) :
    (p.map f g).map f' g' = p.map (f' ∘ f) (g' ∘ g) :=
  Parts.ext (Set.image_image _ _ _) (Set.image_image _ _ _) rfl

end Parts

def ActBody.parts (A : ActBody TS) : Parts Effect Condition :=
  ⟨{e | e ∈ A.effects}, {k | k ∈ A.conditions}, {x | x ∈ A.guards}⟩

def Additions.parts (a : Additions) : Parts Effect Condition :=
  ⟨{e | e ∈ a.effects}, {k | k ∈ a.conditions}, {x | x ∈ a.guards}⟩

/-- The literals of the effects and of the conditions, with the guards. -/
def Lexicon.litParts (L : Lexicon TS) (p : Parts Effect Condition) : Parts BLit BLit :=
  p.map L.effLit L.condLit

theorem Lexicon.impOf_parts (L : Lexicon TS) (A : ActBody TS) :
    (L.impOf A).parts = L.litParts A.parts := by
  ext x <;> simp [Imp.parts, impOf, litParts, Parts.map, ActBody.parts]

/-- The variables of the literals and the guards. -/
def Parts.vars (p : Parts BLit BLit) : Set Var :=
  {x | x ∈ p.guards ∨ ∃ l, (l ∈ p.head ∨ l ∈ p.body) ∧
    (l.agent = x ∨ ∃ t ∈ l.atom.args, t.Occurs (some x))}

theorem Imp.vars_parts (C : Imp TS) : C.vars = C.parts.vars := by
  ext x
  simp only [Imp.vars, Imp.headVars, Imp.bodyVars, Parts.vars, Imp.parts, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨l, hl, h⟩ | ⟨l, hl, h⟩) | h)
    · exact Or.inr ⟨l, Or.inl hl, h⟩
    · exact Or.inr ⟨l, Or.inr hl, h⟩
    · exact Or.inl h
  · rintro (h | ⟨l, hl | hl, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨l, hl, h⟩)
    · exact Or.inl (Or.inr ⟨l, hl, h⟩)

/-! ## The contracts in the grassroots language -/

/-- "A sentence '`N`: `T′:n N′`, only if `K`, with the consent of `A`, and then `E`.' of `T` cites the one
named act `N′` of clause `n` of `T′`, or the one named act of the clause if `N′` is left out.  It adds the
conditions `K`, the agents `A` and the effects `E` to each sentence of the named act, and names it `N`."  `within` is the clause of
`T` that has the citation, and `clause` is `n`.
Difference: representation.  Decision 160. -/
structure Citation (ι : Type) where
  within : ℕ
  name : String
  target : ι
  clause : ℕ
  act : String
  adds : Additions

/-- Contracts in the grassroots language, with an index for each.  "Let `T` be a contract in the grassroots
language that inherits from `T₁, …, Tₖ`".  They have their vocabularies, the contracts
`T₁, …, Tₖ` that the first line names after 'inherits from', the contracts that each is a subcontract of,
the parametric acts and the citations.  `has T S s` is the phrase that `T` has for the phrase `s` of `S`,
and `new T S s` has the position in its atom and the type of each new place.
Difference: representation.  Decision 160. -/
structure Lang (TS : TypeSystem) (ι : Type) where
  name : ι → String
  text : ι → String
  lex : ι → Lexicon TS
  parents : ι → List ι
  sub : ι → Set ι
  own : ι → Set (PAct TS)
  within : ι → String → ℕ
  cites : ι → List (Citation ι)
  has : ι → ι → Phrase → Phrase
  new : ι → ι → Phrase → List (ℕ × TS.Ty)

/-- The origin of an act: "the name of a contract and the act as that contract has it", with the name of the act
and its parts.  The acts with the same first two are of one named act.
Difference: representation.  Decisions 159, 233. -/
abbrev Key := String × String × Parts Effect Condition

/-- The two origins are of sentences of one named act. -/
def Key.Named (k k' : Key) : Prop := k.1 = k'.1 ∧ k.2.1 = k'.2.1

/-- An act of a full text: its name, its parts, the parts of its origin, the types of its names and the
pairs of its names that are possibly one.  Decision 159. -/
structure FAct (TS : TypeSystem) where
  name : String
  parts : Parts Effect Condition
  origin : Parts Effect Condition
  ty : Var → TS.Ty
  one : Set (Var × Var)

/-- The full texts of the contracts.  "Acts of one origin are one act": so an act of a full text is given by
its origin in the contract that has it, `Key`.  `fact T S k f` is the fact `f` of the act `k` of `S` in the phrase that `T`
has for the phrase of `f`, and `new T S k s` has the position and the name of each new place of the phrase
that `T` has for `s`.
Difference: representation.  Decision 159. -/
structure Texts (TS : TypeSystem) (ι : Type) where
  dom : ι → Set Key
  act : ι → Key → FAct TS
  fact : ι → ι → Key → Fact → Fact
  new : ι → ι → Key → Phrase → List (ℕ × Var)

variable {ι : Type} (Λ : Lang TS ι) (X : Texts TS ι)

/-- The origin of the act `a` of `T`: "the name of `T` and the act as its origin".
Difference: none. -/
def Lang.key (T : ι) (a : PAct TS) : Key := (Λ.name T, a.name, a.body.parts)

/-- "`T` inherits from the contracts that its first line names after 'inherits from', and from each
contract that one of them inherits from."
Difference: none. -/
def Lang.Inh : ι → ι → Prop := Relation.TransGen fun T S => S ∈ Λ.parents T

/-- The parts of an act of `S` in the phrases of `T`. -/
def Texts.tr (T S : ι) (k : Key) (p : Parts Effect Condition) : Parts Effect Condition :=
  p.map (fun e => ⟨e.noLonger, X.fact T S k e.fact⟩) (fun e => ⟨e.neg, X.fact T S k e.fact⟩)

/-- The facts of the parts. -/
def Parts.Facts (p : Parts Effect Condition) (f : Fact) : Prop :=
  (∃ e ∈ p.head, e.fact = f) ∨ ∃ k ∈ p.body, k.fact = f

/-- A fact of an act of the full text, or of its origin. -/
def FAct.Facts (a : FAct TS) (f : Fact) : Prop := a.parts.Facts f ∨ a.origin.Facts f

/-- The act with the origin `k` is of "the one named act `N′` of clause `n` of `T′`" that the citation cites.  Its
sentences are parametric acts of `T′`, or the acts that a citation of `T′` names `N′`: "The acts of a clause include
those that it cites."
Difference: none. -/
inductive Lang.Cited : Citation ι → Key → Prop
  | own {c : Citation ι} {a : PAct TS} : a ∈ Λ.own c.target → Λ.within c.target a.name = c.clause →
      a.name = c.act → Lang.Cited c (Λ.key c.target a)
  | cite {c c' : Citation ι} {k : Key} : c' ∈ Λ.cites c.target → c'.within = c.clause → c'.name = c.act →
      Lang.Cited c' k → Lang.Cited c k

/-- The acts with the origin `k` of `T₁, …, Tₖ`, in the phrases of `T`. -/
def Lang.fromParents (T : ι) (k : Key) : Set (Parts Effect Condition) :=
  {p | ∃ i ∈ Λ.parents T, k ∈ X.dom i ∧ p = X.tr T i k (X.act i k).parts}

/-- Items 2 and 3: the act that `T` cites of a contract that `T` is a subcontract of, and "The additions of
each citation of `T`, added to the act it cites."
Difference: representation.  Decision 159. -/
def Lang.fromCites (T : ι) (k : Key) : Set (Parts Effect Condition) :=
  {p | ∃ c ∈ Λ.cites T, Λ.Cited c k ∧
    (p = c.adds.parts ∨ c.target ∈ Λ.sub T ∧ p = (X.act c.target k).parts)}

/-- Item 4: "Each act of `T`".  "A sentence '`N`: `A` may jointly `f`, with the consent of `A′`, provided `K`.' of
`T` is the parametric act named `N` that `A` and `A′` guard, with the effects `E_f` and the conditions `K_f` and
`K`.  With a list `E` of effects in place of `f`, its effects are `E` and its conditions `K`."  Here the act has
its guards, its effects and its conditions, and not the words of the sentence.
Difference: representation.  Decision 45. -/
def Lang.fromOwn (T : ι) (k : Key) : Set (Parts Effect Condition) :=
  {p | ∃ a ∈ Λ.own T, k = Λ.key T a ∧ p = a.body.parts}

open Classical in
/-- "If `T` cites the act, its name is that of its first citation in `T`.  Else it is the name in the first `Tᵢ`
that has another name for the act than its origin has, or the name in its origin if there is no such `Tᵢ`."
Difference: none. -/
noncomputable def Lang.nameOf (T : ι) (k : Key) : String :=
  match (Λ.cites T).find? fun c => decide (Λ.Cited c k) with
  | some c => c.name
  | none =>
    match (Λ.parents T).find? fun i => decide (k ∈ X.dom i ∧ (X.act i k).name ≠ k.2.1) with
    | some i => (X.act i k).name
    | none => k.2.1

/-- Definition (Full text), of each of the contracts.  "The full text of `T` has:"
Difference: representation.  Decisions 159, 160. -/
structure IsFullText : Prop where
  /-- Items 1, 2 and 4: the acts. -/
  dom : ∀ T k, k ∈ X.dom T ↔ (∃ i ∈ Λ.parents T, k ∈ X.dom i) ∨ (∃ c ∈ Λ.cites T, Λ.Cited c k) ∨
    ∃ a ∈ Λ.own T, k = Λ.key T a
  /-- "Acts of one origin are one act, with the conditions, the agents and the effects of all of them." -/
  parts : ∀ T, ∀ k ∈ X.dom T, (X.act T k).parts =
    Parts.all (Λ.fromParents X T k ∪ (Λ.fromCites X T k ∪ Λ.fromOwn T k))
  name : ∀ T, ∀ k ∈ X.dom T, (X.act T k).name = Λ.nameOf X T k
  /-- "the act and its origin in the phrases that `T` has for theirs".  "Two names of an act of the full
  text of `T` are possibly one if and only if they are so in its origin." -/
  origin_parent : ∀ T, ∀ i ∈ Λ.parents T, ∀ k ∈ X.dom i,
    (X.act T k).origin = X.tr T i k (X.act i k).origin ∧ (X.act T k).one = (X.act i k).one
  /-- "with the origin that the act has in the full text of `T′`" -/
  origin_cite : ∀ T, ∀ c ∈ Λ.cites T, c.target ∈ Λ.sub T → ∀ k, Λ.Cited c k →
    (X.act T k).origin = (X.act c.target k).origin ∧ (X.act T k).one = (X.act c.target k).one
  /-- "with the name of `T` and the act as its origin" -/
  origin_own : ∀ T, ∀ a ∈ Λ.own T, (X.act T (Λ.key T a)).origin = a.body.parts ∧
    (X.act T (Λ.key T a)).one = {x | x ∈ a.body.one}
  /-- "A name in an act of `Tᵢ`, or in an act that `T` cites, keeps its type in the full text of `T`." -/
  ty_keep : ∀ T S, Λ.Inh T S → ∀ k ∈ X.dom S,
    ∀ x ∈ ((Λ.lex S).litParts (X.act S k).parts).vars ∪ ((Λ.lex S).litParts (X.act S k).origin).vars,
      (X.act T k).ty x = (X.act S k).ty x

variable {Λ X} in
/-- The act that a citation of `T` cites is in the full text of `T′`. -/
theorem IsFullText.dom_cited (hX : IsFullText Λ X) {c : Citation ι} {k : Key} (h : Λ.Cited c k) :
    k ∈ X.dom c.target := by
  cases h with
  | own ha _ _ => exact (hX.dom _ _).2 (Or.inr (Or.inr ⟨_, ha, rfl⟩))
  | cite hc _ _ h => exact (hX.dom _ _).2 (Or.inr (Or.inl ⟨_, hc, h⟩))

/-- The clause has one named act of the name `N′`: "the one named act `N′` of clause `n` of `T′`".  Its sentences
are acts of `T′`, or `T′` cites it.  The clause is `n` of `T′`, for the citation `c`.
Section 2.2. -/
structure Lang.OneTerm (c : Citation ι) : Prop where
  some : (∃ a ∈ Λ.own c.target, Λ.within c.target a.name = c.clause ∧ a.name = c.act) ∨
    ∃ b ∈ Λ.cites c.target, b.within = c.clause ∧ b.name = c.act
  own_cite : ∀ a ∈ Λ.own c.target, ∀ b ∈ Λ.cites c.target, Λ.within c.target a.name = c.clause →
    a.name = c.act → b.within = c.clause → b.name ≠ c.act
  cite : ∀ b ∈ Λ.cites c.target, ∀ b' ∈ Λ.cites c.target, b.within = c.clause → b.name = c.act →
    b'.within = c.clause → b'.name = c.act → b = b'

variable {Λ} in
/-- A citation of `T` is of the sentences of at most one named act, if the clause that each citation cites has one
named act of the name that it cites. -/
theorem Lang.Cited.unique (h : ∀ T, ∀ c ∈ Λ.cites T, Λ.OneTerm c) {T : ι} {c : Citation ι}
    (hc : c ∈ Λ.cites T) {k k' : Key} (hk : Λ.Cited c k) (hk' : Λ.Cited c k') : k.Named k' := by
  induction hk generalizing T with
  | own ha hn he =>
    cases hk' with
    | own _ _ he' => exact ⟨rfl, he.trans he'.symm⟩
    | cite hb hn' he' _ => exact ((h T _ hc).own_cite _ ha _ hb hn he hn' he').elim
  | cite hb hn he _ ih =>
    cases hk' with
    | own ha' hn' he' => exact ((h T _ hc).own_cite _ ha' _ hb hn' he' hn he).elim
    | cite hb' hn' he' h' =>
      obtain rfl := (h T _ hc).cite _ hb _ hb' hn he hn' he'
      exact ih hb h'

variable {Λ} in
/-- A citation is of an act, if the clause that each citation cites has an act or citation of the name that it
cites, and the contracts that a contract cites are written before it. -/
theorem Lang.Cited.exists (h : ∀ T, ∀ c ∈ Λ.cites T, Λ.OneTerm c) {r : ι → ι → Prop} (wf : WellFounded r)
    (hr : ∀ T, ∀ c ∈ Λ.cites T, r c.target T) : ∀ T, ∀ c ∈ Λ.cites T, ∃ k, Λ.Cited c k := by
  intro T
  induction T using wf.induction with
  | _ T ih =>
    intro c hc
    rcases (h T c hc).some with ⟨a, ha, hn, he⟩ | ⟨b, hb, hn, he⟩
    · exact ⟨_, .own ha hn he⟩
    · obtain ⟨k, hk⟩ := ih _ (hr T c hc) b hb
      exact ⟨k, .cite hb hn he hk⟩

/-- What Sections 2.2 and 3.3 have of the contracts and of their vocabularies.
Difference: representation, narrowing.  Decisions 160, 182. -/
structure Lang.Wf : Prop where
  /-- The contracts that a contract names are written before it. -/
  wf : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T
  /-- "`T` inherits from `T′` or is a subcontract of `T′`." -/
  cites_sub : ∀ T, ∀ c ∈ Λ.cites T, c.target ∈ Λ.sub T ∨ Λ.Inh T c.target
  /-- "Let `T` not inherit from `S`.  Then `T` is a subcontract of `S` if …" -/
  sub_iff : ∀ T, Λ.parents T ≠ [] → ∀ S, S ∈ Λ.sub T ↔ (∃ i ∈ Λ.parents T, S ∈ Λ.sub i) ∧ ¬ Λ.Inh T S
  sub_not : ∀ T, ∀ S ∈ Λ.sub T, ¬ Λ.Inh T S
  text_inj : ∀ S S', Λ.text S = Λ.text S' → S = S'
  /-- A contract that `T` inherits from or cites has not the name of `T`, or has no such act.  This follows if no two
  contracts have the same name (`IsFullText.fresh`). -/
  own_new : ∀ T, ∀ a ∈ Λ.own T, (∀ i ∈ Λ.parents T, Λ.key T a ∉ X.dom i) ∧ ∀ c ∈ Λ.cites T, ¬ Λ.Cited c (Λ.key T a)
  /-- "The sentences of `T` with the name `N` are the named act `N`.  They are of one clause, with the same agents."
  By `within` they are of one clause. -/
  own_named : ∀ T, ∀ a ∈ Λ.own T, ∀ a' ∈ Λ.own T, a.name = a'.name →
    ∀ x, x ∈ ((Λ.lex T).impOf a.body).agents ↔ x ∈ ((Λ.lex T).impOf a'.body).agents
  /-- "Acts of one origin are one act": the origin is in the phrases of `T`, here by the literals of its facts. -/
  one_origin : ∀ T, ∀ k ∈ X.dom T, ∀ k' ∈ X.dom T, k.Named k' →
    (Λ.lex T).litParts (X.act T k).origin = (Λ.lex T).litParts (X.act T k').origin → k = k'
  /-- "The vocabularies of `T` are its vocabulary and those of the contracts that it is a subcontract of, and
  the facts of `T` are of them." -/
  facts : ∀ S, ∀ k ∈ X.dom S, ∀ f, (X.act S k).Facts f → (Λ.lex S).Has f.phrase
  /-- "If a contract that `T` inherits from has another phrase `s′` for `s`, it is the phrase that `T` has
  for `s′`." -/
  coherent : ∀ T T' S, Λ.Inh T T' → Λ.Inh T' S → ∀ k ∈ X.dom S, ∀ f, (X.act S k).Facts f →
    X.fact T S k f = X.fact T T' k (X.fact T' S k f)
  phrase : ∀ T S, Λ.Inh T S → ∀ k ∈ X.dom S, ∀ f, (X.act S k).Facts f →
    (X.fact T S k f).phrase = Λ.has T S f.phrase
  /-- "The phrase that `T` has for a phrase `s` of a contract that `T` inherits from has the atom of `s`, with
  one more argument for each new place, at the same positions in all atoms of one predicate."  The last words
  are `NewPlaces.places`.  A predicate of a contract that `T` inherits from
  is in `T` a predicate of `T`. -/
  atom : ∀ T S, Λ.Inh T S → ∀ k ∈ X.dom S, ∀ f, (X.act S k).Facts f →
    (X.fact T S k f).agent = f.agent ∧
    (Λ.lex T).atomOf (X.fact T S k f) =
      ⟨((Λ.lex S).pred f.phrase).own {U | ∃ K, Λ.Inh T K ∧ U = Λ.text K} (Λ.text T),
        insertAll (fun x => Tm.leaf (some x)) ((Λ.lex S).atomOf f).args (X.new T S k f.phrase)⟩
  /-- A name in a new place is new to each sentence of the named act, and is of the type of the place. -/
  names : ∀ T S, Λ.Inh T S → ∀ k ∈ X.dom S, ∀ f, (X.act S k).Facts f →
    List.Forall₂ (fun p q => q.1 = p.1 ∧ (X.act T k).ty q.2 = p.2) (Λ.new T S f.phrase)
      (X.new T S k f.phrase)
  fresh : ∀ T S, Λ.Inh T S → ∀ k ∈ X.dom S, ∀ f, (X.act S k).Facts f →
    ∀ p ∈ X.new T S k f.phrase, ∀ k' ∈ X.dom S, k.Named k' →
      p.2 ∉ ((Λ.lex S).litParts (X.act S k').parts).vars ∧ p.2 ∉ ((Λ.lex S).litParts (X.act S k').origin).vars
  /-- The phrase of `person` has no new place. -/
  person : ∀ T S s, (Λ.lex S).pred s = Pred.person → Λ.new T S s = []
  /-- "A phrase of a contract that `T` is a subcontract of has the atom that it has there." -/
  atom_sub : ∀ T, ∀ S ∈ Λ.sub T, ∀ k ∈ X.dom S, ∀ f, (X.act S k).Facts f →
    (Λ.lex T).atomOf f = (Λ.lex S).atomOf f
  /-- A predicate is `person`, `undertake` or a predicate of one of the contracts. -/
  pred : ∀ S s, (Λ.lex S).Has s → ∀ U n, (Λ.lex S).pred s = .decl U n → ∃ K, U = Λ.text K

/-! ## The names in the new places -/

/-- The new places.  `item1` is item 1 of Definition (Full text): "For each type of a new place of these phrases,
one name `w` is in each new place of that type, in the act and in its origin."  "The name `w` is the first name of
the names line of `T` that is of that type and is new to each sentence of the named act": so the sentences of one
named act have one name `w`.  `places` is that the
phrases of one predicate have their new places at the same positions.  `comp` is that the new places of the
phrase that `T` has for a phrase of `S` are those that `Tᵢ` gives it and those that `T` gives it.
Difference: representation.  Decision 160. -/
structure NewPlaces (Λ : Lang TS ι) (X : Texts TS ι) : Prop where
  item1 : ∀ T, ∀ i ∈ Λ.parents T, ∀ k, ∃ w : TS.Ty → Var, ∀ k', Key.Named k k' → ∀ s,
    X.new T i k' s = (Λ.new T i s).map fun p => (p.1, w p.2)
  places : ∀ T, ∀ i ∈ Λ.parents T, ∀ s s', (Λ.lex i).pred s = (Λ.lex i).pred s' →
    Λ.new T i s = Λ.new T i s' ∧ (Λ.lex T).pred (Λ.has T i s) = (Λ.lex T).pred (Λ.has T i s')
  comp : ∀ T, ∀ i ∈ Λ.parents T, ∀ S, Λ.Inh i S → ∀ k s,
    X.new T S k s = X.new i S k s ++ X.new T i k (Λ.has i S s) ∧ Λ.has T S s = Λ.has T i (Λ.has i S s)

/-- In the facts of an act of `S`, all of one predicate, `T` has one name for each new place.  So item 4 of file 117
needs no condition for it. -/
theorem one_name {Λ : Lang TS ι} {X : Texts TS ι} (h : NewPlaces Λ X) {T S : ι} (hS : Λ.Inh T S) (k : Key)
    {s s' : Phrase} (e : (Λ.lex S).pred s = (Λ.lex S).pred s') :
    X.new T S k s = X.new T S k s' ∧
      (Λ.lex T).pred (Λ.has T S s) = (Λ.lex T).pred (Λ.has T S s') := by
  have direct : ∀ T, ∀ i ∈ Λ.parents T, ∀ s s', (Λ.lex i).pred s = (Λ.lex i).pred s' →
      X.new T i k s = X.new T i k s' ∧
        (Λ.lex T).pred (Λ.has T i s) = (Λ.lex T).pred (Λ.has T i s') := by
    intro T i hi s s' e
    obtain ⟨w, hw⟩ := h.item1 T i hi k
    replace hw := hw k ⟨rfl, rfl⟩
    exact ⟨by rw [hw, hw, (h.places T i hi s s' e).1], (h.places T i hi s s' e).2⟩
  induction hS using Relation.TransGen.head_induction_on with
  | single hi => exact direct _ _ hi _ _ e
  | @head T i hi hS ih =>
    obtain ⟨a, b⟩ := direct T i hi _ _ ih.2
    rw [(h.comp T i hi S hS k s).1, (h.comp T i hi S hS k s').1, (h.comp T i hi S hS k s).2,
      (h.comp T i hi S hS k s').2, ih.1, a]
    exact ⟨rfl, b⟩

/-! ## The names of the contracts -/

variable {Λ X}

/-- `S` is `T`, or `T` inherits from it or is a subcontract of it, or a contract between them does. -/
def Lang.Below (Λ : Lang TS ι) : ι → ι → Prop := Relation.ReflTransGen fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T

theorem Lang.Below.of_cites (hc : ∀ T, ∀ c ∈ Λ.cites T, c.target ∈ Λ.sub T ∨ Λ.Inh T c.target) {T : ι}
    {c : Citation ι} (h : c ∈ Λ.cites T) :
    Relation.TransGen (fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) c.target T := by
  rcases hc T c h with h | h
  · exact .single (Or.inr h)
  · generalize c.target = S at h
    induction h with
    | single h => exact .single (Or.inl h)
    | tail _ h ih => exact .head (Or.inl h) ih

/-- The act of a citation has as its origin an act of a contract that is written no later than the cited one. -/
theorem Lang.Cited.name_below (hc : ∀ T, ∀ c ∈ Λ.cites T, c.target ∈ Λ.sub T ∨ Λ.Inh T c.target) {c : Citation ι}
    {k : Key} (h : Λ.Cited c k) : ∃ R, Λ.Below R c.target ∧ k.1 = Λ.name R := by
  induction h with
  | own ha _ _ => exact ⟨_, .refl, rfl⟩
  | cite hb _ _ _ ih =>
    obtain ⟨R, h1, h2⟩ := ih
    exact ⟨R, h1.trans (Lang.Below.of_cites hc hb).to_reflTransGen, h2⟩

theorem IsFullText.dom_below (hX : IsFullText Λ X) (hw : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T)
    (hc : ∀ T, ∀ c ∈ Λ.cites T, c.target ∈ Λ.sub T ∨ Λ.Inh T c.target) (S : ι) :
    ∀ k ∈ X.dom S, ∃ R, Λ.Below R S ∧ k.1 = Λ.name R := by
  induction S using hw.induction with
  | _ S ih =>
    intro k hk
    rcases (hX.dom S k).1 hk with ⟨i, hi, h⟩ | ⟨c, hcS, h⟩ | ⟨a, _, rfl⟩
    · obtain ⟨R, h1, h2⟩ := ih i (Or.inl hi) k h
      exact ⟨R, h1.tail (Or.inl hi), h2⟩
    · obtain ⟨R, h1, h2⟩ := h.name_below hc
      exact ⟨R, h1.trans (Lang.Below.of_cites hc hcS).to_reflTransGen, h2⟩
    · exact ⟨S, .refl, rfl⟩

/-- If no two contracts have the same name, `Lang.Wf.own_new` holds: an act of `T` has an origin
that no act has that `T` inherits or cites.  Decision 182. -/
theorem IsFullText.fresh (hX : IsFullText Λ X) (hw : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T)
    (hc : ∀ T, ∀ c ∈ Λ.cites T, c.target ∈ Λ.sub T ∨ Λ.Inh T c.target)
    (hn : ∀ S S', Λ.name S = Λ.name S' → S = S') (T : ι) (a : PAct TS) :
    (∀ i ∈ Λ.parents T, Λ.key T a ∉ X.dom i) ∧ ∀ c ∈ Λ.cites T, ¬ Λ.Cited c (Λ.key T a) := by
  have no : ¬ Relation.TransGen (fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) T T :=
    hw.transGen.irrefl.irrefl T
  refine ⟨fun i hi h => ?_, fun c hcT h => ?_⟩
  · obtain ⟨R, h1, h2⟩ := hX.dom_below hw hc i _ h
    obtain rfl := hn _ _ h2
    exact no (.tail' h1 (Or.inl hi))
  · obtain ⟨R, h1, h2⟩ := h.name_below hc
    obtain rfl := hn _ _ h2
    exact no (.trans_right h1 (Lang.Below.of_cites hc hcT))

end Grassroots.Calculus
