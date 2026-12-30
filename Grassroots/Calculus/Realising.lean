/-
Grassroots Contracts Calculus, Section 2.3 (Realising the Grassroots Language): Definition (Atoms of a
vocabulary), Definition (Implication of an act, act of an implication), Definition (The two maps),
Proposition (A contract and its implications), Observation (The set of the contracts).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 465894fd, sections/01b2-realising.tex.
-/
import Grassroots.Calculus.Language

namespace Grassroots.Calculus

variable {TS : TypeSystem}

/-- Two substitutions with the same value of a term agree on its leaves. -/
theorem Tm.bind_eq_bind {α β : Type} {σ τ : α → Tm β} {t : Tm α} (h : bind σ t = bind τ t) :
    ∀ a, t.Occurs a → σ a = τ a := by
  induction t using induct with
  | hleaf b =>
    intro a ha
    rw [occurs_leaf] at ha
    subst ha
    simpa using h
  | hconst c => intro a ha; exact absurd ha not_occurs_const
  | happ n ts ih =>
    intro a ha
    simp only [bind_app, app.injEq, true_and] at h
    obtain ⟨t, ht, ho⟩ := occurs_app.1 ha
    exact ih t ht (List.map_inj_left.1 h t ht) a ho

/-! ## The vocabulary and its atoms -/

/-- "The phrase '`x` has undertaken `c`', of every vocabulary, has the atom `undertake(x, c)`".
Difference: representation.  Decision 47. -/
def undertakePhrase : Phrase := ⟨[none, some "has", some "undertaken", none]⟩

/-- "A name is a variable of its type, a constant is itself, and 'any' is the anonymous variable."
Difference: none. -/
def Filler.tm : Filler → Tm (Option Var)
  | .name v => Tm.leaf (some v)
  | .const c => Tm.const c
  | .any => Tm.leaf none

theorem Filler.tm_injective : Function.Injective Filler.tm := by
  intro a b h
  cases a <;> cases b <;> simp_all [Filler.tm]

/-- The vocabulary of a contract in the grassroots language, with the atom of each phrase.
"Each phrase of the vocabulary of `T` with places `x, x₁, …, xₖ` has an atom `φ(x, x₁, …, xₖ)`".  The
atom is written `x:φ(t₁, …, tₖ)`: `pred` is `φ`, `args` is `t₁, …, tₖ`, and the leaf `i` is the place `i`
of the phrase, with place 0 the first.  "A phrase of a contract that `T` is a subcontract of has the atom
that it has there": these are `superPhrases`.
Difference: representation, reading.  Decision 47. -/
structure Lexicon (TS : TypeSystem) where
  vocab : Vocabulary TS
  superPhrases : Phrase → Prop
  pred : Phrase → Pred
  args : Phrase → List (Tm ℕ)
  /-- "The origin of the predicate of a phrase `s` is `T` if no contract that `T` inherits from or is a
  subcontract of has `s` or a phrase for which `T` has `s`, and otherwise its origin there." -/
  origin : Phrase → String

/-- The filler of each place of a fact. -/
def Fact.fillerAt (f : Fact) : ℕ → Filler
  | 0 => .name f.agent
  | i + 1 => f.rest.getD i .any

namespace Lexicon
variable (L : Lexicon TS)

/-- A phrase that the contract may have: of its vocabulary, of the vocabulary of a contract that
it is a subcontract of, or `x has undertaken c`. -/
def Has (ph : Phrase) : Prop := ph ∈ L.vocab.phrases ∨ L.superPhrases ph ∨ ph = undertakePhrase

/-- What Definition (Atoms of a vocabulary) has of the atoms. -/
structure Wf : Prop where
  /-- "Each phrase … with places `x, x₁, …, xₖ` has an atom `φ(x, x₁, …, xₖ)`". -/
  places : ∀ ph, L.Has ph → ∀ t ∈ L.args ph, ∀ i, t.Occurs i → i < ph.places
  occurs : ∀ ph, L.Has ph → ∀ i, 0 < i → i < ph.places → ∃ t ∈ L.args ph, t.Occurs i
  /-- "No two of these atoms have a common instance." -/
  apart : ∀ ph ph', L.Has ph → L.Has ph' → ∀ σ σ' : ℕ → Tm (Option Var),
    L.pred ph = L.pred ph' → σ 0 = σ' 0 →
    (L.args ph).map (Tm.bind σ) = (L.args ph').map (Tm.bind σ') → ph = ph'
  /-- "With the last place of a functional phrase and the number of a counted phrase as `xₖ`." -/
  functional : ∀ ph ∈ L.vocab.phrases, L.vocab.functional ph = true →
    ∃ ts, L.args ph = ts ++ [Tm.leaf (ph.places - 1)]
  counted : ∀ ph ∈ L.vocab.phrases, L.vocab.counted ph = true →
    ∃ ts, L.args ph = ts ++ [Tm.leaf (L.vocab.number ph)]
  /-- "The phrase '`x` has undertaken `c`', of every vocabulary, has the atom `undertake(x, c)`, with `c` of
  the type contract."  No vocabulary declares `undertake`. -/
  undertake : L.pred undertakePhrase = Pred.undertake ∧ L.args undertakePhrase = [Tm.leaf 1] ∧
    undertakePhrase ∉ L.vocab.phrases

/-! ## The agent atom of a fact -/

/-- "The agent atom of a fact is the atom `φ(x, t₁, …, tₖ)` of its phrase with the names and the
constants of the fact, and 'any', in its places, written `x:φ(t₁, …, tₖ)`."
Difference: none. -/
def atomOf (f : Fact) : Atom (Tm (Option Var)) :=
  ⟨L.pred f.phrase, (L.args f.phrase).map (Tm.bind fun i => (f.fillerAt i).tm)⟩

/-- "The clause of `φ`, for a phrase `s` declared derived by '`s` if `S`', has the atom of `s` as its
head and the atoms of the members of `S` as its body."
Difference: representation.  Decision 44. -/
def clauseOf (ph : Phrase) (d : DerivedBy TS) : Clause TS where
  self := d.vars.getD 0 ""
  params := (L.args ph).filterMap fun t => match t with
    | .leaf i => some (d.vars.getD i "")
    | _ => none
  body := d.facts.map L.atomOf
  ty := d.ty

/-- "The vocabulary of `T` declares the predicate `φ` of each of its atoms `φ(x, x₁, …, xₖ)` other than
`undertake(x, c)`, with the types of `x₁, …, xₖ`.  The predicate is computable or derived if the phrase is
so declared, and otherwise primitive, and it is reflexive, persistent, functional or counted if the phrase
is."
Difference: none. -/
def decls : List (Decl TS) :=
  L.vocab.phrases.map fun ph =>
    { pred := L.pred ph
      computable := L.vocab.computable ph
      reflexive := L.vocab.reflexive ph
      persistent := L.vocab.persistent ph
      functional := L.vocab.functional ph
      origin := L.origin ph
      counted := L.vocab.counted ph
      clause := (L.vocab.derived ph).map (L.clauseOf ph) }

/-- A fact of the vocabulary. -/
def IsFact (f : Fact) : Prop := L.Has f.phrase ∧ f.Full

variable {L}

/-- "Each fact is read in one way": from its agent atom. -/
theorem atomOf_inj (hL : L.Wf) {f f' : Fact} (hf : L.IsFact f) (hf' : L.IsFact f')
    (hag : f.agent = f'.agent) (h : L.atomOf f = L.atomOf f') : f = f' := by
  obtain ⟨ph, ag, rest⟩ := f
  obtain ⟨ph', ag', rest'⟩ := f'
  simp only at hag
  subst hag
  simp only [atomOf, Atom.mk.injEq] at h
  obtain ⟨hp, ha⟩ := h
  have hph : ph = ph' := hL.apart ph ph' hf.1 hf'.1
    (fun i => ((⟨ph, ag, rest⟩ : Fact).fillerAt i).tm)
    (fun i => ((⟨ph', ag, rest'⟩ : Fact).fillerAt i).tm) hp rfl ha
  subst hph
  have hrest : ∀ i, i + 1 < ph.places → rest.getD i .any = rest'.getD i .any := by
    intro i hi
    obtain ⟨t, ht, ho⟩ := hL.occurs ph hf.1 (i + 1) (Nat.succ_pos i) hi
    exact Filler.tm_injective (Tm.bind_eq_bind (List.map_inj_left.1 ha t ht) (i + 1) ho)
  have h1 : rest.length + 1 = ph.places := hf.2
  have h2 : rest'.length + 1 = ph.places := hf'.2
  have hlen : rest.length = rest'.length := by omega
  have : rest = rest' := by
    apply List.ext_getElem hlen
    intro i hi hi'
    have := hrest i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi'] at this
    simpa using this
  rw [this]

variable (L)

/-- The literal of an effect: "`H` has the agent atom of each fact of `E`, negated if the fact
follows 'no longer'."
Difference: none. -/
def effLit (e : Effect) : HLit := ⟨e.noLonger, e.fact.agent, L.atomOf e.fact⟩

/-- The literal of a condition: "`B` has the agent atom of each fact of `K`, negated if the fact
follows 'not'."
Difference: none. -/
def condLit (k : Condition) : BLit := ⟨k.neg, k.fact.agent, L.atomOf k.fact⟩

/-- A head literal is of the agent atom of a fact. -/
def IsEffLit (l : HLit) : Prop := ∃ e : Effect, L.IsFact e.fact ∧ L.effLit e = l

/-- A body literal is of the agent atom of a fact. -/
def IsCondLit (l : BLit) : Prop := ∃ k : Condition, L.IsFact k.fact ∧ L.condLit k = l

open Classical in
/-- "`E` has the fact of each `x:s ∈ H` and, for each `¬x:s ∈ H`, 'no longer' followed by the
fact of `x:s`."
Difference: representation.  Decision 107. -/
noncomputable def effOf (l : HLit) : Effect :=
  if h : L.IsEffLit l then Classical.choose h else ⟨false, ⟨⟨[]⟩, "", []⟩⟩

open Classical in
/-- "`K` has the fact of each `x:s ∈ B` and, for each `¬x:s ∈ B`, 'not' followed by the fact of
`x:s`."
Difference: representation.  Decision 107. -/
noncomputable def condOf (l : BLit) : Condition :=
  if h : L.IsCondLit l then Classical.choose h else ⟨false, ⟨⟨[]⟩, "", []⟩⟩

variable {L}

theorem effLit_inj (hL : L.Wf) {e e' : Effect} (he : L.IsFact e.fact) (he' : L.IsFact e'.fact)
    (h : L.effLit e = L.effLit e') : e = e' := by
  obtain ⟨n, f⟩ := e
  obtain ⟨n', f'⟩ := e'
  simp only [effLit, Lit.mk.injEq] at h
  obtain ⟨hn, hag, hat⟩ := h
  rw [hn]
  congr 1
  exact atomOf_inj hL he he' hag hat

theorem condLit_inj (hL : L.Wf) {k k' : Condition} (hk : L.IsFact k.fact)
    (hk' : L.IsFact k'.fact) (h : L.condLit k = L.condLit k') : k = k' := by
  obtain ⟨n, f⟩ := k
  obtain ⟨n', f'⟩ := k'
  simp only [condLit, Lit.mk.injEq] at h
  obtain ⟨hn, hag, hat⟩ := h
  rw [hn]
  congr 1
  exact atomOf_inj hL hk hk' hag hat

theorem effOf_effLit (hL : L.Wf) {e : Effect} (he : L.IsFact e.fact) :
    L.effOf (L.effLit e) = e := by
  have h : L.IsEffLit (L.effLit e) := ⟨e, he, rfl⟩
  simp only [effOf, h, dite_true]
  exact effLit_inj hL (Classical.choose_spec h).1 he (Classical.choose_spec h).2

theorem effLit_effOf {l : HLit} (h : L.IsEffLit l) : L.effLit (L.effOf l) = l := by
  simp only [effOf, h, dite_true]
  exact (Classical.choose_spec h).2

theorem condOf_condLit (hL : L.Wf) {k : Condition} (hk : L.IsFact k.fact) :
    L.condOf (L.condLit k) = k := by
  have h : L.IsCondLit (L.condLit k) := ⟨k, hk, rfl⟩
  simp only [condOf, h, dite_true]
  exact condLit_inj hL (Classical.choose_spec h).1 hk (Classical.choose_spec h).2

theorem condLit_condOf {l : BLit} (h : L.IsCondLit l) : L.condLit (L.condOf l) = l := by
  simp only [condOf, h, dite_true]
  exact (Classical.choose_spec h).2

/-! ## Definition (Implication of an act, act of an implication) -/

variable (L)

/-- "The implication of the parametric act '`N`: `P` may jointly `E`, provided `K`.' is `H ← B` guarded
by `P`, named `N`."  "Two variables over agents of an implication are possibly one if and only if their
names are possibly one."
Difference: representation.  Decision 107. -/
def impOf (A : ActBody TS) : Imp TS where
  head := A.effects.map L.effLit
  body := A.conditions.map L.condLit
  guards := A.guards
  ty := A.ty
  one := A.one

/-- "Let `H ← B` guarded by `Q` be an implication named `N`.  The parametric act of the
implication is `N: Q may jointly E, provided K.`"
Difference: representation.  Decision 107. -/
noncomputable def actOf (C : Imp TS) : ActBody TS where
  guards := C.guards
  effects := C.head.map L.effOf
  conditions := C.body.map L.condOf
  ty := C.ty
  one := C.one

/-- The effects and the conditions of the act are of facts of the vocabulary. -/
def ActOver (A : ActBody TS) : Prop :=
  (∀ e ∈ A.effects, L.IsFact e.fact) ∧ ∀ k ∈ A.conditions, L.IsFact k.fact

/-- "Each atom of" the implication "is the agent atom of a fact".
Difference: none. -/
def ImpOver (C : Imp TS) : Prop := (∀ l ∈ C.head, L.IsEffLit l) ∧ ∀ l ∈ C.body, L.IsCondLit l

variable {L}

theorem map_map_id {α β : Type} {f : α → β} {g : β → α} {l : List α} (h : ∀ a ∈ l, g (f a) = a) :
    (l.map f).map g = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left h

/-- "The act of the implication of an act `a` is `a`." -/
theorem actOf_impOf (hL : L.Wf) {A : ActBody TS} (hA : L.ActOver A) : L.actOf (L.impOf A) = A := by
  obtain ⟨g, E, K, ty, o⟩ := A
  simp only [actOf, impOf, ActBody.mk.injEq, true_and, and_true]
  exact ⟨map_map_id (fun e he => effOf_effLit hL (hA.1 e he)),
    map_map_id (fun k hk => condOf_condLit hL (hA.2 k hk))⟩

/-- "The implication of the act of an implication `C` is `C`." -/
theorem impOf_actOf {C : Imp TS} (hC : L.ImpOver C) : L.impOf (L.actOf C) = C := by
  obtain ⟨H, B, g, ty, o⟩ := C
  simp only [actOf, impOf, Imp.mk.injEq, and_true]
  exact ⟨map_map_id (fun l hl => effLit_effOf (hC.1 l hl)),
    map_map_id (fun l hl => condLit_condOf (hC.2 l hl))⟩

theorem impOver_impOf {A : ActBody TS} (hA : L.ActOver A) : L.ImpOver (L.impOf A) := by
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
    exact ⟨e, hA.1 e he, rfl⟩
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact ⟨k, hA.2 k hk, rfl⟩

/-! ## Definition (The two maps) -/

variable (L)

/-- "For a contract `T` in the grassroots language, `λ(T)` is the well-formed contract with the
declarations of the predicates of the vocabulary of `T` and with the implications of the acts of the
full text of `T` as its implications.  For an act `a` whose origin is a contract `T″` and an act `a″`,
the origin of the implication of `a` is the name of `T″` and the implication of `a″`.  If `T` is a
subcontract of `T′`, then `λ(T)` is a subcontract of `λ(T′)`."  Here `λ` is of the full text of `T`,
with the canonical text of `T`, `text`.
Difference: representation, reading.  Decisions 46, 48, 108. -/
def lam (text : String) (F : FullText TS) : Contract TS where
  name := F.name
  text := text
  decls := L.decls
  imps := F.acts.map fun a => ⟨a.act.name, L.impOf a.act.body, a.originContract, a.originAct.name,
    L.impOf a.originAct.body⟩
  supers := F.subOf

/-- "For a well-formed contract `G` and a vocabulary in which each atom of `G` is the agent atom
of a fact, `ε(G)` is the set of the parametric acts of its implications.  For an implication `C` whose
origin is the name of a contract `T″` and an implication `C″`, the origin of the parametric act of `C` is
`T″` and the parametric act of `C″`.  If `G` is a subcontract of `G′`, then `ε(G)` is a subcontract of
`ε(G′)`."
Difference: representation, reading.  Decisions 46, 48, 108. -/
noncomputable def eps (G : Contract TS) : FullText TS where
  name := G.name
  acts := G.imps.map fun n => ⟨⟨n.name, L.actOf n.imp⟩, n.originContract,
    ⟨n.originName, L.actOf n.originImp⟩⟩
  subOf := G.supers

/-- The acts of the full text, and the acts of their origins, are of facts of the vocabulary. -/
def FullOver (F : FullText TS) : Prop := 
  ∀ a ∈ F.acts, L.ActOver a.act.body ∧ L.ActOver a.originAct.body

/-- "A vocabulary in which each atom of `G` is the agent atom of a fact."
Difference: none. -/
def ContractOver (G : Contract TS) : Prop :=
  ∀ n ∈ G.imps, L.ImpOver n.imp ∧ L.ImpOver n.originImp

variable {L}

/-! ## Proposition (A contract and its implications) -/

/-- Proposition (A contract and its implications), first part.  "`ε(λ(T))` is the full text of
`T` for every contract `T` in the grassroots language."
Difference: reading.  Decisions 46, 48.
Implies: By decision 48, `F` is the full text of `T`, and `L.lam text F` is `λ(T)` with the
canonical text of `T`.  `L.FullOver F` holds of a full text: its acts, and the acts of their
origins, are of facts of its vocabulary.  `L.Wf` is what Definition (Atoms of a vocabulary) has of
the atoms.  By decision 46 the additions of an act are not in Lean: `F` has what `ε(λ(T))` has. -/
theorem eps_lam (hL : L.Wf) (text : String) {F : FullText TS} (hF : L.FullOver F) :
    L.eps (L.lam text F) = F := by
  obtain ⟨name, acts, subOf⟩ := F
  simp only [eps, lam, FullText.mk.injEq, true_and, and_true]
  apply map_map_id
  intro a ha
  obtain ⟨h1, h2⟩ := hF a ha
  rw [actOf_impOf hL h1, actOf_impOf hL h2]

/-- Proposition (A contract and its implications), second part.  "`λ(ε(G)) = G` for every
well-formed contract `G` that declares the predicates of the vocabulary and no other."
Difference: widening, reading.  Decision 49.
Implies: `G.decls = L.decls` is that `G` declares the predicates of the vocabulary and no other,
by decision 49.  `L.ContractOver G` is that each atom of `G` is the agent atom of a fact, which
`ε(G)` assumes.  The Lean statement does not assume that `G` is well-formed. -/
theorem lam_eps {G : Contract TS} (hG : L.ContractOver G) (hd : G.decls = L.decls) :
    L.lam G.text (L.eps G) = G := by
  obtain ⟨name, text, decls, imps, supers⟩ := G
  simp only at hd
  simp only [eps, lam, Contract.mk.injEq, true_and, and_true]
  refine ⟨hd.symm, ?_⟩
  apply map_map_id
  intro n hn
  obtain ⟨h1, h2⟩ := hG n hn
  rw [impOf_actOf h1, impOf_actOf h2]

/-- Proposition (A contract and its implications), third part.  "Hence `T` and `T′` with the same
vocabulary are equivalent if and only if `λ(T) = λ(T′)`."  "Two contracts in the grassroots
language are equivalent if they have the same full text."
Difference: reading.  Decisions 48, 108.
Implies: By decision 48, `F` and `F'` are the full texts of `T` and `T′`, with the one vocabulary
`L`, and `T` and `T′` are equivalent if `F = F'`.  By decision 108 the Lean statement takes `λ` of
both with one canonical text. -/
theorem equivalent_iff (hL : L.Wf) (text : String) {F F' : FullText TS} (hF : L.FullOver F)
    (hF' : L.FullOver F') : F = F' ↔ L.lam text F = L.lam text F' := by
  constructor
  · intro h
    rw [h]
  · intro h
    rw [← eps_lam hL text hF, ← eps_lam hL text hF', h]

/-! ## Observation (The set of the contracts) -/

/-- A contract in the grassroots language: its vocabulary, its canonical text and its full text. -/
structure Text (TS : TypeSystem) where
  lex : Lexicon TS
  text : String
  full : FullText TS

/-- `λ(T)`.  "Let each `λ(T)` have the canonical text of `T`". -/
def Text.lam (T : Text TS) : Contract TS := T.lex.lam T.text T.full

/-- Observation (The set of the contracts).  "The contracts `λ(T)`, one for each canonical text, are a set
`𝒢` of Definition (Set of contracts)."
Difference: reading.  Decision 141.
Implies: `𝒯` is the contracts `T`, one for each canonical text, by `hone`.  `hwf` is "We consider
contracts `T` for which `λ(T)` is a well-formed contract"; S3 is in it, by decision 8.  `hsub` is that
`𝒯` has each contract that one of its contracts is a subcontract of, and that what this one is a
subcontract of, `T` is.  `hirr` is that no contract is a subcontract of itself, by decision 8. -/
theorem set_of_contracts (𝒯 : Set (Text TS))
    (hone : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T.text = T'.text → T = T')
    (hwf : ∀ T ∈ 𝒯, T.lam.WellFormed (Text.lam '' 𝒯))
    (hsub : ∀ T ∈ 𝒯, ∀ S ∈ T.full.subOf, ∃ T' ∈ 𝒯, T'.text = S ∧
      ∀ S' ∈ T'.full.subOf, S' ∈ T.full.subOf)
    (hirr : ∀ T ∈ 𝒯, T.text ∉ T.full.subOf) :
    ContractSet.WellFormed (Text.lam '' 𝒯) where
  wf := by rintro _ ⟨T, hT, rfl⟩; exact hwf T hT
  s1 := by
    rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ h
    rw [hone T hT T' hT' h]
  s2 := by
    rintro _ ⟨T, hT, rfl⟩ S hS
    obtain ⟨T', hT', h1, h2⟩ := hsub T hT S hS
    exact ⟨_, ⟨T', hT', rfl⟩, h1, h2⟩
  irrefl := by rintro _ ⟨T, hT, rfl⟩; exact hirr T hT

end Lexicon

end Grassroots.Calculus
