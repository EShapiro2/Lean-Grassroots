/-
Grassroots Contracts Calculus, Section 2.3 (Realising the Grassroots Language): Definition (Atoms of a
vocabulary), Definition (Implication of an act, act of an implication), Definition (The two maps),
Proposition (A contract and its implications), Observation (The set of the contracts).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit c7c4ab46, sections/01b2-realising.tex.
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
def undertakePhrase : Phrase := ⟨[.inr 0, .inl "has", .inl "undertaken", .inr 1]⟩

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
"In the pragma 'Vocabulary' of `T` each phrase, with first place `x`, has an atom `φ(x, t₁, …, tₖ)`, whose
variables are the places of the phrase."  The atom is written `x:φ(t₁, …, tₖ)`: `pred` is `φ`, `args` is `t₁, …, tₖ`, and the leaf `i` is the place `i`
of the phrase, with place 0 the first.  "A phrase of a contract that `T` is a subcontract of has the atom
that it has there": these are `superPhrases`.
"A vocabulary has the atoms of its phrases and the origins of its predicates."
Difference: representation, reading.  Decision 47. -/
structure Lexicon (TS : TypeSystem) where
  vocab : Vocabulary TS
  superPhrases : Phrase → Prop
  pred : Phrase → Pred
  args : Phrase → List (Tm ℕ)
  /-- "The origin of `φ` is `T` if no contract that `T` inherits from declares a predicate named `φ`, and
  otherwise its origin there." -/
  origin : Pred → String

/-- The filler of each place of a fact. -/
def Fact.fillerAt (f : Fact) : ℕ → Filler
  | 0 => .name f.agent
  | i + 1 => f.rest.getD i .any

namespace Lexicon
variable (L : Lexicon TS)

/-- A phrase that the contract may have: of its vocabulary, of the vocabulary of a contract that
it is a subcontract of, or `x has undertaken c`. -/
def Has (ph : Phrase) : Prop := ph ∈ L.vocab.phrases ∨ L.superPhrases ph ∨ ph = undertakePhrase

/-- The atom of the phrase `ph` is an instance of the atom of `ph'`. -/
def Inst (ph ph' : Phrase) : Prop :=
  L.pred ph = L.pred ph' ∧ ∃ σ : ℕ → Tm ℕ, σ 0 = Tm.leaf 0 ∧ (L.args ph').map (Tm.bind σ) = L.args ph

/-- The atom `x:s` is an instance of the atom of the phrase `ph`. -/
def AtomInst (x : Var) (s : Atom (Tm (Option Var))) (ph : Phrase) : Prop :=
  L.pred ph = s.pred ∧
    ∃ σ : ℕ → Tm (Option Var), σ 0 = Tm.leaf (some x) ∧ (L.args ph).map (Tm.bind σ) = s.args

/-- "The phrase of an atom `s` is the one whose atom has `s` as an instance and is an instance of each other
such atom."  There is one, and only one, by `exists_phrase`.
Difference: none. -/
def IsPhraseOf (x : Var) (s : Atom (Tm (Option Var))) (ph : Phrase) : Prop :=
  L.Has ph ∧ L.AtomInst x s ph ∧ ∀ ph', L.Has ph' → L.AtomInst x s ph' → ph' ≠ ph → L.Inst ph ph'

/-- What Definition (Atoms of a vocabulary) has of the atoms.  "Of the atoms of two phrases with a common
instance, exactly one is an instance of the other": this is `nested`.
Difference: representation.  Decisions 47, 186. -/
structure Wf : Prop where
  /-- "Whose variables are the places of the phrase." -/
  places : ∀ ph, L.Has ph → ∀ t ∈ L.args ph, ∀ i, t.Occurs i → i < ph.places
  occurs : ∀ ph, L.Has ph → ∀ i, 0 < i → i < ph.places → ∃ t ∈ L.args ph, t.Occurs i
  /-- "Of the atoms of two phrases with a common instance, exactly one is an instance of the other." -/
  nested : ∀ ph ph', L.Has ph → L.Has ph' → ph ≠ ph' → ∀ σ σ' : ℕ → Tm (Option Var),
    L.pred ph = L.pred ph' → σ 0 = σ' 0 →
    (L.args ph).map (Tm.bind σ) = (L.args ph').map (Tm.bind σ') →
      (L.Inst ph ph' ∧ ¬ L.Inst ph' ph) ∨ (L.Inst ph' ph ∧ ¬ L.Inst ph ph')
  /-- "The last place of a functional phrase and the number of a counted phrase is `tₖ`." -/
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

/-- "The vocabulary of `T` declares the predicate `φ` of each of its atoms `φ(x, t₁, …, tₖ)` other than
`undertake(x, c)`, with the types of `t₁, …, tₖ`.  The predicate is computable or derived if its phrases
are so declared, and otherwise primitive, and it is reflexive, persistent, functional or counted if they
are."  A predicate of several phrases has a declaration for each, all equal if its phrases are declared alike.
Difference: widening, reading.  Decisions 110, 186. -/
def decls : List (Decl TS) :=
  L.vocab.phrases.map fun ph =>
    { pred := L.pred ph
      computable := L.vocab.computable ph
      reflexive := L.vocab.reflexive ph
      persistent := L.vocab.persistent ph
      functional := L.vocab.functional ph
      origin := L.origin (L.pred ph)
      counted := L.vocab.counted ph
      clause := (L.vocab.derived ph).map (L.clauseOf ph) }

/-- A fact of the vocabulary.  "The phrase of each fact of `T` is that of its agent atom."
Difference: none. -/
def IsFact (f : Fact) : Prop := f.Full ∧ L.IsPhraseOf f.agent (L.atomOf f) f.phrase

variable {L}

theorem Inst.trans {a b c : Phrase} (h : L.Inst a b) (h' : L.Inst b c) : L.Inst a c := by
  obtain ⟨hp, σ, h0, hσ⟩ := h
  obtain ⟨hp', τ, h0', hτ⟩ := h'
  refine ⟨hp.trans hp', fun i => Tm.bind σ (τ i), by simp only [h0', Tm.bind_leaf, h0], ?_⟩
  rw [← hσ, ← hτ, List.map_map]
  exact List.map_congr_left fun t _ => (Tm.bind_bind τ σ t).symm

/-- An atom has at most one phrase. -/
theorem IsPhraseOf.unique (hL : L.Wf) {x : Var} {s : Atom (Tm (Option Var))} {ph ph' : Phrase}
    (h : L.IsPhraseOf x s ph) (h' : L.IsPhraseOf x s ph') : ph = ph' := by
  by_contra hne
  obtain ⟨p, σ, h0, hσ⟩ := h.2.1
  obtain ⟨p', σ', h0', hσ'⟩ := h'.2.1
  have a := h.2.2 ph' h'.1 h'.2.1 (Ne.symm hne)
  have b := h'.2.2 ph h.1 h.2.1 hne
  rcases hL.nested ph ph' h.1 h'.1 hne σ σ' (p.trans p'.symm) (h0.trans h0'.symm) (hσ.trans hσ'.symm) with
    h | h
  · exact h.2 b
  · exact h.2 a

/-- "Each atom has one phrase": in a vocabulary of finitely many phrases, an atom that is an instance of the
atom of a phrase has a phrase, and only one. -/
theorem exists_phrase (hL : L.Wf) (hfin : {ph | L.Has ph}.Finite) {x : Var} {s : Atom (Tm (Option Var))}
    (h : ∃ ph, L.Has ph ∧ L.AtomInst x s ph) : ∃! ph, L.IsPhraseOf x s ph := by
  have key : ∀ S : Set Phrase, S.Finite → (∀ ph ∈ S, L.Has ph ∧ L.AtomInst x s ph) → S.Nonempty →
      ∃ m ∈ S, ∀ ph ∈ S, ph ≠ m → L.Inst m ph := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => intro _ h; exact absurd h Set.not_nonempty_empty
    | @insert a S ha _ ih =>
      intro hg _
      rcases S.eq_empty_or_nonempty with rfl | hne
      · refine ⟨a, Set.mem_insert _ _, fun ph hph hn => ?_⟩
        rcases hph with rfl | hph
        · exact absurd rfl hn
        · exact absurd hph (Set.notMem_empty _)
      · obtain ⟨m, hm, hmin⟩ := ih (fun ph hph => hg ph (Set.mem_insert_of_mem _ hph)) hne
        obtain ⟨hA, pA, σ, h0, hσ⟩ := hg a (Set.mem_insert _ _)
        obtain ⟨hM, pM, σ', h0', hσ'⟩ := hg m (Set.mem_insert_of_mem _ hm)
        have hne' : a ≠ m := fun e => ha (e ▸ hm)
        rcases hL.nested a m hA hM hne' σ σ' (pA.trans pM.symm) (h0.trans h0'.symm) (hσ.trans hσ'.symm) with
          h | h
        · refine ⟨a, Set.mem_insert _ _, fun ph hph hn => ?_⟩
          rcases hph with rfl | hph
          · exact absurd rfl hn
          · by_cases e : ph = m
            · rw [e]; exact h.1
            · exact h.1.trans (hmin ph hph e)
        · refine ⟨m, Set.mem_insert_of_mem _ hm, fun ph hph hn => ?_⟩
          rcases hph with rfl | hph
          · exact h.1
          · exact hmin ph hph hn
  obtain ⟨m, hm, hmin⟩ := key {ph | L.Has ph ∧ L.AtomInst x s ph}
    (hfin.subset fun _ h => h.1) (fun _ h => h) h
  exact ⟨m, ⟨hm.1, hm.2, fun ph h1 h2 hn => hmin ph ⟨h1, h2⟩ hn⟩, fun ph h => h.unique hL ⟨hm.1, hm.2,
    fun ph h1 h2 hn => hmin ph ⟨h1, h2⟩ hn⟩⟩

/-- "Each fact is read in one way, and each atom has one phrase": a fact is read from its agent atom. -/
theorem atomOf_inj (hL : L.Wf) {f f' : Fact} (hf : L.IsFact f) (hf' : L.IsFact f')
    (hag : f.agent = f'.agent) (h : L.atomOf f = L.atomOf f') : f = f' := by
  have hph : f.phrase = f'.phrase := hf.2.unique hL (by rw [hag, h]; exact hf'.2)
  have hF := hf.2.1
  obtain ⟨ph, ag, rest⟩ := f
  obtain ⟨ph', ag', rest'⟩ := f'
  simp only at hag hph hF
  subst hag hph
  simp only [atomOf, Atom.mk.injEq] at h
  obtain ⟨-, ha⟩ := h
  have hrest : ∀ i, i + 1 < ph.places → rest.getD i .any = rest'.getD i .any := by
    intro i hi
    obtain ⟨t, ht, ho⟩ := hL.occurs ph hF (i + 1) (Nat.succ_pos i) hi
    exact Filler.tm_injective (Tm.bind_eq_bind (List.map_inj_left.1 ha t ht) (i + 1) ho)
  have h1 : rest.length + 1 = ph.places := hf.1
  have h2 : rest'.length + 1 = ph.places := hf'.1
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

/-- "In an origin, `λ` carries the act to its implication, `ε` carries the implication to its parametric act,
and both keep the name": the implication of an act of a full text, with its origin.
Difference: none. -/
def impOfAct (a : OAct TS) : NamedImp TS :=
  ⟨a.act.name, L.impOf a.act.body, a.originContract, a.originAct.name, L.impOf a.originAct.body⟩

/-- The parametric act of an implication, with its origin. -/
noncomputable def actOfImp (n : NamedImp TS) : OAct TS :=
  ⟨⟨n.name, L.actOf n.imp⟩, n.originContract, ⟨n.originName, L.actOf n.originImp⟩⟩

/-- The act, and the act of its origin, are of facts of the vocabulary. -/
def OActOver (a : OAct TS) : Prop := L.ActOver a.act.body ∧ L.ActOver a.originAct.body

/-- "Each atom of" the implication and of its origin "is the agent atom of a fact". -/
def NamedOver (n : NamedImp TS) : Prop := L.ImpOver n.imp ∧ L.ImpOver n.originImp

variable {L}

theorem actOfImp_impOfAct (hL : L.Wf) {a : OAct TS} (h : L.OActOver a) :
    L.actOfImp (L.impOfAct a) = a := by
  simp only [actOfImp, impOfAct]
  rw [actOf_impOf hL h.1, actOf_impOf hL h.2]

theorem impOfAct_actOfImp {n : NamedImp TS} (h : L.NamedOver n) : L.impOfAct (L.actOfImp n) = n := by
  simp only [actOfImp, impOfAct]
  rw [impOf_actOf h.1, impOf_actOf h.2]

theorem namedOver_impOfAct {a : OAct TS} (h : L.OActOver a) : L.NamedOver (L.impOfAct a) :=
  ⟨impOver_impOf h.1, impOver_impOf h.2⟩

end Lexicon

/-- A well-formed contract with no canonical text: its name, its declarations, its implications, and the
contracts that it is a subcontract of.  "In a set of contracts, `λ(T)` also has the canonical text of `T`":
this is `Contract`. -/
inductive PlainContract (TS : TypeSystem) : Type
  | mk (name : String) (decls : List (Decl TS)) (imps : List (NamedImp TS))
      (supers : List (PlainContract TS))

/-- The vocabulary of a contract, and those of the contracts that it is a subcontract of, each with the atoms
of its phrases and the origins of its predicates.  "The vocabularies of `T` are its vocabulary and those of the
contracts that it is a subcontract of, and the facts of `T` are of them." -/
inductive Vocabularies (TS : TypeSystem) : Type
  | mk (lex : Lexicon TS) (subOf : List (Vocabularies TS))

namespace Vocabularies

mutual
/-- "For a contract `T` in the grassroots language, `λ(T)` is the well-formed contract with the name of `T`,
the declarations of the predicates of the vocabulary of `T`, and the implications of the acts of the full text
of `T`.  It is a subcontract of `λ(T′)` for each contract `T′` that `T` is a subcontract of."  "The full
text and the vocabularies of `T` determine `λ(T)`, so `λ` is also a map of a full text with vocabularies."
Difference: reading.  Decisions 46, 48, 180. -/
def lam : Vocabularies TS → FullText TS → PlainContract TS
  | .mk L Vs, .mk N acts Fs => .mk N L.decls (acts.map L.impOfAct) (lams Vs Fs)
def lams : List (Vocabularies TS) → List (FullText TS) → List (PlainContract TS)
  | V :: Vs, F :: Fs => lam V F :: lams Vs Fs
  | _, _ => []
end

mutual
/-- "For a well-formed contract `G` with vocabularies in which each atom of `G` is the agent atom of a fact,
`ε(G)` is the full text with the name of `G`, the parametric acts of its implications, and `ε(G′)` for each
contract `G′` that `G` is a subcontract of."
Difference: reading.  Decisions 46, 48, 180. -/
noncomputable def eps : Vocabularies TS → PlainContract TS → FullText TS
  | .mk L Vs, .mk N _ imps Gs => .mk N (imps.map L.actOfImp) (epss Vs Gs)
noncomputable def epss : List (Vocabularies TS) → List (PlainContract TS) → List (FullText TS)
  | V :: Vs, G :: Gs => eps V G :: epss Vs Gs
  | _, _ => []
end

mutual
/-- The vocabularies are those of the contract with this full text: the acts, and the acts of their origins,
are of facts of the vocabulary, and so for each contract that it is a subcontract of. -/
def Of : Vocabularies TS → FullText TS → Prop
  | .mk L Vs, .mk _ acts Fs => L.Wf ∧ (∀ a ∈ acts, L.OActOver a) ∧ Ofs Vs Fs
def Ofs : List (Vocabularies TS) → List (FullText TS) → Prop
  | [], [] => True
  | V :: Vs, F :: Fs => Of V F ∧ Ofs Vs Fs
  | _, _ => False
end

mutual
/-- Each atom of the contract is the agent atom of a fact of the vocabulary, the contract declares the
predicates of the vocabulary and no other, and so for each contract that it is a subcontract of. -/
def Declared : Vocabularies TS → PlainContract TS → Prop
  | .mk L Vs, .mk _ decls imps Gs => (∀ n ∈ imps, L.NamedOver n) ∧ decls = L.decls ∧ Declareds Vs Gs
def Declareds : List (Vocabularies TS) → List (PlainContract TS) → Prop
  | [], [] => True
  | V :: Vs, G :: Gs => Declared V G ∧ Declareds Vs Gs
  | _, _ => False
end

/-! ## Proposition (A contract and its implications) -/

mutual
/-- Proposition (A contract and its implications), first part.  "`ε(λ(T))` is the full text of
`T` for every contract `T` in the grassroots language."
Difference: reading.  Decisions 46, 48.
Implies: By decision 48, `F` is the full text of `T`, `V` its vocabularies, and `V.lam F` is `λ(T)`.
`V.Of F` holds of a full text: the acts, and the acts of their origins, are of facts of the vocabulary, which
has what Definition (Atoms of a vocabulary) has of the atoms, and so for each contract that `T` is a
subcontract of.  By decision 46 the additions of an act are not in Lean: `F` has what `ε(λ(T))` has. -/
theorem eps_lam : ∀ (V : Vocabularies TS) (F : FullText TS), V.Of F → V.eps (V.lam F) = F
  | .mk L Vs, .mk N acts Fs, h => by
    simp only [Of] at h
    simp only [lam, eps, FullText.mk.injEq, true_and]
    exact ⟨Lexicon.map_map_id fun a ha => Lexicon.actOfImp_impOfAct h.1 (h.2.1 a ha),
      epss_lams Vs Fs h.2.2⟩
theorem epss_lams : ∀ (Vs : List (Vocabularies TS)) (Fs : List (FullText TS)), Ofs Vs Fs →
    epss Vs (lams Vs Fs) = Fs
  | [], [], _ => by simp only [lams, epss]
  | V :: Vs, F :: Fs, h => by
    simp only [Ofs] at h
    simp only [lams, epss, eps_lam V F h.1, epss_lams Vs Fs h.2]
  | [], _ :: _, h => by simp only [Ofs] at h
  | _ :: _, [], h => by simp only [Ofs] at h
end

mutual
/-- Proposition (A contract and its implications), second part.  "`λ(ε(G)) = G` for every well-formed
contract `G` if `G` and each of its supercontracts declare the predicates of their vocabularies and no other."
Difference: widening, reading.  Decisions 49, 180.
Implies: `V.Declared G` is that `G` and each of its supercontracts declare the predicates of their
vocabularies and no other, by decision 49, and that each of their atoms is the agent atom of a fact, which
`ε(G)` assumes.  The Lean statement does not assume that `G` is well-formed. -/
theorem lam_eps : ∀ (V : Vocabularies TS) (G : PlainContract TS), V.Declared G → V.lam (V.eps G) = G
  | .mk L Vs, .mk N decls imps Gs, h => by
    simp only [Declared] at h
    simp only [lam, eps, PlainContract.mk.injEq, true_and]
    exact ⟨h.2.1.symm, Lexicon.map_map_id fun n hn => Lexicon.impOfAct_actOfImp (h.1 n hn),
      lams_epss Vs Gs h.2.2⟩
theorem lams_epss : ∀ (Vs : List (Vocabularies TS)) (Gs : List (PlainContract TS)), Declareds Vs Gs →
    lams Vs (epss Vs Gs) = Gs
  | [], [], _ => by simp only [lams, epss]
  | V :: Vs, G :: Gs, h => by
    simp only [Declareds] at h
    simp only [lams, epss, lam_eps V G h.1, lams_epss Vs Gs h.2]
  | [], _ :: _, h => by simp only [Declareds] at h
  | _ :: _, [], h => by simp only [Declareds] at h
end

/-- Proposition (A contract and its implications), third part.  "Hence `T` and `T′` with the same
vocabularies are equivalent if and only if `λ(T) = λ(T′)`."  "Two contracts in the grassroots
language are equivalent if they have the same full text."
Difference: reading.  Decisions 48, 180.
Implies: By decision 48, `F` and `F'` are the full texts of `T` and `T′`, and `T` and `T′` are equivalent if
`F = F'`.  `V` is the vocabularies of both. -/
theorem equivalent_iff (V : Vocabularies TS) {F F' : FullText TS} (hF : V.Of F) (hF' : V.Of F') :
    F = F' ↔ V.lam F = V.lam F' := by
  constructor
  · intro h
    rw [h]
  · intro h
    rw [← eps_lam V F hF, ← eps_lam V F' hF', h]

end Vocabularies

/-! ## Observation (The set of the contracts) -/

/-- A contract in the grassroots language, in a set of contracts: its vocabulary, its canonical text, its name,
the acts of its full text, and the canonical texts of the contracts that it is a subcontract of. -/
structure Text (TS : TypeSystem) where
  lex : Lexicon TS
  text : String
  name : String
  acts : List (OAct TS)
  subOf : List String

/-- "In a set of contracts, `λ(T)` also has the canonical text of `T`". -/
def Text.lam (T : Text TS) : Contract TS where
  name := T.name
  text := T.text
  decls := T.lex.decls
  imps := T.acts.map T.lex.impOfAct
  supers := T.subOf

/-- Observation (The set of the contracts).  "The contracts `λ(T)`, one for each canonical text, are a set
`𝒢` of Definition (Set of contracts)."
Difference: reading.  Decision 141.
Implies: `𝒯` is the contracts `T`, one for each canonical text, by `hone`.  `hwf` is the property
"`λ(T)` is a well-formed contract" of the contracts considered; S3 is in it, by decision 8.  `hsub` is that
`𝒯` has each contract that one of its contracts is a subcontract of, and that what this one is a
subcontract of, `T` is.  `hirr` is that no contract is a subcontract of itself, by decision 8. -/
theorem set_of_contracts (𝒯 : Set (Text TS))
    (hone : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T.text = T'.text → T = T')
    (hwf : ∀ T ∈ 𝒯, T.lam.WellFormed (Text.lam '' 𝒯))
    (hsub : ∀ T ∈ 𝒯, ∀ S ∈ T.subOf, ∃ T' ∈ 𝒯, T'.text = S ∧
      ∀ S' ∈ T'.subOf, S' ∈ T.subOf)
    (hirr : ∀ T ∈ 𝒯, T.text ∉ T.subOf) :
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

end Grassroots.Calculus
