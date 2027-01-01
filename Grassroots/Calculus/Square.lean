/-
Grassroots Contracts Calculus, Section 4.2: Definition (Operations of a contract) and Proposition (The
operations commute).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, branch revision, commit 64788e3b,
sections/01c2-english-operations.tex.
-/
import Grassroots.Calculus.Commute

namespace Grassroots.Calculus

variable {TS : TypeSystem} {ι : Type}

/-! ## The contract `λ(T)` and the operations of `T` -/

/-- The implication has as its origin an act of the contract and of the name of `k`. -/
def NamedImp.NamedAs (n : NamedImp TS) (k : Key) : Prop := n.originContract = k.1 ∧ n.originName = k.2.1

theorem NamedImp.NamedAs.named {n : NamedImp TS} {k k' : Key} (h : n.NamedAs k) (h' : n.NamedAs k') : k.Named k' :=
  ⟨h.1.symm.trans h'.1, h.2.symm.trans h'.2⟩

section
variable (Λ : Lang TS ι) (X : Texts TS ι) (T : ι)

/-- The implication `n` has the origin of the act `k` of the full text of `T`, in the phrases of `T`.
Difference: representation.  Decision 233. -/
structure HasOrigin (n : NamedImp TS) (k : Key) : Prop where
  named : n.NamedAs k
  dom : k ∈ X.dom T
  origin : Λ.view T n.originImp = (Λ.lex T).litParts (X.act T k).origin

/-- `n` is the implication of the act `k` of the full text of `T`, with its origin. -/
structure IsImp (k : Key) (n : NamedImp TS) : Prop where
  named : n.NamedAs k
  name : n.name = (X.act T k).name
  parts : n.imp.parts = (Λ.lex T).litParts (X.act T k).parts
  origin : n.originImp.parts = (Λ.lex T).litParts (X.act T k).origin
  ty : ∀ x ∈ n.imp.vars, n.imp.ty x = (X.act T k).ty x
  oty : ∀ x ∈ n.originImp.vars, n.originImp.ty x = (X.act T k).ty x
  one : (∀ v, v ∈ n.imp.one ↔ v ∈ (X.act T k).one) ∧ ∀ v, v ∈ n.originImp.one ↔ v ∈ (X.act T k).one

/-- `G` is `λ(T)`: it has the name and the canonical text of `T`, "the declarations of the predicates of the
vocabulary of `T`" and "the implications of the acts of the full text of `T`", and its supercontracts are
those that `T` is a subcontract of.  The head, the body and the guards of an implication are sets here.
Difference: representation.  Decisions 161, 178. -/
structure IsLam (G : Contract TS) : Prop where
  name : G.name = Λ.name T
  decls : G.decls = (Λ.lex T).decls
  text : G.text = Λ.text T
  supers : ∀ U, U ∈ G.supers ↔ ∃ K ∈ Λ.sub T, U = Λ.text K
  acts : ∀ k ∈ X.dom T, ∃ n ∈ G.imps, IsImp Λ X T k n
  imps : ∀ n ∈ G.imps, ∃ k ∈ X.dom T, IsImp Λ X T k n

/-- Item 1: the contracts `Ss` are included in `G`, one after the other. -/
inductive Includes (𝒢 : Set (Contract TS)) : Contract TS → List (Contract TS) → Contract TS → Prop
  | nil (G) : Includes 𝒢 G [] G
  | cons {G S G' Ss R} : Including 𝒢 G S G' → G'.text ∈ Λ.Own T → Includes 𝒢 G' Ss R →
      Includes 𝒢 G (S :: Ss) R

/-- The parts `q`, with the predicates of `T` and with the types of the names of the one act. -/
def OneAct (q : Key → Parts BLit BLit) (k : Key) (n : NamedImp TS) : Prop :=
  (∀ x ∈ n.imp.vars, n.imp.ty x = (X.act T k).ty x) ∧ Λ.view T n.imp = q k

/-- One operation Augmenting, of implications of one named act, each of an origin of `need`. -/
def AugStep (𝒢 : Set (Contract TS)) (need : Key → Prop) (q : Key → Parts BLit BLit)
    (G R : Contract TS) : Prop :=
  ∃ N c, Augmenting 𝒢 G N c R ∧ R.text ∈ Λ.Own T ∧
    ∀ n ∈ N, ∃ k, HasOrigin Λ X T n k ∧ need k ∧ OneAct Λ X T q k (c n)

/-- Each implication of an origin of `need` is augmented, one after the other, and has the parts `q`. -/
def AugEach (𝒢 : Set (Contract TS)) (need : Key → Prop) (q : Key → Parts BLit BLit)
    (G R : Contract TS) : Prop :=
  Relation.ReflTransGen (AugStep Λ X T 𝒢 need q) G R ∧
    ∀ n ∈ R.imps, ∀ k, HasOrigin Λ X T n k → need k → OneAct Λ X T q k n

/-- The parts of the implications of one origin of the contracts of `Gs`, together. -/
def together (Gs : Set (Contract TS)) (k : Key) : Parts BLit BLit :=
  Parts.all {p | ∃ G ∈ Gs, ∃ n ∈ G.imps, HasOrigin Λ X T n k ∧ p = Λ.view T n.imp}

/-- "The conditions, the agents and the effects of that act and of its citations", for each citation of the
act by `T`, in the phrases of `T`. -/
def citedParts (k : Key) : Set (Parts Effect Condition) :=
  {p | ∃ c ∈ Λ.cites T, Λ.Cited c k ∧ (p = c.adds.parts ∨
    (c.target ∈ Λ.sub T ∧ p = (X.act c.target k).parts) ∨
    (Λ.Inh T c.target ∧ p = X.tr T c.target k (X.act c.target k).parts))}

/-- `T` cites the act. -/
def Lang.Cites (k : Key) : Prop := ∃ c ∈ Λ.cites T, Λ.Cited c k

/-- An act of the full text of `T` that no `Tᵢ` has. -/
def Lang.NewAct (k : Key) : Prop := k ∈ X.dom T ∧ ∀ i ∈ Λ.parents T, k ∉ X.dom i

/-- Item 5: the implication of the parametric act `k` of `T`, or of an act that `T` cites and no `Tᵢ` has. -/
structure AddSpec (k : Key) (c : NamedImp TS) : Prop where
  new : Λ.NewAct X T k
  named : c.NamedAs k
  act : OneAct Λ X T (fun k => (Λ.lex T).litParts (Parts.all (citedParts Λ X T k ∪ Λ.fromOwn T k))) k c
  origin : (∃ a ∈ Λ.own T, k = Λ.key T a ∧
      Λ.view T c.originImp = (Λ.lex T).litParts a.body.parts ∧
      ∀ v, v ∈ c.originImp.one ↔ v ∈ a.body.one) ∨
    ∃ b ∈ Λ.cites T, Λ.Cited b k ∧ b.target ∈ Λ.sub T ∧
      Λ.view T c.originImp = (Λ.lex T).litParts (X.act b.target k).origin ∧
      ∀ v, v ∈ c.originImp.one ↔ v ∈ (X.act b.target k).one
  oty : ∀ x ∈ c.originImp.vars, c.originImp.ty x = (X.act T k).ty x

/-- The predicate `φ` occurs in an implication of `G` or in its origin. -/
def Contract.Uses (G : Contract TS) (φ : Pred) : Prop :=
  ∃ n ∈ G.imps, n.imp.HasPred φ ∨ n.originImp.HasPred φ

/-- Definition (Operations of a contract).  "Let `T` be a contract in the grassroots language that inherits from
`T₁, …, Tₖ`, `k ≥ 0`.  The operations of `T` are, in this order:"  `G i` is `λ(Tᵢ)`, `I i` is `Tᵢ` with the contracts `Ss i`
included, `H i` is `I i` lifted, `U` is the union, `V` is `U` with the acts that `T` cites augmented, and `R` is the result.  The canonical texts of the
contracts between are of no other contract.
Difference: representation.  Decision 161. -/
structure OperationsOf (𝒢 : Set (Contract TS)) (G : ι → Contract TS) (R : Contract TS) where
  Ss : ι → List ι
  I : ι → Contract TS
  H : ι → Contract TS
  U : Contract TS
  V : Contract TS
  new : ι → Pred → List (ℕ × TS.Ty)
  W : ι → NamedImp TS → Pred → List (ℕ × Var)
  /-- "the contracts that `Tᵢ` is a subcontract of and that `T` inherits from" -/
  mem : ∀ i ∈ Λ.parents T, ∀ S, S ∈ Ss i ↔ S ∈ Λ.sub i ∧ Λ.Inh T S
  including : ∀ i ∈ Λ.parents T, Includes Λ T 𝒢 (G i) ((Ss i).map G) (I i)
  lifting : ∀ i ∈ Λ.parents T, Lifting 𝒢 (I i) (new i) (W i) (H i) ∧ (H i).text ∈ Λ.Own T
  /-- "at the predicates of the phrases for which `T` has a phrase with new places.  The new arguments are
  these places".  Below, `T` has the phrase `s′` for `s`.  In the implication of an act of `Tᵢ`, or of a contract
  so included, the variables for the predicate of `s` are the names in the new places of `s′` in the act, in the
  phrases of `T`. -/
  places : ∀ i ∈ Λ.parents T, ∀ S, S = i ∨ S ∈ Ss i → ∀ k ∈ X.dom S, ∀ n ∈ (I i).imps, n.NamedAs k →
    Λ.view T n.imp = ((Λ.lex S).litParts (X.act S k).parts).map (Λ.rd T) (Λ.rd T) →
    ∀ f, (X.act S k).Facts f → ∀ φ, (I i).Uses φ →
      φ.own (Λ.Own T) (Λ.text T) = ((Λ.lex S).pred f.phrase).own (Λ.Own T) (Λ.text T) →
        new i φ = Λ.new T S f.phrase ∧ W i n φ = X.new T S k f.phrase
  /-- "Union of the results, if `k > 1`."  "If `k = 0`, they are applied to the declarations of the vocabulary of
  `T`, with no implication, and with the contracts that `T` is a subcontract of as its supercontracts." -/
  union : (Λ.parents T = [] ∧ U.imps = [] ∧ (∀ u, u ∈ U.supers ↔ ∃ K ∈ Λ.sub T, u = Λ.text K) ∧
      U.text ∈ Λ.Own T) ∨
    (∃ i, Λ.parents T = [i] ∧ U = H i) ∨
    (Λ.parents T ≠ [] ∧ Union 𝒢 {K | ∃ i ∈ Λ.parents T, K = H i} U ∧ U.text ∈ Λ.Own T)
  /-- "Augmenting each implication of the origin of an act that `T` cites, with the conditions, the agents
  and the effects of that act and of its citations." -/
  augmenting : AugEach Λ X T 𝒢 (Λ.Cites T) (fun k => Parts.all
    ({together Λ X T {U} k} ∪ (Λ.lex T).litParts '' citedParts Λ X T k)) U V
  /-- "Adding the implication of each parametric act of `T`, and of each other act that `T` cites,
  with the additions of its citations." -/
  adding : Relation.ReflTransGen (fun G R => ∃ k c, AddSpec Λ X T k c ∧ Adding 𝒢 G c R ∧ R.text ∈ Λ.Own T) V R
  added : ∀ k, Λ.NewAct X T k → ∃ n ∈ R.imps, HasOrigin Λ X T n k
  text : R.text = Λ.text T
  /-- "Each implication is named as its act in the full text of `T`." -/
  named : ∀ n ∈ R.imps, ∀ k, HasOrigin Λ X T n k → n.name = (X.act T k).name

/-- The result of the operations of `T`, where `R` is the last contract: "For every `k`, each result is
named as `T`, and the last has the declarations of the vocabulary of `T`, with the origins of its predicates."
Difference: none.  Decision 178. -/
def Lang.result (R : Contract TS) : Contract TS := { R with name := Λ.name T, decls := (Λ.lex T).decls }

/-- What the implications of the contracts between the operations have: the origin of an act of the full
text of `T`, with the types and the pairs. -/
structure Reads (k : Key) (n : NamedImp TS) (P O : Parts BLit BLit) : Prop where
  named : n.NamedAs k
  parts : Λ.view T n.imp = P
  origin : Λ.view T n.originImp = O
  ty : ∀ x ∈ n.imp.vars, n.imp.ty x = (X.act T k).ty x
  oty : ∀ x ∈ n.originImp.vars, n.originImp.ty x = (X.act T k).ty x
  one : ∀ v, v ∈ n.originImp.one ↔ v ∈ (X.act T k).one

end

variable {Λ : Lang TS ι} {X : Texts TS ι} {T : ι}

theorem HasOrigin.unique (hW : Λ.Wf X) {n : NamedImp TS} {k k' : Key} (h : HasOrigin Λ X T n k)
    (h' : HasOrigin Λ X T n k') : k = k' :=
  hW.one_origin T k h.dom k' h'.dom (h.named.named h'.named) (h.origin.symm.trans h'.origin)

theorem Reads.has {k : Key} {n : NamedImp TS} {P : Parts BLit BLit} (hk : k ∈ X.dom T)
    (h : Reads Λ X T k n P ((Λ.lex T).litParts (X.act T k).origin)) : HasOrigin Λ X T n k := ⟨h.named, hk, h.origin⟩

theorem HasOrigin.of_eq {n m : NamedImp TS} {k : Key} (h : HasOrigin Λ X T n k)
    (h1 : m.originContract = n.originContract) (h2 : m.originName = n.originName)
    (h3 : Λ.view T m.originImp = Λ.view T n.originImp) : HasOrigin Λ X T m k :=
  ⟨⟨h1.trans h.named.1, h2.trans h.named.2⟩, h.dom, h3.trans h.origin⟩

theorem Reads.own {k : Key} {n : NamedImp TS} {P O : Parts BLit BLit}
    (h : Reads Λ X T k n P O) {B : Set String} {T' : String} (hB : B ⊆ Λ.Own T) (hT : T' ∈ Λ.Own T) :
    Reads Λ X T k (n.own B T') P O where
  named := h.named
  parts := (Lang.view_own hB hT _).trans h.parts
  origin := (Lang.view_own hB hT _).trans h.origin
  ty x hx := h.ty x (by rwa [NamedImp.own, Lang.vars_own] at hx)
  oty x hx := h.oty x (by rwa [NamedImp.own, Lang.vars_own] at hx)
  one := h.one

/-! ## Item 1, Including -/

theorem Includes.reads {𝒢 : Set (Contract TS)} {G R : Contract TS} {Ss : List (Contract TS)}
    (h : Includes Λ T 𝒢 G Ss R) (hG : G.text ∈ Λ.Own T) (hS : ∀ S ∈ Ss, S.text ∈ Λ.Own T) :
    R.text ∈ Λ.Own T ∧ (∀ u, u ∈ R.supers ↔ u ∈ G.supers ∧ ∀ S ∈ Ss, u ≠ S.text) ∧
    (∀ n ∈ R.imps, ∃ K, (K = G ∨ K ∈ Ss) ∧ ∃ n₀ ∈ K.imps, ∀ k P O, Reads Λ X T k n₀ P O →
      Reads Λ X T k n P O) ∧
    ∀ n₀ ∈ G.imps, ∃ n ∈ R.imps, ∀ k P O, Reads Λ X T k n₀ P O → Reads Λ X T k n P O := by
  induction h with
  | nil G => exact ⟨hG, by simp, fun n hn => ⟨G, Or.inl rfl, n, hn, fun _ _ _ h => h⟩,
      fun n hn => ⟨n, hn, fun _ _ _ h => h⟩⟩
  | @cons G S G' Ss R h hG' _ ih =>
    have hSo := hS S List.mem_cons_self
    obtain ⟨h1, h2, h3, h4⟩ := ih hG' fun S hS' => hS S (List.mem_cons_of_mem _ hS')
    have hB : ({G.text, S.text} : Set String) ⊆ Λ.Own T := by
      rintro u (rfl | rfl)
      · exact hG
      · exact hSo
    refine ⟨h1, fun u => ?_, fun n hn => ?_, fun n₀ hn₀ => ?_⟩
    · rw [h2, h.supers]
      simp only [List.mem_cons, forall_eq_or_imp, and_assoc]
    · obtain ⟨K, hK, n₁, hn₁, e₁⟩ := h3 n hn
      rcases hK with rfl | hK
      · obtain ⟨K', hK', n₀, hn₀, rfl⟩ := (h.imps n₁).1 hn₁
        refine ⟨K', hK'.imp id fun e => by rw [e]; exact List.mem_cons_self, n₀, hn₀, fun k P O hr => ?_⟩
        exact e₁ _ _ _ (hr.own hB hG')
      · exact ⟨K, Or.inr (List.mem_cons_of_mem _ hK), n₁, hn₁, e₁⟩
    · obtain ⟨n, hn, e⟩ := h4 _ ((h.imps _).2 ⟨G, Or.inl rfl, n₀, hn₀, rfl⟩)
      exact ⟨n, hn, fun k P O hr => e _ _ _ (hr.own hB hG')⟩

/-! ## Item 2, Lifting -/

theorem forall₂_types {α β : Type} {γ : Type} {f g : β → γ} {r : α → β → Prop} {t : α → γ}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ (fun p q => r p q ∧ f q = t p) l₁ l₂)
    (h' : List.Forall₂ (fun p q => r p q ∧ g q = t p) l₁ l₂) : ∀ q ∈ l₂, f q = g q := by
  induction h with
  | nil => simp
  | cons h1 _ ih =>
    cases h' with
    | cons h2 h3 =>
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact h1.2.trans h2.2.symm
      · exact ih h3 q hq

theorem Lang.Wf.own_text (hW : Λ.Wf X) {S : ι} (hS : Λ.Inh T S) : Λ.text S ∈ Λ.Own T :=
  fun _ e => hW.text_inj _ _ e ▸ Or.inl hS

section
variable (hX : IsFullText Λ X) (hW : Λ.Wf X)
include hW

/-- "Let `S` be `Tᵢ` or a contract included in it.  By Definition (Atoms of a vocabulary), the implication of
an act of `S` in the phrases of `T` is the implication of the act lifted." -/
theorem lift_parts {S : ι} (hS : Λ.Inh T S) {k : Key} (hk : k ∈ X.dom S) {C C' : Imp TS}
    {q : Parts Effect Condition} (hq : ∀ f, q.Facts f → (X.act S k).Facts f)
    (hC : Λ.view T C = ((Λ.lex S).litParts q).map (Λ.rd T) (Λ.rd T))
    {new : Pred → List (ℕ × TS.Ty)} {W : Pred → List (ℕ × Var)} {B : Set String} {T' : String}
    (hB : B ⊆ Λ.Own T) (hT' : T' ∈ Λ.Own T) (hl : C.LiftedTo new W B T' C')
    (hp : ∀ f, (X.act S k).Facts f → ∀ φ, C.HasPred φ →
      φ.own (Λ.Own T) (Λ.text T) = ((Λ.lex S).pred f.phrase).own (Λ.Own T) (Λ.text T) →
        new φ = Λ.new T S f.phrase ∧ W φ = X.new T S k f.phrase)
    (hty : ∀ x ∈ C.vars, C.ty x = (X.act T k).ty x) :
    Λ.view T C' = (Λ.lex T).litParts (X.tr T S k q) ∧ ∀ x ∈ C'.vars, C'.ty x = (X.act T k).ty x := by
  obtain ⟨-, h2, h3, h4⟩ := hl
  have hCp : C'.parts = C.parts.map (liftLit W B T') (liftLit W B T') := by
    rw [h4]; exact mapLits_parts _ C
  -- one literal
  have lit : ∀ (l : BLit) (f : Fact) (n : Bool), (X.act S k).Facts f → C.HasPred l.atom.pred →
      Λ.rd T l = Λ.rd T ⟨n, f.agent, (Λ.lex S).atomOf f⟩ →
      Λ.rd T (liftLit W B T' l) = ⟨n, (X.fact T S k f).agent, (Λ.lex T).atomOf (X.fact T S k f)⟩ ∧
      new l.atom.pred = Λ.new T S f.phrase ∧ W l.atom.pred = X.new T S k f.phrase := by
    intro l f n hf hu e
    obtain ⟨a1, a2⟩ := hW.atom T S hS k hk f hf
    simp only [Lang.rd, ownLit, Lit.mk.injEq, Atom.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4⟩ := e
    obtain ⟨b1, b2⟩ := hp f hf _ hu e3
    refine ⟨?_, b1, b2⟩
    rw [a1, a2, hW.own_lex T (hW.facts S k hk f hf)]
    simp only [Lang.rd, ownLit, liftLit, Pred.own_own hB hT', e1, e2, e4, b2]
    simp only [Lexicon.atomOf] at e3 ⊢
    rw [e3]
  have hC1 : ∀ l ∈ C.head, ∃ e ∈ q.head, Λ.rd T ((Λ.lex S).effLit e) = Λ.rd T l := by
    intro l hl
    have : Λ.rd T l ∈ (Λ.view T C).head := ⟨l, hl, rfl⟩
    rw [hC] at this
    obtain ⟨_, ⟨e, he, rfl⟩, h⟩ := this
    exact ⟨e, he, h⟩
  have hC2 : ∀ l ∈ C.body, ∃ e ∈ q.body, Λ.rd T ((Λ.lex S).condLit e) = Λ.rd T l := by
    intro l hl
    have : Λ.rd T l ∈ (Λ.view T C).body := ⟨l, hl, rfl⟩
    rw [hC] at this
    obtain ⟨_, ⟨e, he, rfl⟩, h⟩ := this
    exact ⟨e, he, h⟩
  have hC3 : ∀ e ∈ q.head, ∃ l ∈ C.head, Λ.rd T l = Λ.rd T ((Λ.lex S).effLit e) := by
    intro e he
    have : Λ.rd T ((Λ.lex S).effLit e) ∈ (Λ.view T C).head := by rw [hC]; exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact this
  have hC4 : ∀ e ∈ q.body, ∃ l ∈ C.body, Λ.rd T l = Λ.rd T ((Λ.lex S).condLit e) := by
    intro e he
    have : Λ.rd T ((Λ.lex S).condLit e) ∈ (Λ.view T C).body := by rw [hC]; exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact this
  constructor
  · rw [Lang.view, hCp]
    have hg : C.parts.guards = q.guards := by
      have := congrArg Parts.guards hC
      exact this
    refine Parts.ext ?_ ?_ hg
    · ext x
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        obtain ⟨e, he, h⟩ := hC1 l hl
        exact ⟨_, ⟨e, he, rfl⟩, (lit l e.fact e.noLonger (hq _ (Or.inl ⟨e, he, rfl⟩))
          (Or.inl ⟨l, hl, rfl⟩) h.symm).1.symm⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        obtain ⟨l, hl, h⟩ := hC3 e he
        exact ⟨_, ⟨l, hl, rfl⟩, (lit l e.fact e.noLonger (hq _ (Or.inl ⟨e, he, rfl⟩))
          (Or.inl ⟨l, hl, rfl⟩) h).1⟩
    · ext x
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        obtain ⟨e, he, h⟩ := hC2 l hl
        exact ⟨_, ⟨e, he, rfl⟩, (lit l e.fact e.neg (hq _ (Or.inr ⟨e, he, rfl⟩))
          (Or.inr ⟨l, hl, rfl⟩) h.symm).1.symm⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        obtain ⟨l, hl, h⟩ := hC4 e he
        exact ⟨_, ⟨l, hl, rfl⟩, (lit l e.fact e.neg (hq _ (Or.inr ⟨e, he, rfl⟩))
          (Or.inr ⟨l, hl, rfl⟩) h).1⟩
  · intro x hx
    have old : x ∈ C.vars → C'.ty x = (X.act T k).ty x := fun h => (h3 x h).trans (hty x h)
    rw [Imp.vars_parts, hCp] at hx
    have hx' : x ∈ C.vars ∨ ∃ l, (l ∈ C.head ∨ l ∈ C.body) ∧ ∃ p ∈ W l.atom.pred, x = p.2 := by
      have one : ∀ l, (l ∈ C.head ∨ l ∈ C.body) → ((liftLit W B T' l).agent = x ∨
          ∃ t ∈ (liftLit W B T' l).atom.args, t.Occurs (some x)) →
          x ∈ C.vars ∨ ∃ l, (l ∈ C.head ∨ l ∈ C.body) ∧ ∃ p ∈ W l.atom.pred, x = p.2 := by
        rintro l hl (h | ⟨t, ht, ho⟩)
        · rw [Imp.vars_parts]; exact Or.inl (Or.inr ⟨l, hl, Or.inl h⟩)
        · rcases mem_insertAll_or (g := fun x => Tm.leaf (some x)) ht with ⟨p, hp, rfl⟩ | ht
          · exact Or.inr ⟨l, hl, p, hp, by simpa using Tm.occurs_leaf.1 ho⟩
          · rw [Imp.vars_parts]; exact Or.inl (Or.inr ⟨l, hl, Or.inr ⟨t, ht, ho⟩⟩)
      rcases hx with hx | ⟨_, ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩, h⟩
      · rw [Imp.vars_parts]; exact Or.inl (Or.inl hx)
      · exact one l (Or.inl hl) h
      · exact one l (Or.inr hl) h
    rcases hx' with h | ⟨l, hl, p, hpW, rfl⟩
    · exact old h
    have main : ∃ f, (X.act S k).Facts f ∧ new l.atom.pred = Λ.new T S f.phrase ∧
        W l.atom.pred = X.new T S k f.phrase := by
      rcases hl with hl | hl
      · obtain ⟨e, he, h⟩ := hC1 l hl
        exact ⟨e.fact, hq _ (Or.inl ⟨e, he, rfl⟩), (lit l e.fact e.noLonger
          (hq _ (Or.inl ⟨e, he, rfl⟩)) (Or.inl ⟨l, hl, rfl⟩) h.symm).2⟩
      · obtain ⟨e, he, h⟩ := hC2 l hl
        exact ⟨e.fact, hq _ (Or.inr ⟨e, he, rfl⟩), (lit l e.fact e.neg
          (hq _ (Or.inr ⟨e, he, rfl⟩)) (Or.inr ⟨l, hl, rfl⟩) h.symm).2⟩
    obtain ⟨f, hf, b1, b2⟩ := main
    have h5 := hW.names T S hS k hk f hf
    have h6 := h2 l.atom.pred
    rw [b1, b2] at h6
    rw [b2] at hpW
    exact forall₂_types h6 h5 p hpW

include hX

/-- An implication of `λ(S)`, in `T`. -/
theorem IsImp.reads {S : ι} (hS : Λ.Inh T S) {k : Key} (hk : k ∈ X.dom S) {n : NamedImp TS}
    (h : IsImp Λ X S k n) : Reads Λ X T k n
      (((Λ.lex S).litParts (X.act S k).parts).map (Λ.rd T) (Λ.rd T))
      (((Λ.lex S).litParts (X.act S k).origin).map (Λ.rd T) (Λ.rd T)) where
  named := h.named
  parts := by rw [Lang.view, h.parts]
  origin := by rw [Lang.view, h.origin]
  ty x hx := by
    rw [h.ty x hx, hX.ty_keep T S hS k hk x (Or.inl _)]
    rwa [Imp.vars_parts, h.parts] at hx
  oty x hx := by
    rw [h.oty x hx, hX.ty_keep T S hS k hk x (Or.inr _)]
    rwa [Imp.vars_parts, h.origin] at hx
  one v := by rw [h.one.2, (origin_inh hX hW hS hk).2]

variable {𝒢 : Set (Contract TS)} {G : ι → Contract TS} {R : Contract TS}

/-- After the second operation: each implication of `H i` is that of an act of `S`, one of `Tᵢ` and the
contracts included, in the phrases of `T`. -/
theorem lifted_reads (hG : ∀ S, Λ.Inh T S → IsLam Λ X S (G S)) (D : OperationsOf Λ X T 𝒢 G R) {i : ι}
    (hi : i ∈ Λ.parents T) :
    (∀ u, u ∈ (D.H i).supers ↔ (∃ K ∈ Λ.sub i, u = Λ.text K) ∧ ∀ S ∈ D.Ss i, u ≠ Λ.text S) ∧
    (∀ n ∈ (D.H i).imps, ∃ S, (S = i ∨ S ∈ D.Ss i) ∧ Λ.Inh T S ∧ ∃ k ∈ X.dom S,
      Reads Λ X T k n ((Λ.lex T).litParts (X.tr T S k (X.act S k).parts))
        ((Λ.lex T).litParts (X.act T k).origin)) ∧
    ∀ k ∈ X.dom i, ∃ n ∈ (D.H i).imps,
      Reads Λ X T k n ((Λ.lex T).litParts (X.tr T i k (X.act i k).parts))
        ((Λ.lex T).litParts (X.act T k).origin) := by
  have hTi : Λ.Inh T i := .single hi
  have hin : ∀ S, (S = i ∨ S ∈ D.Ss i) → Λ.Inh T S := by
    rintro S (rfl | hS)
    · exact hTi
    · exact ((D.mem i hi S).1 hS).2
  obtain ⟨h1, h2, h3, h4⟩ := (D.including i hi).reads (X := X)
    ((hG i hTi).text ▸ hW.own_text hTi) (by
      intro K hK
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hK
      exact (hG S (hin S (Or.inr hS))).text ▸ hW.own_text (hin S (Or.inr hS)))
  obtain ⟨hL, hLt⟩ := D.lifting i hi
  have lift : ∀ S, (S = i ∨ S ∈ D.Ss i) → ∀ k ∈ X.dom S, ∀ n ∈ (D.I i).imps, ∀ n',
      n.LiftedTo (D.new i) (D.W i) {(D.I i).text} (D.H i).text n' →
      Reads Λ X T k n
        (((Λ.lex S).litParts (X.act S k).parts).map (Λ.rd T) (Λ.rd T))
        (((Λ.lex S).litParts (X.act S k).origin).map (Λ.rd T) (Λ.rd T)) →
      Reads Λ X T k n' ((Λ.lex T).litParts (X.tr T S k (X.act S k).parts))
        ((Λ.lex T).litParts (X.act T k).origin) := by
    rintro S hS k hk n hn n' ⟨l1, l2, l3, l4, l5⟩ hr
    have hB : ({(D.I i).text} : Set String) ⊆ Λ.Own T := by rintro _ rfl; exact h1
    have a := lift_parts hW (hin S hS) hk (q := (X.act S k).parts) (fun f hf => Or.inl hf) hr.parts hB hLt
      l4 (fun f hf φ hφ e => D.places i hi S hS k hk n hn hr.named hr.parts f hf φ ⟨n, hn, Or.inl hφ⟩ e) hr.ty
    have b := lift_parts hW (hin S hS) hk (q := (X.act S k).origin) (fun f hf => Or.inr hf) hr.origin hB
      hLt l5 (fun f hf φ hφ e => D.places i hi S hS k hk n hn hr.named hr.parts f hf φ ⟨n, hn, Or.inr hφ⟩ e) hr.oty
    refine ⟨?_, a.1, ?_, a.2, b.2, ?_⟩
    · exact ⟨l2.trans hr.named.1, l3.trans hr.named.2⟩
    · rw [b.1, (origin_inh hX hW (hin S hS) hk).1]
    · intro v
      rw [← hr.one, l5.2.2.2]
      rfl
  refine ⟨fun u => ?_, fun n' hn' => ?_, fun k hk => ?_⟩
  · rw [hL.supers, h2, (hG i hTi).supers]
    refine and_congr_right fun _ => ?_
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun S hS => by rw [(hG S (hin S (Or.inr hS))).text]
  · obtain ⟨n, hn, hl⟩ := hL.imps.2 n' hn'
    obtain ⟨K, hK, n₀, hn₀, e⟩ := h3 n hn
    obtain ⟨S, hS, rfl⟩ : ∃ S, (S = i ∨ S ∈ D.Ss i) ∧ K = G S := by
      rcases hK with rfl | hK
      · exact ⟨i, Or.inl rfl, rfl⟩
      · obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hK
        exact ⟨S, Or.inr hS, rfl⟩
    obtain ⟨k, hk, hk'⟩ := (hG S (hin S hS)).imps n₀ hn₀
    exact ⟨S, hS, hin S hS, k, hk, lift S hS k hk n hn n' hl (e _ _ _ (hk'.reads hX hW (hin S hS) hk))⟩
  · obtain ⟨n₀, hn₀, hk'⟩ := (hG i hTi).acts k hk
    obtain ⟨n, hn, e⟩ := h4 n₀ hn₀
    obtain ⟨n', hn', hl⟩ := hL.imps.1 n hn
    exact ⟨n', hn', lift i (Or.inl rfl) k hk n hn n' hl (e _ _ _ (hk'.reads hX hW hTi hk))⟩

/-! ## Augmenting, several times -/

omit hX hW in
theorem OneAct.reads {q : Key → Parts BLit BLit} {G R : Contract TS} {N : Set (NamedImp TS)}
    {c : NamedImp TS → NamedImp TS} {n₁ : NamedImp TS} (hn : n₁ ∈ N) {k : Key}
    (hc : OneAct Λ X T q k (c n₁)) (h : Augmenting 𝒢 G N c R) (hGt : G.text ∈ Λ.Own T) (hRt : R.text ∈ Λ.Own T)
    {P O : Parts BLit BLit} (hr : Reads Λ X T k n₁ P O) : Reads Λ X T k (c n₁) (q k) O := by
  have hB : ({G.text} : Set String) ⊆ Λ.Own T := by rintro _ rfl; exact hGt
  have hr' := hr.own hB hRt
  obtain ⟨o1, o2, o3⟩ := h.origin n₁ hn
  obtain ⟨a2, a3⟩ := hc
  refine ⟨⟨o2.trans hr.named.1, o3.trans hr.named.2⟩, a3, ?_, a2, ?_, ?_⟩
  · rw [o1]; exact hr'.origin
  · rw [o1]; exact hr'.oty
  · rw [o1]; exact hr'.one

omit hX hW in
theorem HasOrigin.own {n : NamedImp TS} {k : Key} (h : HasOrigin Λ X T n k) {B : Set String} {T' : String}
    (hB : B ⊆ Λ.Own T) (hT : T' ∈ Λ.Own T) : HasOrigin Λ X T (n.own B T') k :=
  ⟨h.named, h.dom, (Lang.view_own hB hT _).trans h.origin⟩

omit hX hW in
theorem HasOrigin.of_own {n : NamedImp TS} {k : Key} {B : Set String} {T' : String}
    (hB : B ⊆ Λ.Own T) (hT : T' ∈ Λ.Own T) (h : HasOrigin Λ X T (n.own B T') k) : HasOrigin Λ X T n k :=
  ⟨h.named, h.dom, (Lang.view_own hB hT _).symm.trans h.origin⟩

omit hX in
theorem aug_reads {need : Key → Prop} {q : Key → Parts BLit BLit} {G R : Contract TS}
    (h : Relation.ReflTransGen (AugStep Λ X T 𝒢 need q) G R) (hG : G.text ∈ Λ.Own T) :
    R.text ∈ Λ.Own T ∧ (∀ u, u ∈ R.supers ↔ u ∈ G.supers) ∧
    (∀ n ∈ R.imps, ∃ n₀ ∈ G.imps, ((∀ k, HasOrigin Λ X T n k → HasOrigin Λ X T n₀ k) ∧
        ∀ k P O, Reads Λ X T k n₀ P O → Reads Λ X T k n P O) ∨
        ∃ k, need k ∧ HasOrigin Λ X T n₀ k ∧ HasOrigin Λ X T n k ∧
          ∀ P O, Reads Λ X T k n₀ P O → Reads Λ X T k n (q k) O) ∧
    ∀ n₀ ∈ G.imps, ∃ n ∈ R.imps, ∀ k, HasOrigin Λ X T n₀ k → HasOrigin Λ X T n k := by
  induction h with
  | refl => exact ⟨hG, fun _ => Iff.rfl, fun n hn => ⟨n, hn, Or.inl ⟨fun _ h => h, fun _ _ _ h => h⟩⟩,
      fun n hn => ⟨n, hn, fun _ h => h⟩⟩
  | @tail G' R _ hs ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨N, c, b3, b4, b1⟩ := hs
    have hB : ({G'.text} : Set String) ⊆ Λ.Own T := by rintro _ rfl; exact h1
    have hc : ∀ n ∈ N, ∀ k, HasOrigin Λ X T n k → HasOrigin Λ X T (c n) k := fun n hn k h =>
      (h.own hB b4).of_eq (b3.origin n hn).2.1 (b3.origin n hn).2.2 (by rw [(b3.origin n hn).1])
    refine ⟨b4, fun u => (b3.supers u).trans (h2 u), fun n hn => ?_, fun n₀ hn₀ => ?_⟩
    · rcases (b3.imps n).1 hn with ⟨m, hm, -, rfl⟩ | ⟨n₁, hn₁, rfl⟩
      · obtain ⟨n₀, hn₀, hh⟩ := h3 m hm
        refine ⟨n₀, hn₀, hh.imp (fun hh => ⟨fun k h => hh.1 k (h.of_own hB b4), fun k P O hr => (hh.2 k P O hr).own hB b4⟩) ?_⟩
        rintro ⟨k, x1, x2, x3, x4⟩
        exact ⟨k, x1, x2, x3.own hB b4, fun P O hr => (x4 P O hr).own hB b4⟩
      · obtain ⟨n₀, hn₀, hh⟩ := h3 n₁ (b3.mem n₁ hn₁)
        obtain ⟨k, hk, y1, y2⟩ := b1 n₁ hn₁
        rcases hh with hh | ⟨k', -, x2, x3, x4⟩
        · exact ⟨n₀, hn₀, Or.inr ⟨k, y1, hh.1 k hk, hc n₁ hn₁ k hk, fun P O hr => y2.reads hn₁ b3 h1 b4 (hh.2 k P O hr)⟩⟩
        · obtain rfl := x3.unique hW hk
          exact ⟨n₀, hn₀, Or.inr ⟨k', y1, x2, hc n₁ hn₁ k' hk, fun P O hr => y2.reads hn₁ b3 h1 b4 (x4 P O hr)⟩⟩
    · obtain ⟨m, hm, e⟩ := h4 n₀ hn₀
      by_cases hmn : m ∈ N
      · exact ⟨c m, (b3.imps _).2 (Or.inr ⟨m, hmn, rfl⟩), fun k h => hc m hmn k (e k h)⟩
      · exact ⟨_, (b3.imps _).2 (Or.inl ⟨m, hm, hmn, rfl⟩), fun k h => (e k h).own hB b4⟩

/-! ## Items 3, 4 and 5 -/

omit hX hW in
theorem litParts_all (L : Lexicon TS) (s : Set (Parts Effect Condition)) :
    L.litParts (Parts.all s) = Parts.all (L.litParts '' s) := Parts.map_all _ _ _

/-- The act of a contract that `Tᵢ` has and that `T` does not cite. -/
theorem parts_uncited {k : Key} (hk : ∃ i ∈ Λ.parents T, k ∈ X.dom i) (hc : ¬ Λ.Cites T k) :
    (X.act T k).parts = Λ.PA X T k := by
  rw [hX.parts T k ((hX.dom T k).2 (Or.inl hk))]
  apply Parts.Sub.antisymm
  · apply Parts.all_sub
    rintro p (hp | ⟨c, hcT, hck, -⟩ | ⟨a, ha, rfl, -⟩)
    · exact Parts.sub_all hp
    · exact (hc ⟨c, hcT, hck⟩).elim
    · obtain ⟨i, hi, hki⟩ := hk
      exact ((hW.own_new T a ha).1 i hi hki).elim
  · exact Parts.all_sub fun p hp => Parts.sub_all (Or.inl hp)

/-- The supercontracts of the results of the second operation, together. -/
theorem lifted_supers (hG : ∀ S, Λ.Inh T S → IsLam Λ X S (G S)) (D : OperationsOf Λ X T 𝒢 G R)
    (hne : Λ.parents T ≠ []) (u : String) : (∃ i ∈ Λ.parents T, u ∈ (D.H i).supers) ↔
      ∃ K ∈ Λ.sub T, u = Λ.text K := by
  constructor
  · rintro ⟨i, hi, hu⟩
    obtain ⟨⟨K, hK, rfl⟩, h2⟩ := ((lifted_reads hX hW hG D hi).1 u).1 hu
    exact ⟨K, (hW.sub_iff T hne K).2 ⟨⟨i, hi, hK⟩, fun h => h2 K ((D.mem i hi K).2 ⟨hK, h⟩) rfl⟩, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨⟨i, hi, hKi⟩, hn⟩ := (hW.sub_iff T hne K).1 hK
    refine ⟨i, hi, ((lifted_reads hX hW hG D hi).1 _).2 ⟨⟨K, hKi, rfl⟩, fun S hS e => ?_⟩⟩
    exact hn (hW.text_inj _ _ e ▸ ((D.mem i hi S).1 hS).2)

omit hX in
/-- A contract that `T` is a subcontract of keeps its canonical text in the phrases of `T`. -/
theorem sub_not_own {K : ι} (hK : K ∈ Λ.sub T) : Λ.text K ∉ Λ.Own T := by
  intro ho
  rcases ho K rfl with h | rfl
  · exact hW.sub_not T K hK h
  · exact (hW.wf.irrefl.irrefl K) (Or.inr hK)

omit hX in
/-- The predicates of a contract `H` between the operations, in a result with the canonical text `U`, are
given by those that they are in the phrases of `T`. -/
theorem own_of_rd {H : Contract TS} (hH : H.text ∈ Λ.Own T) (hd : H.DeclForm)
    (hc : ∀ K ∈ 𝒢, K.DeclForm) (hs : ∀ u ∈ H.supers, ∃ K ∈ Λ.sub T, u = Λ.text K) {A : Set String}
    (hA : A ⊆ Λ.Own T) (hHA : H.text ∈ A) (U : String) {l : BLit}
    (hl : H.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) :
    ownLit A U l = ownLit {Λ.text T} U (Λ.rd T l) := by
  have form : ∀ K : Contract TS, K.DeclForm → ∀ φ, K.Declares φ →
      φ = Pred.person ∨ ∃ nm, φ = Pred.decl K.text nm := by
    rintro K hK φ ⟨d, hd, rfl⟩
    exact (hK.1 d hd).2.2.2
  obtain ⟨n, a, ⟨φ, as⟩⟩ := l
  have : φ.own A U = (φ.own (Λ.Own T) (Λ.text T)).own {Λ.text T} U := by
    rcases hl with (h | ⟨K, hK, h⟩) | h
    · rcases form H hd φ h with rfl | ⟨nm, rfl⟩
      · rfl
      · simp [Pred.own, hH, hHA]
    · rcases form K (hc K hK.1) φ h with rfl | ⟨nm, rfl⟩
      · rfl
      · obtain ⟨S, hS, e⟩ := hs _ hK.2
        have hn : K.text ∉ Λ.Own T := e ▸ sub_not_own hW hS
        have h1 : K.text ∉ A := fun h => hn (hA h)
        have h2 : K.text ≠ Λ.text T := fun h =>
          hn (h ▸ fun K' e' => Or.inr (hW.text_inj _ _ e').symm)
        simp [Pred.own, hn, h1, h2]
    · simp only at h
      rw [h]; rfl
  simp only [Lang.rd, ownLit, this]

/-- After the third operation: "the union has one implication for each act that `T` has from `T₁, …, Tₖ`,
with the literals and the guards of the act". -/
theorem union_reads (hG : ∀ S, Λ.Inh T S → IsLam Λ X S (G S)) (D : OperationsOf Λ X T 𝒢 G R)
    (h𝒢 : ∀ K ∈ 𝒢, K.DeclForm) :
    D.U.text ∈ Λ.Own T ∧ (∀ u, u ∈ D.U.supers ↔ ∃ K ∈ Λ.sub T, u = Λ.text K) ∧
    (∀ n ∈ D.U.imps, ∃ k, (∃ i ∈ Λ.parents T, k ∈ X.dom i) ∧
      Reads Λ X T k n ((Λ.lex T).litParts (Λ.PA X T k)) ((Λ.lex T).litParts (X.act T k).origin)) ∧
    ∀ k, (∃ i ∈ Λ.parents T, k ∈ X.dom i) → ∃ n ∈ D.U.imps, HasOrigin Λ X T n k := by
  have sup := lifted_supers hX hW hG D
  rcases D.union with ⟨h0, h1, h2, h3⟩ | ⟨i, h0, hU⟩ | ⟨h0, h2, h3⟩
  · refine ⟨h3, h2, by simp [h1], ?_⟩
    rintro k ⟨i, hi, -⟩
    simp [h0] at hi
  · -- one contract
    have hi : i ∈ Λ.parents T := by simp [h0]
    obtain ⟨-, l2, l3⟩ := lifted_reads hX hW hG D hi
    have hSs : ∀ S, S ∉ D.Ss i := by
      intro S hS
      obtain ⟨h1, h2⟩ := (D.mem i hi S).1 hS
      refine hW.sub_not i S h1 ?_
      rcases Relation.TransGen.head'_iff.1 h2 with ⟨j, hj, h3⟩
      have : j = i := by rw [h0] at hj; simpa using hj
      subst this
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 h3 with e | h3
      · subst e
        exact ((hW.wf.irrefl.irrefl S) (Or.inr h1)).elim
      · exact h3
    have hPA : ∀ k ∈ X.dom i, Λ.PA X T k = X.tr T i k (X.act i k).parts := by
      intro k hk
      refine Parts.all_eq ?_ ⟨_, i, hi, hk, rfl⟩
      rintro p ⟨j, hj, -, rfl⟩
      have : j = i := by rw [h0] at hj; simpa using hj
      rw [this]
    rw [hU]
    refine ⟨(D.lifting i hi).2, fun u => ?_, fun n hn => ?_, ?_⟩
    · rw [← sup (by simp [h0]) u]
      constructor
      · exact fun h => ⟨i, hi, h⟩
      · rintro ⟨j, hj, h⟩
        have : j = i := by rw [h0] at hj; simpa using hj
        exact this ▸ h
    · obtain ⟨S, hS, -, k, hk, hr⟩ := l2 n hn
      obtain rfl := hS.resolve_right (hSs S)
      exact ⟨k, ⟨S, hi, hk⟩, hPA k hk ▸ hr⟩
    · rintro k ⟨j, hj, hk⟩
      have : j = i := by rw [h0] at hj; simpa using hj
      subst this
      obtain ⟨n, hn, hr⟩ := l3 k hk
      exact ⟨n, hn, hr.has (dom_mono hX (.single hi) hk)⟩
  · -- the union
    set Hs : Set (Contract TS) := {K | ∃ i ∈ Λ.parents T, K = D.H i} with hHs
    have hB : Contract.text '' Hs ⊆ Λ.Own T := by
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact (D.lifting i hi).2
    -- each implication of the contracts, in the phrases of `T`
    have rds : ∀ m ∈ ofAll Hs D.U, ∃ S, Λ.Inh T S ∧ ∃ k ∈ X.dom S,
        Reads Λ X T k m ((Λ.lex T).litParts (X.tr T S k (X.act S k).parts))
          ((Λ.lex T).litParts (X.act T k).origin) := by
      rintro _ ⟨_, ⟨i, hi, rfl⟩, n₀, hn₀, rfl⟩
      obtain ⟨S, -, hTS, k, hk, hr⟩ := (lifted_reads hX hW hG D hi).2.1 n₀ hn₀
      exact ⟨S, hTS, k, hk, hr.own hB h3⟩
    -- an origin is given by what it is in the phrases of `T`
    have orig : ∀ m ∈ ofAll Hs D.U, m.originImp.parts =
        (Λ.view T m.originImp).map (ownLit {Λ.text T} D.U.text) (ownLit {Λ.text T} D.U.text) := by
      rintro _ ⟨_, ⟨i, hi, rfl⟩, n₀, hn₀, rfl⟩
      have hw := (D.lifting i hi).1.defined
      have hp := hw.c1.1 n₀ hn₀
      have ha := (hw.c3.1 n₀ hn₀).1
      have hq : ∀ l : BLit, ((D.H i).HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) →
          ownLit (Contract.text '' Hs) D.U.text l = ownLit {Λ.text T} D.U.text (Λ.rd T l) := fun l hl =>
        own_of_rd hW (D.lifting i hi).2 hw.decls h𝒢 (fun u hu => (sup h0 u).1 ⟨i, hi, hu⟩) hB
          ⟨_, ⟨i, hi, rfl⟩, rfl⟩ _ hl
      rw [NamedImp.own, Lang.view_own hB h3, Lang.view, Parts.map_map, mapLits_parts]
      exact Parts.map_congr (fun l hl => hq l (hp.1 l (ha.1 l hl))) fun l hl => hq l (hp.2 l (ha.2.1 l hl))
    -- so two implications of one act have one origin
    have same : ∀ m ∈ ofAll Hs D.U, ∀ m' ∈ ofAll Hs D.U, (∃ k, HasOrigin Λ X T m k ∧ HasOrigin Λ X T m' k) →
        m.OneOrigin m' := by
      rintro m hm m' hm' ⟨k₀, e, e'⟩
      obtain ⟨S, hTS, k, hk, hr⟩ := rds m hm
      obtain ⟨S', hTS', k', hk', hr'⟩ := rds m' hm'
      obtain rfl := (hr.has (dom_mono hX hTS hk)).unique hW e
      obtain rfl := (hr'.has (dom_mono hX hTS' hk')).unique hW e'
      have hP : m.originImp.parts = m'.originImp.parts := by
        rw [orig m hm, orig m' hm', hr.origin, hr'.origin]
      have hv : m.originImp.vars = m'.originImp.vars := by rw [Imp.vars_parts, Imp.vars_parts, hP]
      have h1 := congrArg Parts.head hP
      have h2 := congrArg Parts.body hP
      have h3 := congrArg Parts.guards hP
      exact ⟨hr.named.1.trans hr'.named.1.symm, hr.named.2.trans hr'.named.2.symm, ⟨fun l => Set.ext_iff.1 h1 l,
        fun l => Set.ext_iff.1 h2 l, fun x => Set.ext_iff.1 h3 x⟩,
        fun x hx => (hr.oty x hx).trans (hr'.oty x (hv ▸ hx)).symm, fun v => (hr.one v).trans (hr'.one v).symm⟩
    have trans : ∀ {m m' n : NamedImp TS}, m'.OneOrigin m → m.OneOrigin n → m'.OneOrigin n := by
      rintro m m' n ⟨a1, a2, ⟨a3, a4, a5⟩, a6, a7⟩ ⟨b1, b2, ⟨b3, b4, b5⟩, b6, b7⟩
      have hv : m'.originImp.vars = m.originImp.vars := by
        rw [Imp.vars_parts, Imp.vars_parts]
        exact congrArg Parts.vars (Parts.ext (Set.ext a3) (Set.ext a4) (Set.ext a5))
      exact ⟨a1.trans b1, a2.trans b2, ⟨fun l => (a3 l).trans (b3 l), fun l => (a4 l).trans (b4 l),
        fun x => (a5 x).trans (b5 x)⟩, fun x hx => (a6 x hx).trans (b6 x (hv ▸ hx)),
        fun v => (a7 v).trans (b7 v)⟩
    refine ⟨h3, fun u => ?_, fun n hn => ?_, ?_⟩
    · rw [← sup h0 u, h2.supers]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, hu⟩; exact ⟨i, hi, hu⟩
      · rintro ⟨i, hi, hu⟩; exact ⟨_, ⟨i, hi, rfl⟩, hu⟩
    · have hf := h2.imps n hn
      obtain ⟨m, hm, ho, -⟩ := hf.name
      obtain ⟨S, hTS, k, hk, hr⟩ := rds m hm
      have hO : m.originImp.parts = n.originImp.parts :=
        Parts.ext (Set.ext ho.2.2.1.1) (Set.ext ho.2.2.1.2.1) (Set.ext ho.2.2.1.2.2)
      have hkT : k ∈ X.dom T := dom_mono hX hTS hk
      have hmk : HasOrigin Λ X T m k := hr.has hkT
      have hnk : HasOrigin Λ X T n k := hmk.of_eq ho.1.symm ho.2.1.symm (by rw [Lang.view, Lang.view, hO])
      have hkey : ∀ m' ∈ ofAll Hs D.U, (m'.OneOrigin n ↔ HasOrigin Λ X T m' k) := fun m' hm' =>
        ⟨fun h => hnk.of_eq h.1 h.2.1 (by
          have : m'.originImp.parts = n.originImp.parts :=
            Parts.ext (Set.ext h.2.2.1.1) (Set.ext h.2.2.1.2.1) (Set.ext h.2.2.1.2.2)
          rw [Lang.view, Lang.view, this]),
          fun h => trans (same m' hm' m hm ⟨k, h, hmk⟩) ho⟩
      have hOv : m.originImp.vars = n.originImp.vars := by rw [Imp.vars_parts, Imp.vars_parts, hO]
      have hP : n.imp.parts = Parts.all {p | ∃ m' ∈ ofAll Hs D.U, HasOrigin Λ X T m' k ∧ p = m'.imp.parts} := by
        have e : ∀ (q : NamedImp TS → Prop), (∃ m' ∈ ofAll Hs D.U, m'.OneOrigin n ∧ q m') ↔
            ∃ m' ∈ ofAll Hs D.U, HasOrigin Λ X T m' k ∧ q m' := fun q =>
          exists_congr fun m' => and_congr_right fun hm' => and_congr_left fun _ => hkey m' hm'
        refine Parts.ext (Set.ext fun l => ?_) (Set.ext fun l => ?_) (Set.ext fun x => ?_)
        · refine (hf.head l).trans ((e fun m' => l ∈ m'.imp.head).trans ?_)
          exact ⟨fun ⟨m', a, b, c⟩ => ⟨_, ⟨m', a, b, rfl⟩, c⟩, fun ⟨_, ⟨m', a, b, e⟩, c⟩ => ⟨m', a, b, by rw [e] at c; exact c⟩⟩
        · refine (hf.body l).trans ((e fun m' => l ∈ m'.imp.body).trans ?_)
          exact ⟨fun ⟨m', a, b, c⟩ => ⟨_, ⟨m', a, b, rfl⟩, c⟩, fun ⟨_, ⟨m', a, b, e⟩, c⟩ => ⟨m', a, b, by rw [e] at c; exact c⟩⟩
        · refine (hf.guards x).trans ((e fun m' => x ∈ m'.imp.guards).trans ?_)
          exact ⟨fun ⟨m', a, b, c⟩ => ⟨_, ⟨m', a, b, rfl⟩, c⟩, fun ⟨_, ⟨m', a, b, e⟩, c⟩ => ⟨m', a, b, by rw [e] at c; exact c⟩⟩
      refine ⟨k, dom_inh hX hTS hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hnk.named
      · rw [Lang.view, hP, Parts.map_all]
        apply Parts.Sub.antisymm
        · apply Parts.all_sub
          rintro _ ⟨_, ⟨m', hm', e, rfl⟩, rfl⟩
          obtain ⟨S', hTS', k', hk', hr'⟩ := rds m' hm'
          obtain rfl : k' = k := (hr'.has (dom_mono hX hTS' hk')).unique hW e
          have hab := (absorb hX hW hTS' hk').map (Λ.lex T).effLit (Λ.lex T).condLit
          have hv := hr'.parts
          rw [Lang.view] at hv
          rw [hv]
          exact hab
        · rw [Lang.PA, litParts_all]
          apply Parts.all_sub
          rintro _ ⟨_, ⟨i, hi, hki, rfl⟩, rfl⟩
          obtain ⟨n₀, hn₀, hr₀⟩ := (lifted_reads hX hW hG D hi).2.2 k hki
          have hr₁ := hr₀.own hB h3
          exact Parts.sub_all ⟨_, ⟨_, ⟨_, ⟨i, hi, rfl⟩, n₀, hn₀, rfl⟩, hr₁.has (dom_mono hX (.single hi) hki), rfl⟩, hr₁.parts⟩
      · rw [Lang.view, ← hO]; exact hr.origin
      · intro x hx
        rw [Imp.vars_parts, hP] at hx
        obtain ⟨m', hm', e, hx'⟩ : ∃ m' ∈ ofAll Hs D.U, HasOrigin Λ X T m' k ∧ x ∈ m'.imp.vars := by
          simp only [Imp.vars_parts (NamedImp.imp _)]
          rcases hx with ⟨_, ⟨m', a, b, rfl⟩, c⟩ | ⟨l, ⟨_, ⟨m', a, b, rfl⟩, c⟩ | ⟨_, ⟨m', a, b, rfl⟩, c⟩, d⟩
          · exact ⟨m', a, b, Or.inl c⟩
          · exact ⟨m', a, b, Or.inr ⟨l, Or.inl c, d⟩⟩
          · exact ⟨m', a, b, Or.inr ⟨l, Or.inr c, d⟩⟩
        obtain ⟨S', hTS', k', hk', hr'⟩ := rds m' hm'
        obtain rfl : k' = k := (hr'.has (dom_mono hX hTS' hk')).unique hW e
        rw [← hf.ty m' hm' ((hkey m' hm').2 e) x hx', hr'.ty x hx']
      · intro x hx
        rw [← hOv] at hx
        rw [← ho.2.2.2.1 x hx, hr.oty x hx]
      · exact fun v => (ho.2.2.2.2 v).symm.trans (hr.one v)
    · rintro k ⟨i, hi, hk⟩
      obtain ⟨n₀, hn₀, hr⟩ := (lifted_reads hX hW hG D hi).2.2 k hk
      obtain ⟨n, hn, ho⟩ := h2.all _ ⟨_, ⟨i, hi, rfl⟩, n₀, hn₀, rfl⟩
      have hO : (NamedImp.own (Contract.text '' Hs) D.U.text n₀).originImp.parts = n.originImp.parts :=
        Parts.ext (Set.ext ho.2.2.1.1) (Set.ext ho.2.2.1.2.1) (Set.ext ho.2.2.1.2.2)
      have hB : Contract.text '' Hs ⊆ Λ.Own T := by
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact (D.lifting i hi).2
      exact ⟨n, hn, ((hr.own hB h3).has (dom_mono hX (.single hi) hk)).of_eq ho.1.symm ho.2.1.symm
        (by rw [Lang.view, Lang.view]; exact congrArg _ hO.symm)⟩

/-- After the fourth operation: "the implication of an act that `T` cites has the literals and
the guards of the act and of the additions of its citations". -/
theorem cited_reads (hG : ∀ S, Λ.Inh T S → IsLam Λ X S (G S)) (D : OperationsOf Λ X T 𝒢 G R)
    (h𝒢 : ∀ K ∈ 𝒢, K.DeclForm) :
    D.V.text ∈ Λ.Own T ∧ (∀ u, u ∈ D.V.supers ↔ ∃ K ∈ Λ.sub T, u = Λ.text K) ∧
    (∀ n ∈ D.V.imps, ∃ k ∈ X.dom T, Reads Λ X T k n
      ((Λ.lex T).litParts (X.act T k).parts) ((Λ.lex T).litParts (X.act T k).origin)) ∧
    ∀ k, (∃ i ∈ Λ.parents T, k ∈ X.dom i) → ∃ n ∈ D.V.imps, HasOrigin Λ X T n k := by
  obtain ⟨u1, u3, u4, u5⟩ := union_reads hX hW hG D h𝒢
  obtain ⟨a1, a3, a4, a5⟩ := aug_reads hW D.augmenting.1 u1
  refine ⟨a1, fun u => (a3 u).trans (u3 u), fun n hn => ?_, fun k hk => ?_⟩
  · obtain ⟨n₀, hn₀, hh⟩ := a4 n hn
    obtain ⟨k, hkp, hr⟩ := u4 n₀ hn₀
    have hkT : k ∈ X.dom T := (hX.dom T k).2 (Or.inl hkp)
    have h0k : HasOrigin Λ X T n₀ k := hr.has hkT
    have hnk : HasOrigin Λ X T n k := by
      rcases hh with hh | ⟨k', -, x1, x2, -⟩
      · exact (hh.2 _ _ _ hr).has hkT
      · obtain rfl := x1.unique hW h0k
        exact x2
    refine ⟨k, hkT, ?_⟩
    by_cases hc : Λ.Cites T k
    · -- the parts of the one act
      have hq : Parts.all ({together Λ X T {D.U} k} ∪ (Λ.lex T).litParts '' citedParts Λ X T k) =
          (Λ.lex T).litParts (X.act T k).parts := by
        have hU : together Λ X T {D.U} k = (Λ.lex T).litParts (Λ.PA X T k) := by
          refine Parts.all_eq ?_ ⟨_, D.U, rfl, n₀, hn₀, h0k, rfl⟩
          rintro _ ⟨_, rfl, m, hm, hmk, rfl⟩
          obtain ⟨k', hk', hr'⟩ := u4 m hm
          obtain rfl : k' = k := (hr'.has ((hX.dom T k').2 (Or.inl hk'))).unique hW hmk
          exact hr'.parts
        rw [hU, hX.parts T k hkT, litParts_all]
        apply Parts.Sub.antisymm
        · apply Parts.all_sub
          have hPA : ((Λ.lex T).litParts (Λ.PA X T k)).Sub (Parts.all ((Λ.lex T).litParts ''
              (Λ.fromParents X T k ∪ (Λ.fromCites X T k ∪ Λ.fromOwn T k)))) := by
            rw [Lang.PA, litParts_all]
            exact Parts.all_sub fun p ⟨p', hp', e⟩ => Parts.sub_all ⟨p', Or.inl hp', e⟩
          rintro p (rfl | ⟨p, ⟨c, hcT, hck, rfl | ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩, rfl⟩)
          · exact hPA
          · exact Parts.sub_all ⟨_, Or.inr (Or.inl ⟨c, hcT, hck, Or.inl rfl⟩), rfl⟩
          · exact Parts.sub_all ⟨_, Or.inr (Or.inl ⟨c, hcT, hck, Or.inr ⟨hs, rfl⟩⟩), rfl⟩
          · exact Parts.Sub.trans ((absorb hX hW hs (hX.dom_cited hck)).map _ _) hPA
        · apply Parts.all_sub
          rintro _ ⟨p, hp | ⟨c, hcT, hck, rfl | ⟨hs, rfl⟩⟩ | ⟨a, ha, rfl, -⟩, rfl⟩
          · exact ((Parts.sub_all hp).map _ _).trans (Parts.sub_all (Or.inl rfl))
          · exact Parts.sub_all (Or.inr ⟨_, ⟨c, hcT, hck, Or.inl rfl⟩, rfl⟩)
          · exact Parts.sub_all (Or.inr ⟨_, ⟨c, hcT, hck, Or.inr (Or.inl ⟨hs, rfl⟩)⟩, rfl⟩)
          · obtain ⟨i, hi, hki⟩ := hkp
            exact ((hW.own_new T a ha).1 i hi hki).elim
      obtain ⟨o2, o3⟩ := D.augmenting.2 n hn k hnk hc
      have hr' : ∃ P, Reads Λ X T k n P ((Λ.lex T).litParts (X.act T k).origin) := by
        rcases hh with hh | ⟨k', -, x1, -, x3⟩
        · exact ⟨_, hh.2 _ _ _ hr⟩
        · obtain rfl := x1.unique hW h0k
          exact ⟨_, x3 _ _ hr⟩
      obtain ⟨P, hr'⟩ := hr'
      exact ⟨hnk.named, o3.trans hq, hr'.origin, o2, hr'.oty, hr'.one⟩
    · rcases hh with hh | ⟨k', y, x1, -, -⟩
      · have := hh.2 _ _ _ hr
        rwa [← parts_uncited hX hW hkp hc] at this
      · obtain rfl := x1.unique hW h0k
        exact (hc y).elim
  · obtain ⟨n₀, hn₀, e⟩ := u5 k hk
    obtain ⟨n, hn, e'⟩ := a5 n₀ hn₀
    exact ⟨n, hn, e' k e⟩

omit hW in
/-- The implication that the fifth operation adds. -/
theorem AddSpec.reads {k : Key} {c : NamedImp TS} (h : AddSpec Λ X T k c) :
    k ∈ X.dom T ∧ Reads Λ X T k c
      ((Λ.lex T).litParts (X.act T k).parts) ((Λ.lex T).litParts (X.act T k).origin) := by
  obtain ⟨⟨hk, hn⟩, hnm, ⟨a2, a3⟩, ho, hoty⟩ := h
  have hor : Λ.view T c.originImp = (Λ.lex T).litParts (X.act T k).origin ∧
      ∀ v, v ∈ c.originImp.one ↔ v ∈ (X.act T k).one := by
    rcases ho with ⟨a, ha, e, h1, h2⟩ | ⟨b, hb, hbk, hs, h1, h2⟩
    · obtain ⟨h3, h4⟩ := hX.origin_own T a ha
      rw [e, h3, h4]
      exact ⟨h1, h2⟩
    · obtain ⟨h3, h4⟩ := hX.origin_cite T b hb hs _ hbk
      rw [h3, h4]
      exact ⟨h1, h2⟩
  refine ⟨hk, hnm, a3.trans (congrArg (Λ.lex T).litParts ?_), hor.1, a2, hoty, hor.2⟩
  rw [hX.parts T _ hk]
  apply Parts.Sub.antisymm
  · apply Parts.all_sub
    rintro p (⟨b, hb, hbk, rfl | ⟨hs, rfl⟩ | ⟨hs, rfl⟩⟩ | hp)
    · exact Parts.sub_all (Or.inr (Or.inl ⟨b, hb, hbk, Or.inl rfl⟩))
    · exact Parts.sub_all (Or.inr (Or.inl ⟨b, hb, hbk, Or.inr ⟨hs, rfl⟩⟩))
    · obtain ⟨i, hi, hki⟩ := dom_inh hX hs (hX.dom_cited hbk)
      exact (hn i hi hki).elim
    · exact Parts.sub_all (Or.inr (Or.inr hp))
  · apply Parts.all_sub
    rintro p (⟨i, hi, hki, -⟩ | ⟨b, hb, hbk, rfl | ⟨hs, rfl⟩⟩ | hp)
    · exact (hn i hi hki).elim
    · exact Parts.sub_all (Or.inl ⟨b, hb, hbk, Or.inl rfl⟩)
    · exact Parts.sub_all (Or.inl ⟨b, hb, hbk, Or.inr (Or.inl ⟨hs, rfl⟩)⟩)
    · exact Parts.sub_all (Or.inr hp)

omit hX in
/-- The predicates of a contract with the canonical text of `T` are those of `T`. -/
theorem view_self {R : Contract TS} (hR : R.text = Λ.text T) (hc : ∀ K ∈ 𝒢, K.DeclForm) (hd : R.DeclForm)
    (hs : ∀ u, u ∈ R.supers ↔ ∃ K ∈ Λ.sub T, u = Λ.text K) {C : Imp TS}
    (hC : (∀ l ∈ C.head, R.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) ∧
      ∀ l ∈ C.body, R.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) : Λ.view T C = C.parts := by
  have form : ∀ K : Contract TS, K.DeclForm → ∀ φ, K.Declares φ →
      φ = Pred.person ∨ ∃ nm, φ = Pred.decl K.text nm := by
    rintro K hK φ ⟨d, hd, rfl⟩
    exact (hK.1 d hd).2.2.2
  have fix : ∀ l : BLit, (R.HasPred 𝒢 l.atom.pred ∨ l.atom.pred = Pred.undertake) → Λ.rd T l = l := by
    rintro ⟨n, a, ⟨φ, as⟩⟩ h
    have : φ.own (Λ.Own T) (Λ.text T) = φ := by
      rcases h with (h | ⟨K, hK, h⟩) | h
      · rcases form R hd φ h with rfl | ⟨nm, rfl⟩
        · rfl
        · simp [Pred.own, hR]
      · rcases form K (hc K hK.1) φ h with rfl | ⟨nm, rfl⟩
        · rfl
        · obtain ⟨S, hS, e⟩ := (hs _).1 hK.2
          have hn : K.text ∉ Λ.Own T := by
            intro ho
            rcases ho S e with h | rfl
            · exact hW.sub_not T S hS h
            · exact (hW.wf.irrefl.irrefl S) (Or.inr hS)
          simp [Pred.own, hn]
      · simp only at h
        rw [h]; rfl
    simp only [Lang.rd, ownLit, this]
  have e : C.parts.map id id = C.parts := Parts.ext (Set.image_id _) (Set.image_id _) rfl
  rw [Lang.view, ← e, Parts.map_map]
  exact Parts.map_congr (fun l hl => fix l (hC.1 l hl)) fun l hl => fix l (hC.2 l hl)

/-- Proposition (The operations commute).
"The contract `λ(T)` is obtained from `λ(T₁), …, λ(Tₖ)` by the operations of `T`."
Difference: representation, reading.  Decisions 159, 160, 161.
Implies: `D` is that the operations of `T` are defined, with `R` as their result.  `hG` is that `G S` is
`λ(S)`, for each contract `S` that `T` inherits from.  The result of the operations of `T` is `Λ.result T R`,
whose declarations are those of the vocabulary of `T` by the definition of the operations.  `hR` is that it is a
well-formed contract, by "whose operations are defined". -/
theorem operations_commute (hG : ∀ S, Λ.Inh T S → IsLam Λ X S (G S)) (D : OperationsOf Λ X T 𝒢 G R)
    (hR : (Λ.result T R).WellFormed 𝒢) (h𝒢 : ∀ K ∈ 𝒢, K.DeclForm) : IsLam Λ X T (Λ.result T R) := by
  obtain ⟨v1, v3, v4, v5⟩ := cited_reads hX hW hG D h𝒢
  have main : ∀ R', Relation.ReflTransGen
      (fun G R => ∃ k c, AddSpec Λ X T k c ∧ Adding 𝒢 G c R ∧ R.text ∈ Λ.Own T) D.V R' →
      R'.text ∈ Λ.Own T ∧ (∀ u, u ∈ R'.supers ↔ ∃ K ∈ Λ.sub T, u = Λ.text K) ∧
      (∀ n ∈ R'.imps, ∃ k ∈ X.dom T, Reads Λ X T k n
        ((Λ.lex T).litParts (X.act T k).parts) ((Λ.lex T).litParts (X.act T k).origin)) ∧
      ∀ k, (∃ i ∈ Λ.parents T, k ∈ X.dom i) → ∃ n ∈ R'.imps, HasOrigin Λ X T n k := by
    intro R' h
    induction h with
    | refl => exact ⟨v1, v3, v4, v5⟩
    | @tail G' R' _ hs ih =>
      obtain ⟨k₀, c, hc, ha, ht⟩ := hs
      obtain ⟨i1, i2, i3, i4⟩ := ih
      have hB : ({G'.text} : Set String) ⊆ Λ.Own T := by rintro _ rfl; exact i1
      refine ⟨ht, fun u => (ha.supers u).trans (i2 u), fun n hn => ?_, fun k hk => ?_⟩
      · rcases (ha.imps n).1 hn with ⟨m, hm, rfl⟩ | rfl
        · obtain ⟨k, hk, hr⟩ := i3 m hm
          exact ⟨k, hk, hr.own hB ht⟩
        · exact ⟨_, hc.reads hX⟩
      · obtain ⟨m, hm, e⟩ := i4 k hk
        exact ⟨_, (ha.imps _).2 (Or.inl ⟨m, hm, rfl⟩), e.own hB ht⟩
  obtain ⟨-, r2, r3, r4⟩ := main R D.adding
  have fin : ∀ n ∈ R.imps, ∃ k ∈ X.dom T, IsImp Λ X T k n := by
    intro n hn
    obtain ⟨k, hk, hr⟩ := r3 n hn
    obtain ⟨⟨a1, a2, -, -⟩, one⟩ := hR.c3.1 n hn
    have hp := hR.c1.1 n hn
    have e1 : Λ.view T n.imp = n.imp.parts := view_self hW (R := Λ.result T R) D.text h𝒢 hR.decls r2 hp
    have e2 : Λ.view T n.originImp = n.originImp.parts := view_self hW (R := Λ.result T R) D.text h𝒢 hR.decls r2
      ⟨fun l hl => hp.1 l (a1 l hl), fun l hl => hp.2 l (a2 l hl)⟩
    exact ⟨k, hk, hr.named, D.named n hn k (hr.has hk), e1 ▸ hr.parts, e2 ▸ hr.origin, hr.ty, hr.oty,
      fun v => (one v).trans (hr.one v), hr.one⟩
  refine ⟨rfl, rfl, D.text, r2, fun k hk => ?_, fin⟩
  have : ∃ n ∈ R.imps, HasOrigin Λ X T n k := by
    by_cases h : ∃ i ∈ Λ.parents T, k ∈ X.dom i
    · exact r4 k h
    · exact D.added k ⟨hk, fun i hi hki => h ⟨i, hi, hki⟩⟩
  obtain ⟨n, hn, e⟩ := this
  obtain ⟨k', hk', hi⟩ := fin n hn
  obtain ⟨k'', hk'', hr⟩ := r3 n hn
  obtain rfl := (hr.has hk'').unique hW e
  have hnw : Λ.view T n.originImp = n.originImp.parts := by
    have hp := hR.c1.1 n hn
    obtain ⟨⟨a1, a2, -, -⟩, -⟩ := hR.c3.1 n hn
    exact view_self hW (R := Λ.result T R) D.text h𝒢 hR.decls r2
      ⟨fun l hl => hp.1 l (a1 l hl), fun l hl => hp.2 l (a2 l hl)⟩
  obtain rfl : k' = k'' := HasOrigin.unique hW ⟨hi.named, hk', hnw.trans hi.origin⟩ e
  exact ⟨n, hn, hi⟩

end

end Grassroots.Calculus
