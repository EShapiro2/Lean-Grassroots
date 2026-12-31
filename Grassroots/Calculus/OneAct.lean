/-
Grassroots Contracts Calculus, Section 3.3, the contracts considered.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, branch revision, commit b0fd3ecf,
sections/01b2-realising.tex.
-/
import Grassroots.Calculus.Commute

/-! "Let `T` have an act `a` of a contract through two contracts, by inheritance or by citation.  Then each fact
of `a` is one fact of `T` through both, and each name has one type in the two acts."  This
condition gives the two hypotheses `coherent` of `Lang.Wf` and `ty_keep` of `IsFullText`, and it gives that the two acts have one origin.  Decision 173. -/

namespace Grassroots.Calculus

variable {TS : TypeSystem} {ι : Type}

section
variable (Λ : Lang TS ι) (X : Texts TS ι)

/-- The act `k` of the full text of `T` has the fact `g` from the fact `f` that the act, or a citation, of the
contract `R` has. -/
inductive From (k : Key) (R : ι) (f : Fact) : ι → Fact → Prop
  | own {a : PAct TS} : a ∈ Λ.own R → k = (Λ.name R, a.name) → a.body.parts.Facts f → From k R f R f
  | adds {c : Citation ι} : c ∈ Λ.cites R → Λ.Cited c k → c.adds.parts.Facts f → From k R f R f
  | parent {T i : ι} {g : Fact} : i ∈ Λ.parents T → From k R f i g → From k R f T (X.fact T i k g)
  | cite {T : ι} {c : Citation ι} {g : Fact} : c ∈ Λ.cites T → c.target ∈ Λ.sub T → Λ.Cited c k →
      From k R f c.target g → From k R f T g

/-- The act `k`, as an act of the full text of some `Tᵢ` or as an act that `T` cites, has in the phrases of `T`
the fact `g` from the fact `f` of the contract `R`. -/
def Gives (T : ι) (k : Key) (R : ι) (f g : Fact) : Prop :=
  (∃ i ∈ Λ.parents T, ∃ h, From Λ X k R f i h ∧ g = X.fact T i k h) ∨
    ∃ c ∈ Λ.cites T, c.target ∈ Λ.sub T ∧ Λ.Cited c k ∧ From Λ X k R f c.target g

/-- "Each fact of `a` is one fact of `T` through both."  It is used of the facts that `R` writes, in its act or in
its citation. -/
def OneFact : Prop := ∀ T k R f g g', Gives Λ X T k R f g → Gives Λ X T k R f g' → g = g'

/-- The fact `f` of the act `k` of `S`, in the phrases of `T` through the contracts between. -/
inductive Through (k : Key) (S : ι) (f : Fact) : ι → Fact → Prop
  | single {T : ι} : S ∈ Λ.parents T → Through k S f T (X.fact T S k f)
  | head {T i : ι} {g : Fact} : i ∈ Λ.parents T → Through k S f i g → Through k S f T (X.fact T i k g)

/-- The origin of the act `k` in the phrases of `T`, with the contract and the act that it is of. -/
inductive OriginOf (k : Key) : ι → Parts Effect Condition → Prop
  | own {T : ι} {a : PAct TS} : a ∈ Λ.own T → k = (Λ.name T, a.name) → OriginOf k T a.body.parts
  | parent {T i : ι} {p : Parts Effect Condition} : i ∈ Λ.parents T → OriginOf k i p →
      OriginOf k T (X.tr T i k p)
  | cite {T : ι} {c : Citation ι} {p : Parts Effect Condition} : c ∈ Λ.cites T → c.target ∈ Λ.sub T →
      Λ.Cited c k → OriginOf k c.target p → OriginOf k T p
end

variable {Λ : Lang TS ι} {X : Texts TS ι}

/-- The contracts that a contract names are written before it, so no contract has a fact of its own through
another. -/
theorem From.le {k : Key} {R T : ι} {f g : Fact}
    (h : From Λ X k R f T g) :
    R = T ∨ Relation.TransGen (fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) R T := by
  induction h with
  | own _ _ _ => exact Or.inl rfl
  | adds _ _ _ => exact Or.inl rfl
  | parent hi _ ih =>
    rcases ih with rfl | ih
    · exact Or.inr (.single (Or.inl hi))
    · exact Or.inr (ih.tail (Or.inl hi))
  | cite _ ht _ _ ih =>
    rcases ih with rfl | ih
    · exact Or.inr (.single (Or.inr ht))
    · exact Or.inr (ih.tail (Or.inr ht))

theorem From.cases' (hs : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) {k : Key} {R T : ι}
    {f g : Fact} (h : From Λ X k R f T g) : (R = T ∧ g = f) ∨ (R ≠ T ∧ Gives Λ X T k R f g) := by
  have irr : ∀ T, ¬ Relation.TransGen (fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) T T :=
    fun T h => (WellFounded.transGen hs).irrefl.irrefl T h
  cases h with
  | own _ _ _ => exact Or.inl ⟨rfl, rfl⟩
  | adds _ _ _ => exact Or.inl ⟨rfl, rfl⟩
  | parent hi h =>
    refine Or.inr ⟨?_, Or.inl ⟨_, hi, _, h, rfl⟩⟩
    rintro rfl
    rcases h.le with e | h'
    · subst e; exact irr _ (.single (Or.inl hi))
    · exact irr _ (h'.tail (Or.inl hi))
  | cite hc ht hk h =>
    refine Or.inr ⟨?_, Or.inr ⟨_, hc, ht, hk, h⟩⟩
    rintro rfl
    rcases h.le with e | h'
    · exact irr _ (.single (Or.inr (by rw [← e] at ht; exact ht)))
    · exact irr _ (h'.tail (Or.inr ht))

/-- With the condition, the act has one fact from each fact of a contract. -/
theorem From.unique (hs : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) (h1 : OneFact Λ X) {k : Key}
    {R T : ι} {f g g' : Fact} (h : From Λ X k R f T g) (h' : From Λ X k R f T g') : g = g' := by
  rcases h.cases' hs with ⟨e, rfl⟩ | ⟨e, h⟩ <;> rcases h'.cases' hs with ⟨e', rfl⟩ | ⟨e', h'⟩
  · rfl
  · exact (e' e).elim
  · exact (e e').elim
  · exact h1 _ _ _ _ _ _ h h'

/-- Each fact of an act of a full text is from the act or a citation of a contract. -/
theorem exists_from (hs : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) (hX : IsFullText Λ X) :
    ∀ T, ∀ k ∈ X.dom T, ∀ g, (X.act T k).parts.Facts g → ∃ R f, From Λ X k R f T g := by
  intro T
  induction T using hs.induction with
  | _ T ih =>
  intro k hk g hg
  rw [hX.parts T k hk] at hg
  obtain ⟨p, hp, hg⟩ : ∃ p ∈ Λ.fromParents X T k ∪ (Λ.fromCites X T k ∪ Λ.fromOwn T k), p.Facts g := by
    rcases hg with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;> simp only [Parts.all, Set.mem_ofPred_eq] at he <;>
      obtain ⟨p, hp, he⟩ := he
    · exact ⟨p, hp, Or.inl ⟨e, he, rfl⟩⟩
    · exact ⟨p, hp, Or.inr ⟨e, he, rfl⟩⟩
  rcases hp with ⟨i, hi, hki, rfl⟩ | ⟨c, hc, hck, rfl | ⟨ht, rfl⟩⟩ | ⟨a, ha, rfl, rfl⟩
  · obtain ⟨f, hf, rfl⟩ : ∃ f, (X.act i k).parts.Facts f ∧ X.fact T i k f = g := by
      rcases hg with ⟨_, ⟨e, he, rfl⟩, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, rfl⟩
      · exact ⟨_, Or.inl ⟨e, he, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨e, he, rfl⟩, rfl⟩
    obtain ⟨R, f', h⟩ := ih i (Or.inl hi) k hki f hf
    exact ⟨R, f', .parent hi h⟩
  · exact ⟨T, g, .adds hc hck hg⟩
  · obtain ⟨R, f', h⟩ := ih c.target (Or.inr ht) k (hX.dom_cited hck) g hg
    exact ⟨R, f', .cite hc ht hck h⟩
  · exact ⟨T, g, .own ha rfl hg⟩

theorem From.through {k : Key} {S T R : ι} {f h g : Fact} (hS : From Λ X k R f S h)
    (hT : Through Λ X k S h T g) : From Λ X k R f T g := by
  induction hT with
  | single hi => exact .parent hi hS
  | head hi _ ih => exact .parent hi ih

theorem Through.trans {k : Key} {S T' T : ι} {f g h : Fact} (h1 : Through Λ X k S f T' g)
    (h2 : Through Λ X k T' g T h) : Through Λ X k S f T h := by
  induction h2 with
  | single hi => exact .head hi h1
  | head hi _ ih => exact .head hi ih

/-- The act of `T` has the facts of the act of `S`, in the phrases of `T`. -/
theorem Through.facts (hX : IsFullText Λ X) {k : Key} {S T : ι} {f g : Fact} (hk : k ∈ X.dom S)
    (hf : (X.act S k).parts.Facts f) (h : Through Λ X k S f T g) :
    k ∈ X.dom T ∧ (X.act T k).parts.Facts g := by
  have step : ∀ {T i : ι} {g : Fact}, i ∈ Λ.parents T → k ∈ X.dom i → (X.act i k).parts.Facts g →
      k ∈ X.dom T ∧ (X.act T k).parts.Facts (X.fact T i k g) := by
    intro T i g hi hki hg
    have hd := (hX.dom T k).2 (Or.inl ⟨i, hi, hki⟩)
    refine ⟨hd, ?_⟩
    have hs : (X.tr T i k (X.act i k).parts).Sub (X.act T k).parts := by
      rw [hX.parts T k hd]; exact Parts.sub_all (Or.inl ⟨i, hi, hki, rfl⟩)
    rcases hg with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact Or.inl ⟨_, hs.1 ⟨e, he, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, hs.2.1 ⟨e, he, rfl⟩, rfl⟩
  induction h with
  | single hi => exact step hi hk hf
  | head hi _ ih => exact step hi ih.1 ih.2

/-- An act has the facts of its origin. -/
theorem origin_facts (hs : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) (hX : IsFullText Λ X)
    (hc : ∀ T, ∀ c ∈ Λ.cites T, c.target ∈ Λ.sub T ∨ Λ.Inh T c.target) :
    ∀ T, ∀ k ∈ X.dom T, (X.act T k).origin.Sub (X.act T k).parts := by
  intro T
  induction T using hs.induction with
  | _ T ih =>
  intro k hk
  have par : (∃ i ∈ Λ.parents T, k ∈ X.dom i) → (X.act T k).origin.Sub (X.act T k).parts := by
    rintro ⟨i, hi, hki⟩
    rw [(hX.origin_parent T i hi k hki).1, hX.parts T k hk]
    exact ((ih i (Or.inl hi) k hki).map _ _).trans (Parts.sub_all (Or.inl ⟨i, hi, hki, rfl⟩))
  rcases (hX.dom T k).1 hk with h | ⟨c, hcT, hck⟩ | ⟨a, ha, rfl⟩
  · exact par h
  · rcases hc T c hcT with ht | ht
    · rw [(hX.origin_cite T c hcT ht k hck).1, hX.parts T k hk]
      exact (ih _ (Or.inr ht) k (hX.dom_cited hck)).trans
        (Parts.sub_all (Or.inr (Or.inl ⟨c, hcT, hck, Or.inr ⟨ht, rfl⟩⟩)))
    · exact par (dom_inh hX ht (hX.dom_cited hck))
  · rw [(hX.origin_own T a ha).1, hX.parts T _ hk]
    exact Parts.sub_all (Or.inr (Or.inr ⟨a, ha, rfl, rfl⟩))

/-- The field `coherent` of `Lang.Wf`, from the condition.  `ht` is that
the phrase that `T` has for a phrase of `S` is through the contracts between. -/
theorem coherent_of (hs : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) (h1 : OneFact Λ X)
    (hX : IsFullText Λ X)
    (ht : ∀ T S, Λ.Inh T S → ∀ k ∈ X.dom S, ∀ f, (X.act S k).parts.Facts f →
      Through Λ X k S f T (X.fact T S k f))
    (hc : ∀ T, ∀ c ∈ Λ.cites T, c.target ∈ Λ.sub T ∨ Λ.Inh T c.target)
    {T T' S : ι} (h : Λ.Inh T T') (h' : Λ.Inh T' S) {k : Key} (hk : k ∈ X.dom S) {f : Fact}
    (hfS : (X.act S k).Facts f) : X.fact T S k f = X.fact T T' k (X.fact T' S k f) := by
  replace hfS : (X.act S k).parts.Facts f := by
    have ho := origin_facts hs hX hc S k hk
    rcases hfS with h | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact h
    · exact Or.inl ⟨e, ho.1 he, rfl⟩
    · exact Or.inr ⟨e, ho.2.1 he, rfl⟩
  obtain ⟨R, f₀, h₀⟩ := exists_from hs hX S k hk f hfS
  refine From.unique hs h1 (h₀.through (ht T S (h.trans h') k hk f hfS)) (h₀.through ?_)
  exact (ht T' S h' k hk f hfS).trans (ht T T' h k (dom_mono hX h' hk) _ ((ht T' S h' k hk f hfS).facts hX hk hfS).2)

/-- The origin of an act, in the phrases of `T`, has each fact of the act that it is, in the phrases of `T`. -/
theorem OriginOf.image {k : Key} {T : ι} {p : Parts Effect Condition} (h : OriginOf Λ X k T p) :
    ∃ R, ∃ a ∈ Λ.own R, k = (Λ.name R, a.name) ∧ ∃ m : Fact → Fact,
      p = a.body.parts.map (fun e => ⟨e.noLonger, m e.fact⟩) (fun e => ⟨e.neg, m e.fact⟩) ∧
      ∀ f, a.body.parts.Facts f → From Λ X k R f T (m f) := by
  induction h with
  | @own T a ha hk =>
    refine ⟨T, a, ha, hk, id, ?_, fun f hf => .own ha hk hf⟩
    ext x <;> simp [Parts.map]
  | @parent T i p hi _ ih =>
    obtain ⟨R, a, ha, hk, m, rfl, hm⟩ := ih
    exact ⟨R, a, ha, hk, fun f => X.fact T i k (m f), by rw [Texts.tr, Parts.map_map]; rfl,
      fun f hf => .parent hi (hm f hf)⟩
  | cite hc ht hck _ ih =>
    obtain ⟨R, a, ha, hk, m, e, hm⟩ := ih
    exact ⟨R, a, ha, hk, m, e, fun f hf => .cite hc ht hck (hm f hf)⟩

/-- The act has one origin in the phrases of `T` through both.  That no two parametric acts of a contract
have one name is `hown`. -/
theorem one_origin (hs : WellFounded fun i T => i ∈ Λ.parents T ∨ i ∈ Λ.sub T) (h1 : OneFact Λ X)
    (hname : ∀ S S', Λ.name S = Λ.name S' → S = S')
    (hown : ∀ T, ∀ a ∈ Λ.own T, ∀ a' ∈ Λ.own T, a'.name = a.name → a' = a) {k : Key} {T : ι}
    {p p' : Parts Effect Condition} (h : OriginOf Λ X k T p) (h' : OriginOf Λ X k T p') : p = p' := by
  obtain ⟨R, a, ha, hk, m, rfl, hm⟩ := h.image
  obtain ⟨R', a', ha', hk', m', rfl, hm'⟩ := h'.image
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hk.symm.trans hk')
  obtain rfl := hname _ _ e1
  obtain rfl := hown R a ha a' ha' e2.symm
  refine Parts.map_congr (fun e he => ?_) fun e he => ?_
  · rw [From.unique hs h1 (hm _ (Or.inl ⟨e, he, rfl⟩)) (hm' _ (Or.inl ⟨e, he, rfl⟩))]
  · rw [From.unique hs h1 (hm _ (Or.inr ⟨e, he, rfl⟩)) (hm' _ (Or.inr ⟨e, he, rfl⟩))]

/-- "Each name has one type in the two acts": then the types of the names in the acts of the full texts are
kept from
contract to contract.  `ty` is of the parents alone; the field `ty_keep` is of each contract inherited from. -/
theorem ty_keep_of {V : ι → Key → Set Var}
    (hV : ∀ T S, Λ.Inh T S → ∀ k ∈ X.dom S, V S k ⊆ V T k) (hX : IsFullText Λ X)
    (ty : ∀ T, ∀ i ∈ Λ.parents T, ∀ k ∈ X.dom i, ∀ x ∈ V i k, (X.act T k).ty x = (X.act i k).ty x)
    {T S : ι} (h : Λ.Inh T S) : ∀ k ∈ X.dom S, ∀ x ∈ V S k, (X.act T k).ty x = (X.act S k).ty x := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact ty _ _ h
  | head h h' ih =>
    intro k hk x hx
    rw [ty _ _ h k (dom_mono hX h' hk) x (hV _ _ h' k hk hx), ih k hk x hx]

end Grassroots.Calculus
