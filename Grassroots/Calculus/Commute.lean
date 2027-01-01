/-
Grassroots Contracts Calculus, Section 4.2: Definition (Operations of a contract) and Proposition (The
operations commute).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, branch revision, commit 05102100,
sections/01c2-english-operations.tex.
-/
import Grassroots.Calculus.FullText

namespace Grassroots.Calculus

variable {TS : TypeSystem}

/-! ## The predicates of `T` -/

theorem Pred.own_own {A B : Set String} {T T' : String} (hB : B ⊆ A) (hT : T' ∈ A) (φ : Pred) :
    (φ.own B T').own A T = φ.own A T := by
  cases φ with
  | person => rfl
  | undertake => rfl
  | decl U n =>
    by_cases h : U ∈ B
    · simp [Pred.own, h, hT, hB h]
    · simp [Pred.own, h]

theorem Pred.own_person {A : Set String} {T : String} {φ : Pred} :
    φ.own A T = Pred.person ↔ φ = Pred.person := by
  cases φ with
  | person => simp [Pred.own]
  | undertake => simp [Pred.own]
  | decl U n =>
    simp only [Pred.own]
    split <;> simp

variable {ι : Type} (Λ : Lang TS ι) (X : Texts TS ι)

/-- The canonical texts that are of no contract other than `T` and those that `T` inherits from. -/
def Lang.Own (T : ι) : Set String := {U | ∀ K, U = Λ.text K → Λ.Inh T K ∨ K = T}

/-- A literal with the predicates of `T`: a predicate of a contract that `T` inherits from, and of a
contract between the operations, is in `T` the predicate of `T` of the same name. -/
noncomputable def Lang.rd (T : ι) : BLit → BLit := ownLit (Λ.Own T) (Λ.text T)

/-- The parts of an implication, with the predicates of `T`. -/
noncomputable def Lang.view (T : ι) (C : Imp TS) : Parts BLit BLit := C.parts.map (Λ.rd T) (Λ.rd T)

variable {Λ X}

theorem Lang.rd_own {T : ι} {B : Set String} {T' : String} (hB : B ⊆ Λ.Own T) (hT : T' ∈ Λ.Own T)
    (l : BLit) : Λ.rd T (ownLit B T' l) = Λ.rd T l := by
  simp only [rd, ownLit, Pred.own_own hB hT]

theorem mapLits_parts (f : BLit → BLit) (C : Imp TS) : (C.mapLits f).parts = C.parts.map f f := by
  ext x <;> simp [Imp.parts, Imp.mapLits, Parts.map]

theorem Lang.view_own {T : ι} {B : Set String} {T' : String} (hB : B ⊆ Λ.Own T) (hT : T' ∈ Λ.Own T)
    (C : Imp TS) : Λ.view T (C.mapLits (ownLit B T')) = Λ.view T C := by
  rw [view, mapLits_parts, Parts.map_map]
  exact Parts.map_congr (fun l _ => rd_own hB hT l) fun l _ => rd_own hB hT l

theorem Parts.vars_map {p : Parts BLit BLit} {f : BLit → BLit} (h : ∀ l, (f l).agent = l.agent)
    (h' : ∀ l, (f l).atom.args = l.atom.args) : (p.map f f).vars = p.vars := by
  ext x
  constructor
  · rintro (hx | ⟨_, ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨l, Or.inl hl, by rwa [h, h'] at hx⟩
    · exact Or.inr ⟨l, Or.inr hl, by rwa [h, h'] at hx⟩
  · rintro (hx | ⟨l, hl | hl, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨_, Or.inl ⟨l, hl, rfl⟩, by rwa [h, h']⟩
    · exact Or.inr ⟨_, Or.inr ⟨l, hl, rfl⟩, by rwa [h, h']⟩

theorem Lang.vars_view (T : ι) (C : Imp TS) : (Λ.view T C).vars = C.vars := by
  rw [Imp.vars_parts, view]
  exact Parts.vars_map (fun _ => rfl) fun _ => rfl

theorem Lang.vars_own (B : Set String) (T' : String) (C : Imp TS) :
    (C.mapLits (ownLit B T')).vars = C.vars := by
  rw [Imp.vars_parts, Imp.vars_parts, mapLits_parts]
  exact Parts.vars_map (fun _ => rfl) fun _ => rfl

/-- The predicates that `T` has for those of the vocabulary of a contract that `T` inherits from. -/
theorem Lang.Wf.own_lex (hW : Λ.Wf X) (T : ι) {S : ι} {s : Phrase} (hs : (Λ.lex S).Has s) :
    ((Λ.lex S).pred s).own {U | ∃ K, Λ.Inh T K ∧ U = Λ.text K} (Λ.text T) =
      ((Λ.lex S).pred s).own (Λ.Own T) (Λ.text T) := by
  cases h : (Λ.lex S).pred s with
  | person => rfl
  | undertake => rfl
  | decl U n =>
    obtain ⟨K, rfl⟩ := hW.pred S s hs U n h
    by_cases h1 : Λ.Inh T K
    · have h2 : Λ.text K ∈ Λ.Own T := fun K' e => hW.text_inj _ _ e ▸ Or.inl h1
      have h3 : Λ.text K ∈ {U | ∃ K, Λ.Inh T K ∧ U = Λ.text K} := ⟨K, h1, rfl⟩
      simp only [Pred.own, h2, h3, ite_true]
    · have h3 : Λ.text K ∉ {U | ∃ K, Λ.Inh T K ∧ U = Λ.text K} := by
        rintro ⟨K', h4, e⟩
        exact h1 (hW.text_inj _ _ e ▸ h4)
      by_cases h2 : K = T
      · subst h2
        simp only [Pred.own, h3, ite_false]
        split <;> rfl
      · have h4 : Λ.text K ∉ Λ.Own T := fun h => (h K rfl).elim h1 h2
        simp only [Pred.own, h3, h4, ite_false]

/-! ## The full text -/

theorem Parts.map_all {α β γ δ : Type} (f : α → γ) (g : β → δ) (s : Set (Parts α β)) :
    (Parts.all s).map f g = Parts.all ((Parts.map f g) '' s) := by
  apply Parts.Sub.antisymm
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, ⟨p, hp, hx⟩, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, ⟨x, hx, rfl⟩⟩
    · rintro _ ⟨x, ⟨p, hp, hx⟩, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, ⟨x, hx, rfl⟩⟩
    · rintro x ⟨p, hp, hx⟩; exact ⟨_, ⟨p, hp, rfl⟩, hx⟩
  · apply Parts.all_sub
    rintro _ ⟨p, hp, rfl⟩
    exact (Parts.sub_all hp).map f g

theorem Parts.all_eq {α β : Type} {s : Set (Parts α β)} {q : Parts α β} (h : ∀ p ∈ s, p = q)
    (hs : s.Nonempty) : Parts.all s = q := by
  obtain ⟨p, hp⟩ := hs
  exact Parts.Sub.antisymm (Parts.all_sub fun p hp => h p hp ▸ Parts.Sub.refl _)
    (h p hp ▸ Parts.sub_all hp)

/-- The acts of `T₁, …, Tₖ` of one origin, as one act in the phrases of `T`. -/
def Lang.PA (Λ : Lang TS ι) (X : Texts TS ι) (T : ι) (k : Key) : Parts Effect Condition :=
  Parts.all (Λ.fromParents X T k)

section
variable (hX : IsFullText Λ X) (hW : Λ.Wf X)
include hX

theorem dom_inh {T S : ι} (h : Λ.Inh T S) {k : Key} (hk : k ∈ X.dom S) :
    ∃ i ∈ Λ.parents T, k ∈ X.dom i := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact ⟨S, h, hk⟩
  | head h _ ih => exact ⟨_, h, (hX.dom _ k).2 (Or.inl ih)⟩

theorem dom_mono {T S : ι} (h : Λ.Inh T S) {k : Key} (hk : k ∈ X.dom S) : k ∈ X.dom T :=
  (hX.dom T k).2 (Or.inl (dom_inh hX h hk))

include hW

omit hX in
theorem tr_tr {T T' S : ι} (h : Λ.Inh T T') (h' : Λ.Inh T' S) {k : Key} (hk : k ∈ X.dom S)
    {p : Parts Effect Condition} (hp : ∀ f, p.Facts f → (X.act S k).Facts f) :
    X.tr T S k p = X.tr T T' k (X.tr T' S k p) := by
  rw [Texts.tr, Texts.tr, Texts.tr, Parts.map_map]
  refine Parts.map_congr (fun e he => ?_) fun e he => ?_
  · simp only [Function.comp_apply, hW.coherent T T' S h h' k hk _ (hp _ (Or.inl ⟨e, he, rfl⟩))]
  · simp only [Function.comp_apply, hW.coherent T T' S h h' k hk _ (hp _ (Or.inr ⟨e, he, rfl⟩))]

theorem origin_inh {T S : ι} (h : Λ.Inh T S) {k : Key} (hk : k ∈ X.dom S) :
    (X.act T k).origin = X.tr T S k (X.act S k).origin ∧ (X.act T k).one = (X.act S k).one := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact hX.origin_parent _ _ h k hk
  | head h h' ih =>
    obtain ⟨h1, h2⟩ := hX.origin_parent _ _ h k (dom_mono hX h' hk)
    rw [h1, h2, ih.1, ← tr_tr hW (.single h) h' hk fun f hf => Or.inr hf]
    exact ⟨rfl, ih.2⟩

theorem absorb {T S : ι} (h : Λ.Inh T S) {k : Key} (hk : k ∈ X.dom S) :
    (X.tr T S k (X.act S k).parts).Sub (Λ.PA X T k) := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact Parts.sub_all ⟨S, h, hk, rfl⟩
  | head h h' ih =>
    rename_i T T'
    have hd := dom_mono hX h' hk
    rw [tr_tr hW (.single h) h' hk fun f hf => Or.inl hf]
    refine Parts.Sub.trans (Parts.Sub.map ?_ _ _) (Parts.sub_all ⟨T', h, hd, rfl⟩)
    refine ih.trans ?_
    rw [hX.parts T' k hd]
    exact Parts.all_sub fun p hp => Parts.sub_all (Or.inl hp)

end

end Grassroots.Calculus
