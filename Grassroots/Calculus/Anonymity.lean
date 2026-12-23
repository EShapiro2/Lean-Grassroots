/-
Grassroots Contracts Calculus, Section 5 and Appendix A: Proposition (No privileged agent).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Observations
import Mathlib.Logic.Equiv.Defs

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-! ## "Apply `σ` to the agents of ground terms, atoms, local states, configurations, volitions
and states." -/

/-- An atom with its leaves renamed. -/
def mapAtom {α β : Type} (f : α → β) (a : Atom (Tm α)) : Atom (Tm β) :=
  ⟨a.pred, a.args.map (Tm.map f)⟩

theorem list_map_cancel {α β : Type} {f : α → β} {g : β → α} (h : ∀ x, g (f x) = x)
    (l : List α) : (l.map f).map g = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, h, ih]

theorem mapAtom_cancel {α β : Type} {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a)
    (a : Atom (Tm α)) : mapAtom g (mapAtom f a) = a := by
  cases a
  simp only [mapAtom, list_map_cancel (Tm.map_cancel h)]

theorem mapAtom_injective {α β : Type} {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a) :
    Function.Injective (mapAtom f : Atom (Tm α) → Atom (Tm β)) :=
  Function.LeftInverse.injective (g := mapAtom g) (mapAtom_cancel h)

@[simp] theorem mapAtom_undertake {α β : Type} (f : α → β) (T : String) :
    mapAtom f (undertakeAtom T : Atom (Tm α)) = undertakeAtom T := by
  simp [mapAtom, undertakeAtom, textTm, Tm.map]

/-- A literal of a head of a ground instance, under `σ`. -/
def permLit (σ : Ag → Ag) (l : GLit Ag) : GLit Ag := ⟨l.neg, σ l.agent, mapAtom σ l.atom⟩

/-- A literal of a body of a ground instance, under `σ`. -/
def permBLit (σ : Ag → Ag) (l : PLit Ag) : PLit Ag :=
  ⟨l.neg, σ l.agent, mapAtom (Option.map σ) l.atom⟩

theorem permLit_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (l : GLit Ag) :
    permLit τ (permLit σ l) = l := by
  cases l
  simp only [permLit, h, mapAtom_cancel h]

theorem permLit_injective {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) :
    Function.Injective (permLit σ : GLit Ag → GLit Ag) :=
  Function.LeftInverse.injective (g := permLit τ) (permLit_cancel h)

/-- "Let `g` be a ground instance of an implication.  Then `σ ∘ g` is a ground instance of
it." -/
def Act.perm (σ : Ag → Ag) (a : Act TS Ag) : Act TS Ag :=
  ⟨a.contract, a.imp, fun x => Tm.map σ (a.val x)⟩

theorem Act.perm_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (a : Act TS Ag) :
    (a.perm σ).perm τ = a := by
  cases a
  simp only [Act.perm, Tm.map_cancel h]

/-- A configuration under `σ`: the local state of `σ(p)` is the local state of `p` under `σ`. -/
def permConf (σ : Equiv.Perm Ag) (c : Config Ag) : Config Ag :=
  fun p => mapAtom σ '' c (σ.symm p)

/-- A volition under `σ`. -/
def Volition.perm (σ : Ag → Ag) (i : Volition Ag) : Volition Ag :=
  ⟨σ '' i.parts, permLit σ '' i.head⟩

theorem Volition.perm_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (i : Volition Ag) :
    (i.perm σ).perm τ = i := by
  cases i
  simp only [Volition.perm, Set.image_image, h, permLit_cancel h, Set.image_id']

theorem Volition.perm_injective {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) :
    Function.Injective (Volition.perm σ : Volition Ag → Volition Ag) :=
  Function.LeftInverse.injective (g := Volition.perm τ) (Volition.perm_cancel h)

/-- A will under `σ`. -/
def permWill (σ : Ag → Ag) (x : Ag × Volition Ag) : Ag × Volition Ag := (σ x.1, x.2.perm σ)

theorem permWill_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (x : Ag × Volition Ag) :
    permWill τ (permWill σ x) = x := by
  cases x
  simp only [permWill, h, Volition.perm_cancel h]

theorem permWill_injective {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) :
    Function.Injective (permWill σ : Ag × Volition Ag → Ag × Volition Ag) :=
  Function.LeftInverse.injective (g := permWill τ) (permWill_cancel h)

/-- A state under `σ`. -/
def State.perm (σ : Equiv.Perm Ag) (s : State Ag) : State Ag :=
  ⟨permConf σ s.conf, permWill σ '' s.wills⟩

/-- A label under `σ`. -/
def Label.perm (σ : Ag → Ag) : Label TS Ag → Label TS Ag
  | .will p i => .will (σ p) (i.perm σ)
  | .unwill p i => .unwill (σ p) (i.perm σ)
  | .act a => .act (a.perm σ)

theorem Label.perm_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (l : Label TS Ag) :
    (l.perm σ).perm τ = l := by
  cases l <;> simp only [Label.perm, h, Volition.perm_cancel h, Act.perm_cancel h]

theorem permConf_cancel {σ τ : Equiv.Perm Ag} (h : ∀ a, τ (σ a) = a) (c : Config Ag) :
    permConf τ (permConf σ c) = c := by
  funext p
  have h1 : τ.symm p = σ p := by
    rw [Equiv.symm_apply_eq]
    exact (h p).symm
  simp only [permConf, Set.image_image, mapAtom_cancel h, Set.image_id', h1,
    Equiv.symm_apply_apply]

theorem State.perm_cancel {σ τ : Equiv.Perm Ag} (h : ∀ a, τ (σ a) = a) (s : State Ag) :
    (s.perm σ).perm τ = s := by
  cases s
  simp only [State.perm, permConf_cancel h, Set.image_image, permWill_cancel h, Set.image_id']

theorem State.perm_initial (σ : Equiv.Perm Ag) :
    (State.initial : State Ag).perm σ = State.initial := by
  simp only [State.perm, State.initial, Set.image_empty, State.mk.injEq, and_true]
  funext p
  simp only [permConf, Set.image_empty]

/-! ## The ground instance `σ ∘ g` -/

section ActFacts
variable {W : World TS Ag} (σ : Ag → Ag) {a : Act TS Ag} (hf : a.imp.Form) (ht : a.WellTyped W)
include hf ht

theorem Act.perm_agentOf {x : Var} (hx : x ∈ a.imp.agents) :
    W.agentOf (Tm.map σ (a.val x)) = σ (W.agentOf (a.val x)) := by
  obtain ⟨p, hp⟩ : ∃ p, a.val x = Tm.leaf p := ⟨_, Act.val_agent hf ht hx⟩
  simp [hp, Tm.map]

/-- "The literals of `σ ∘ g` are those of `g` under `σ`." -/
theorem Act.perm_head : (a.perm σ).head W = (a.head W).map (permLit σ) := by
  simp only [Act.head, List.map_map]
  show List.map ((a.perm σ).headLit W) a.imp.head = _
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp, Act.headLit, permLit, mapAtom, Act.perm, List.map_map, Lit.mk.injEq,
    Atom.mk.injEq, true_and]
  refine ⟨Act.perm_agentOf σ hf ht (Or.inl ⟨l, hl, rfl⟩), ?_⟩
  exact List.map_congr_left (fun t _ => (Tm.map_bind σ a.val t).symm)

theorem Act.perm_body : (a.perm σ).body W = (a.body W).map (permBLit σ) := by
  simp only [Act.body, List.map_map]
  show List.map ((a.perm σ).bodyLit W) a.imp.body = _
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp, Act.bodyLit, permBLit, mapAtom, Act.perm, List.map_map, Lit.mk.injEq,
    Atom.mk.injEq, true_and]
  refine ⟨Act.perm_agentOf σ hf ht (Or.inr ⟨l, hl, rfl⟩), ?_⟩
  apply List.map_congr_left
  intro t _
  show Tm.bind (bodyVal fun x => Tm.map σ (a.val x)) t =
    Tm.map (Option.map σ) (Tm.bind (bodyVal a.val) t)
  rw [Tm.map_bind]
  congr 1
  funext o
  cases o with
  | none => simp [bodyVal, Tm.map]
  | some x => simp [bodyVal, Tm.map_map]

theorem Act.perm_participants : (a.perm σ).participants W = σ '' a.participants W := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (Act.perm_agentOf σ hf ht hx).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, Act.perm_agentOf σ hf ht hx⟩

theorem Act.perm_guards : (a.perm σ).guards W = σ '' a.guards W := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (Act.perm_agentOf σ hf ht (hf.2.1 x hx)).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, Act.perm_agentOf σ hf ht (hf.2.1 x hx)⟩

theorem Act.perm_created : (a.perm σ).created W = σ '' a.created W := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (Act.perm_agentOf σ hf ht hx.2.1).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, Act.perm_agentOf σ hf ht hx.2.1⟩

/-- "The volition and the guards of `σ ∘ g` are those of `g` under `σ`." -/
theorem Act.perm_volition : (a.perm σ).volition W = (a.volition W).perm σ := by
  simp only [Act.volition, Volition.perm, Act.perm_participants σ hf ht, Act.perm_head σ hf ht]
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]

end ActFacts

/-! ## The permutation -/

/-- "Let `σ` be a permutation of `Π` that maps the persons onto the persons and under which the
computable predicates of the contracts of `𝒢` are invariant."  A term is a well-typed value of a
type if and only if it is one under `σ`.
Difference: reading.  Decision 51. -/
structure World.Invariant (W : World TS Ag) (𝒢 : Set (Contract TS)) (σ : Equiv.Perm Ag) :
    Prop where
  person : ∀ p, W.person (σ p) ↔ W.person p
  comp : ∀ p (a : GAtom Ag), (sig 𝒢).computable a.pred →
    (W.compTrue (σ p) (mapAtom σ a) ↔ W.compTrue p a)
  typed : ∀ t τ, W.hasType (Tm.map σ t) τ ↔ W.hasType t τ

section Perm
variable {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag} (σ : Equiv.Perm Ag)

theorem s_cancel : ∀ a, σ.symm (σ a) = a := σ.symm_apply_apply
theorem s_cancel' : ∀ a, σ (σ.symm a) = a := σ.apply_symm_apply

theorem World.Invariant.symm (hσ : W.Invariant 𝒢 σ) : W.Invariant 𝒢 σ.symm where
  person := by
    intro p
    have := hσ.person (σ.symm p)
    rw [σ.apply_symm_apply] at this
    exact this.symm
  comp := by
    intro p a hc
    have := hσ.comp (σ.symm p) (mapAtom σ.symm a) hc
    rw [σ.apply_symm_apply, mapAtom_cancel (s_cancel' σ)] at this
    exact this.symm
  typed := by
    intro t τ
    have := hσ.typed (Tm.map σ.symm t) τ
    rw [Tm.map_cancel (s_cancel' σ)] at this
    exact this.symm

theorem mapAtom_surjective (a : GAtom Ag) : ∃ a0 : GAtom Ag, mapAtom σ a0 = a :=
  ⟨mapAtom σ.symm a, mapAtom_cancel (s_cancel' σ) a⟩

theorem mem_permConf {c : Config Ag} {p : Ag} {a : GAtom Ag} :
    mapAtom σ a ∈ permConf σ c (σ p) ↔ a ∈ c p := by
  simp only [permConf, Equiv.symm_apply_apply]
  exact (mapAtom_injective (s_cancel σ)).mem_set_image

theorem opt_cancel : ∀ o : Option Ag, Option.map σ.symm (Option.map σ o) = o := by
  intro o
  cases o <;> simp

theorem mem_model_perm (hσ : W.Invariant 𝒢 σ) (S : Sig) (c : Config Ag) (p : Ag) (a : GAtom Ag) :
    mapAtom σ a ∈ model W S (permConf σ c) (σ p) ↔ a ∈ model W S c p := by
  simp only [model, Set.mem_ofPred_eq, mem_permConf, hσ.person]
  have h1 : (mapAtom σ a).args = [Tm.leaf (σ p)] ↔ a.args = [Tm.leaf p] := by
    have : (mapAtom σ a).args = List.map (Tm.map σ) [Tm.leaf p] ↔ a.args = [Tm.leaf p] :=
      (List.map_injective_iff.2 (Tm.map_injective (s_cancel σ))).eq_iff
    simpa [Tm.map] using this
  have h2 : (mapAtom σ a).args = [] ↔ a.args = [] := List.map_eq_nil_iff
  rw [h1, h2]
  rfl

theorem Atom.IsInstance.map (f : Ag → Ag) {s : Atom (Tm (Option Ag))} {a : GAtom Ag}
    (h : Atom.IsInstance s a) : Atom.IsInstance (mapAtom (Option.map f) s) (mapAtom f a) := by
  refine ⟨h.1, ?_⟩
  simp only [mapAtom, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.2.imp (fun _ _ h => Tm.IsInstance.map f h)

theorem Atom.isInstance_perm_iff {s : Atom (Tm (Option Ag))} {a : GAtom Ag} :
    Atom.IsInstance (mapAtom (Option.map σ) s) (mapAtom σ a) ↔ Atom.IsInstance s a := by
  constructor
  · intro h
    have := h.map σ.symm
    rwa [mapAtom_cancel (opt_cancel σ), mapAtom_cancel (s_cancel σ)] at this
  · exact fun h => h.map σ

/-- "The body of `g` holds in `c` exactly if the body of `σ ∘ g` holds in `σ(c)`, the computable
predicates, the atoms of reflexive predicates and the persons being invariant." -/
theorem trueAt_perm (hσ : W.Invariant 𝒢 σ) (c : Config Ag) (p : Ag)
    (s : Atom (Tm (Option Ag))) :
    TrueAt W (sig 𝒢) (permConf σ c) (σ p) (mapAtom (Option.map σ) s) ↔
      TrueAt W (sig 𝒢) c p s := by
  unfold TrueAt
  have hp : (mapAtom (Option.map σ) s).pred = s.pred := rfl
  rw [hp]
  apply or_congr
  · apply and_congr Iff.rfl
    constructor
    · rintro ⟨a', ha', hi⟩
      obtain ⟨a, rfl⟩ := mapAtom_surjective σ a'
      exact ⟨a, (mem_model_perm σ hσ _ c p a).1 ha', (Atom.isInstance_perm_iff σ).1 hi⟩
    · rintro ⟨a, ha, hi⟩
      exact ⟨mapAtom σ a, (mem_model_perm σ hσ _ c p a).2 ha, (Atom.isInstance_perm_iff σ).2 hi⟩
  · apply and_congr_right
    intro hcomp
    have hmm : ∀ t : Tm Ag, Tm.map (Option.map σ) (Tm.map some t) = Tm.map some (Tm.map σ t) := by
      intro t
      rw [Tm.map_map, Tm.map_map]
      rfl
    constructor
    · rintro ⟨a', hpa, hargs, htrue⟩
      obtain ⟨a, rfl⟩ := mapAtom_surjective σ a'
      have hpa' : a.pred = s.pred := hpa
      refine ⟨a, hpa', ?_, (hσ.comp p a (hpa' ▸ hcomp)).1 htrue⟩
      apply List.map_injective_iff.2 (Tm.map_injective (opt_cancel σ))
      have : (mapAtom (Option.map σ) s).args = s.args.map (Tm.map (Option.map σ)) := rfl
      rw [← this, hargs]
      simp only [mapAtom, List.map_map]
      exact List.map_congr_left (fun t _ => (hmm t).symm)
    · rintro ⟨a, hpa, hargs, htrue⟩
      refine ⟨mapAtom σ a, hpa, ?_, (hσ.comp p a (hpa ▸ hcomp)).2 htrue⟩
      simp only [mapAtom, hargs, List.map_map]
      exact List.map_congr_left (fun t _ => hmm t)

theorem holds_perm (hσ : W.Invariant 𝒢 σ) (c : Config Ag) (b : List (PLit Ag)) :
    Holds W (sig 𝒢) (permConf σ c) (b.map (permBLit σ)) ↔ Holds W (sig 𝒢) c b := by
  simp only [Holds, List.forall_mem_map]
  apply forall₂_congr
  intro l _
  exact and_congr (imp_congr Iff.rfl (trueAt_perm σ hσ c l.agent l.atom))
    (imp_congr Iff.rfl (not_congr (trueAt_perm σ hσ c l.agent l.atom)))

theorem changes_perm (c : Config Ag) (l : GLit Ag) :
    Changes (permConf σ c) (permLit σ l) ↔ Changes c l := by
  simp only [Changes, permLit, mem_permConf]

theorem permLit_mem_map {l : GLit Ag} {h : List (GLit Ag)} :
    permLit σ l ∈ h.map (permLit σ) ↔ l ∈ h :=
  List.mem_map_of_injective (permLit_injective (s_cancel σ))

/-- "The head of `σ ∘ g` produces `σ(c′)` from `σ(c)` if the head of `g` produces `c′` from
`c`." -/
theorem produce_perm (c : Config Ag) (h : List (GLit Ag)) :
    produce (permConf σ c) (h.map (permLit σ)) = permConf σ (produce c h) := by
  funext p'
  obtain ⟨p, rfl⟩ := σ.surjective p'
  ext s'
  obtain ⟨s, rfl⟩ := mapAtom_surjective σ s'
  have h1 : (⟨true, σ p, mapAtom σ s⟩ : GLit Ag) = permLit σ ⟨true, p, s⟩ := rfl
  have h2 : (⟨false, σ p, mapAtom σ s⟩ : GLit Ag) = permLit σ ⟨false, p, s⟩ := rfl
  show (_ ∧ _) ∨ _ ↔ mapAtom σ s ∈ permConf σ (produce c h) (σ p)
  rw [h1, h2, permLit_mem_map, permLit_mem_map, mem_permConf, mem_permConf]
  rfl

theorem undertaken_perm (c : Config Ag) (p : Ag) (T : String) :
    Undertaken (permConf σ c) (σ p) T ↔ Undertaken c p T := by
  unfold Undertaken
  have h := mem_permConf σ (c := c) (p := p) (a := undertakeAtom T)
  rwa [mapAtom_undertake] at h

theorem undertakes_perm {a : Act TS Ag} (hf : a.imp.Form) (ht : a.WellTyped W) (p : Ag)
    (T : String) : (a.perm σ).Undertakes W (σ p) T ↔ a.Undertakes W p T := by
  unfold Act.Undertakes
  rw [Act.perm_head σ hf ht]
  have : (⟨false, σ p, undertakeAtom T⟩ : GLit Ag) = permLit σ ⟨false, p, undertakeAtom T⟩ := by
    simp only [permLit, mapAtom_undertake]
  rw [this]
  exact permLit_mem_map σ

/-! ## Ready, acts and transitions under `σ` -/

variable (hS : ContractSet.WellFormed 𝒢) (hσ : W.Invariant 𝒢 σ)
include hS hσ

theorem Ready.perm {c : Config Ag} {a : Act TS Ag} (ha : a.IsAct W 𝒢) (h : Ready W 𝒢 c a) :
    Ready W 𝒢 (permConf σ c) (a.perm σ) := by
  have hf := ha.impIn.form hS ha.mem
  have ht := ha.wellTyped
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Act.perm_body σ hf ht]
    exact (holds_perm σ hσ c _).2 h.body
  · rw [Act.perm_head σ hf ht]
    intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact (changes_perm σ c l0).2 (h.changes l0 hl0)
  · intro p' hp'
    rw [Act.perm_participants σ hf ht] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    show Undertaken _ (σ p) a.contract.text ∨ (a.perm σ).Undertakes W (σ p) a.contract.text
    rw [undertaken_perm, undertakes_perm σ hf ht]
    exact h.r2 p hp
  · intro p' hp'
    rw [Act.perm_created σ hf ht] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    obtain ⟨h1, h2⟩ := h.r3 p hp
    refine ⟨fun hpers => h1 ((hσ.person p).1 hpers), ?_⟩
    simp only [permConf, Equiv.symm_apply_apply, h2, Set.image_empty]
  · intro p' T hu K hK hKT
    obtain ⟨p, rfl⟩ := σ.surjective p'
    rw [undertakes_perm σ hf ht] at hu
    obtain ⟨h1, h2⟩ := h.r4 p T hu K hK hKT
    refine ⟨?_, ?_⟩
    · intro T' hT'
      rw [undertaken_perm, undertakes_perm σ hf ht]
      exact h1 T' hT'
    · intro hg hc
      rw [Act.perm_guards σ hf ht] at hg
      rw [Act.perm_created σ hf ht] at hc
      obtain ⟨h3, h4⟩ := h2 (fun hp => hg ⟨p, hp, rfl⟩) (fun hp => hc ⟨p, hp, rfl⟩)
      exact ⟨fun hpers => h3 ((hσ.person p).1 hpers),
        (undertaken_perm σ c p a.contract.text).2 h4⟩

omit hS in
theorem Act.IsAct.perm {a : Act TS Ag} (h : a.IsAct W 𝒢) : (a.perm σ).IsAct W 𝒢 where
  mem := h.mem
  impIn := h.impIn
  wellTyped := fun x => (hσ.typed _ _).2 (h.wellTyped x)
  proper := by
    intro x hx y hy tx ty hxy heq
    exact h.proper x hx y hy tx ty hxy (Tm.map_injective (s_cancel σ) heq)

theorem IsVolition.perm {i : Volition Ag} (h : IsVolition W 𝒢 i) :
    IsVolition W 𝒢 (i.perm σ) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a.perm σ, ha.perm σ hσ, Act.perm_volition σ (ha.impIn.form hS ha.mem) ha.wellTyped⟩

omit hS hσ in
theorem Volition.Over.perm {i : Volition Ag} (h : i.Over P) : (i.perm σ).Over (σ '' P) := by
  refine ⟨Set.image_mono h.1, ?_⟩
  rintro _ ⟨l, hl, rfl⟩ t ht q hq
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
  obtain ⟨a, ha, rfl⟩ := Tm.occurs_map.1 hq
  exact ⟨a, h.2 l hl t0 ht0 a ha, rfl⟩

theorem MayBeTaken.perm {s : State Ag} {a : Act TS Ag} (h : MayBeTaken W 𝒢 P s a) :
    MayBeTaken W 𝒢 (σ '' P) (s.perm σ) (a.perm σ) := by
  have hf := h.isAct.impIn.form hS h.isAct.mem
  have ht := h.isAct.wellTyped
  refine ⟨h.isAct.perm σ hσ, ?_, h.ready.perm σ hS hσ h.isAct, ?_⟩
  · rw [Act.perm_participants σ hf ht]
    exact Set.image_mono h.parts
  · intro q' hq'
    rw [Act.perm_guards σ hf ht] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    rw [Act.perm_volition σ hf ht]
    exact ⟨(q, a.volition W), h.willed q hq, rfl⟩

/-- "A state `e` of `𝒢` over `P` has a transition to `e′` by a rule exactly if `σ(e)`, a state of
`𝒢` over `σ(P)`, has a transition to `σ(e′)` by that rule." -/
theorem Step.perm {s s' : State Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s') :
    Step W 𝒢 (σ '' P) (s.perm σ) (l.perm σ) (s'.perm σ) := by
  cases h with
  | @will c w p i hi ho hp pers hn =>
    show Step W 𝒢 _ ⟨permConf σ c, permWill σ '' w⟩ (.will (σ p) (i.perm σ))
      ⟨permConf σ c, permWill σ '' insert (p, i) w⟩
    rw [Set.image_insert_eq]
    refine Step.will (hi.perm σ hS hσ) (ho.perm σ) ⟨p, hp, rfl⟩ ((hσ.person p).2 pers) ?_
    exact fun hmem => hn ((permWill_injective (s_cancel σ)).mem_set_image.1 hmem)
  | @unwill c w p i hm =>
    show Step W 𝒢 _ ⟨permConf σ c, permWill σ '' w⟩ (.unwill (σ p) (i.perm σ))
      ⟨permConf σ c, permWill σ '' (w \ {(p, i)})⟩
    rw [Set.image_sdiff (permWill_injective (s_cancel σ)), Set.image_singleton]
    exact Step.unwill (Set.mem_image_of_mem _ hm)
  | @act s a hm =>
    have hf := hm.isAct.impIn.form hS hm.isAct.mem
    have ht := hm.isAct.wellTyped
    have hst : (⟨produce s.conf (a.head W), {x ∈ s.wills | x.2 ≠ a.volition W}⟩ :
        State Ag).perm σ =
        ⟨produce (s.perm σ).conf ((a.perm σ).head W),
          {x ∈ (s.perm σ).wills | x.2 ≠ (a.perm σ).volition W}⟩ := by
      simp only [State.perm, Act.perm_head σ hf ht, produce_perm, Act.perm_volition σ hf ht,
        State.mk.injEq, true_and]
      ext x'
      constructor
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun heq => hne (Volition.perm_injective (s_cancel σ) heq)⟩
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        exact ⟨x, ⟨hx, fun heq => hne (by simp only [permWill, heq])⟩, rfl⟩
    rw [hst]
    exact Step.act (hm.perm σ hS hσ)

/-- "Hence `σ` carries the runs of `𝒢` over `P` to the runs of `𝒢` over `σ(P)`." -/
def Run.perm (r : Run W 𝒢 P) : Run W 𝒢 (σ '' P) where
  state n := (r.state n).perm σ
  label n := (r.label n).map (Label.perm σ)
  init := by rw [r.init, State.perm_initial]
  step := by
    intro n l' hl
    obtain ⟨l, hl0, rfl⟩ := Option.map_eq_some_iff.1 hl
    exact (r.step n l hl0).perm σ hS hσ
  stop := by
    intro n hl
    have hl0 : r.label n = none := Option.map_eq_none_iff.1 hl
    obtain ⟨h1, h2⟩ := r.stop n hl0
    exact ⟨by rw [h1], by rw [h2]; rfl⟩

omit hS hσ in
theorem image_symm_image : σ.symm '' (σ '' P) = P := by
  rw [Set.image_image]
  simp only [Equiv.symm_apply_apply, Set.image_id']

/-- "A volition `i` is enabled in `e` exactly if `σ(i)` is enabled in `σ(e)`, so `σ` carries the
correct runs to the correct runs." -/
theorem Run.perm_correct (r : Run W 𝒢 P) (hc : r.Correct) : (r.perm σ hS hσ).Correct := by
  rintro ⟨i', n, hen, hnt⟩
  apply hc
  refine ⟨i'.perm σ.symm, n, ?_, ?_⟩
  · intro m hm
    obtain ⟨a', hv, hmt⟩ := hen m hm
    have hf := hmt.isAct.impIn.form hS hmt.isAct.mem
    have ht := hmt.isAct.wellTyped
    have hmt' := MayBeTaken.perm σ.symm hS (hσ.symm σ) hmt
    rw [image_symm_image] at hmt'
    have hst : ((r.perm σ hS hσ).state m).perm σ.symm = r.state m :=
      State.perm_cancel (s_cancel σ) (r.state m)
    rw [hst] at hmt'
    refine ⟨a'.perm σ.symm, ?_, hmt'⟩
    rw [Act.perm_volition σ.symm hf ht, hv]
  · intro m hm a hta hv
    have ha := (r.mayBeTaken hta).isAct
    refine hnt m hm (a.perm σ) ?_ ?_
    · show (r.label m).map (Label.perm σ) = some (.act (a.perm σ))
      rw [hta]
      rfl
    · rw [Act.perm_volition σ (ha.impIn.form hS ha.mem) ha.wellTyped, hv,
        Volition.perm_cancel (s_cancel' σ)]

/-- A run of `𝒢` over a set, as a run over an equal set. -/
def Run.castP {P' : Set Ag} (h : P = P') (r : Run W 𝒢 P) : Run W 𝒢 P' where
  state := r.state
  label := r.label
  init := r.init
  step := by subst h; exact r.step
  stop := r.stop

omit hS hσ in
theorem Run.castP_correct {P' : Set Ag} (h : P = P') (r : Run W 𝒢 P) (hc : r.Correct) :
    (r.castP h).Correct := by
  subst h
  exact hc

/-- Proposition (No privileged agent).  "The permutation `σ` carries the runs of `𝒢` over `P` to
the runs of `𝒢` over `σ(P)`, and the correct runs to the correct runs."  Each run of `𝒢` over
`P` is carried to a run of `𝒢` over `σ(P)`.
Difference: widening, reading.  Decisions 15, 51.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `hσ` is the condition on
`σ`, by decision 51.  The run `r'` has the states and the labels of `r` under `σ`; it is a run of
`𝒢` over `σ(P)`, and it is correct if `r` is. -/
theorem no_privileged_agent (r : Run W 𝒢 P) :
    ∃ r' : Run W 𝒢 (σ '' P), (∀ n, r'.state n = (r.state n).perm σ) ∧
      (∀ n, r'.label n = (r.label n).map (Label.perm σ)) ∧ (r.Correct → r'.Correct) :=
  ⟨r.perm σ hS hσ, fun _ => rfl, fun _ => rfl, r.perm_correct σ hS hσ⟩

/-- Proposition (No privileged agent): each run of `𝒢` over `σ(P)` is a run of `𝒢` over `P`
under `σ`, and it is correct only if that run is.
"The permutation `σ` carries the runs of `𝒢` over `P` to the runs of `𝒢` over `σ(P)`, and the
correct runs to the correct runs."
Difference: widening, reading.  Decisions 15, 51.
Implies: The second part of decision 51: each run `r'` of `𝒢` over `σ(P)` has the states and the
labels of a run `r` of `𝒢` over `P` under `σ`, and `r` is correct if `r'` is.  With
`no_privileged_agent`, `σ` carries the runs of `𝒢` over `P` onto the runs of `𝒢` over `σ(P)`, and
the correct runs onto the correct runs. -/
theorem no_privileged_agent_onto (r' : Run W 𝒢 (σ '' P)) :
    ∃ r : Run W 𝒢 P, (∀ n, r'.state n = (r.state n).perm σ) ∧
      (∀ n, r'.label n = (r.label n).map (Label.perm σ)) ∧ (r'.Correct → r.Correct) := by
  refine ⟨(r'.perm σ.symm hS (hσ.symm σ)).castP (image_symm_image σ), ?_, ?_, ?_⟩
  · intro n
    show r'.state n = ((r'.state n).perm σ.symm).perm σ
    rw [State.perm_cancel (s_cancel' σ)]
  · intro n
    show r'.label n = ((r'.label n).map (Label.perm σ.symm)).map (Label.perm σ)
    rw [Option.map_map]
    cases h : r'.label n with
    | none => rfl
    | some l => simp only [Option.map_some, Function.comp, Label.perm_cancel (s_cancel' σ)]
  · intro hc
    exact Run.castP_correct _ _ (Run.perm_correct σ.symm hS (hσ.symm σ) r' hc)

end Perm

end Grassroots.Calculus
