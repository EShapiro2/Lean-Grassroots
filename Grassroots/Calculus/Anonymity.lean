/-
Grassroots Contracts Calculus, Section 5 and Appendix A: Proposition (No privileged agent).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 05102100,
sections/01d-grassroots.tex and sections/appendix-grassroots-proofs.tex.
-/
import Grassroots.Calculus.Observations
import Grassroots.Calculus.Same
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

/-- A literal of a ground instance, under `σ`. -/
def permLit (σ : Ag → Ag) (l : GLit Ag) : GLit Ag :=
  ⟨l.neg, σ l.agent, mapAtom (Option.map σ) l.atom⟩

theorem opt_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (o : Option Ag) :
    Option.map τ (Option.map σ o) = o := by
  cases o <;> simp [h]

theorem mapAtom_up (σ : Ag → Ag) (A : GAtom Ag) :
    mapAtom (Option.map σ) A.up = (mapAtom σ A).up := by
  simp only [mapAtom, Atom.up, List.map_map, Atom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, Tm.map_map]
  rfl

theorem mapAtom_setLast {α β : Type} (f : α → β) (a : Atom (Tm α)) (m : ℤ) :
    mapAtom f (a.setLast m) = (mapAtom f a).setLast m := by
  simp [mapAtom, Atom.setLast, List.map_dropLast, Tm.map]

theorem permLit_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (l : GLit Ag) :
    permLit τ (permLit σ l) = l := by
  cases l
  simp only [permLit, h, mapAtom_cancel (opt_cancel h)]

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
def Volition.perm (σ : Ag → Ag) (i : Volition TS Ag) : Volition TS Ag :=
  ⟨i.named, σ '' i.parts, permLit σ '' i.head⟩

theorem Volition.perm_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (i : Volition TS Ag) :
    (i.perm σ).perm τ = i := by
  cases i
  simp only [Volition.perm, Set.image_image, h, permLit_cancel h, Set.image_id']

theorem Volition.perm_injective {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) :
    Function.Injective (Volition.perm σ : Volition TS Ag → Volition TS Ag) :=
  Function.LeftInverse.injective (g := Volition.perm τ) (Volition.perm_cancel h)

/-- A will under `σ`. -/
def permWill (σ : Ag → Ag) (x : Ag × Volition TS Ag) : Ag × Volition TS Ag := (σ x.1, x.2.perm σ)

theorem permWill_cancel {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (x : Ag × Volition TS Ag) :
    permWill τ (permWill σ x) = x := by
  cases x
  simp only [permWill, h, Volition.perm_cancel h]

theorem permWill_injective {σ τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) :
    Function.Injective (permWill σ : Ag × Volition TS Ag → Ag × Volition TS Ag) :=
  Function.LeftInverse.injective (g := permWill τ) (permWill_cancel h)

/-- A state under `σ`. -/
def State.perm (σ : Equiv.Perm Ag) (s : State TS Ag) : State TS Ag :=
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

theorem State.perm_cancel {σ τ : Equiv.Perm Ag} (h : ∀ a, τ (σ a) = a) (s : State TS Ag) :
    (s.perm σ).perm τ = s := by
  cases s
  simp only [State.perm, permConf_cancel h, Set.image_image, permWill_cancel h, Set.image_id']

theorem State.perm_initial (σ : Equiv.Perm Ag) :
    (State.initial : State TS Ag).perm σ = State.initial := by
  simp only [State.perm, State.initial, Set.image_empty, State.mk.injEq, and_true]
  funext p
  simp only [permConf, Set.image_empty]

/-! ## The ground instance `σ ∘ g` -/

section ActFacts
variable {W : World TS Ag} (σ : Ag → Ag) {a : Act TS Ag}

section
variable (hv : ∀ x ∈ a.imp.agents, ∃ p, a.val x = Tm.leaf p)
include hv

theorem Act.perm_agentOf' {x : Var} (hx : x ∈ a.imp.agents) :
    W.agentOf (Tm.map σ (a.val x)) = σ (W.agentOf (a.val x)) := by
  obtain ⟨p, hp⟩ := hv x hx
  simp [hp, Tm.map]

/-- "The literals of `σ ∘ g` are those of `g` under `σ`." -/
theorem Act.perm_bodyLit' {l : BLit} (hl : l.agent ∈ a.imp.agents) :
    (a.perm σ).bodyLit W l = permLit σ (a.bodyLit W l) := by
  simp only [Act.bodyLit, permLit, mapAtom, Act.perm, List.map_map, Lit.mk.injEq,
    Atom.mk.injEq, true_and]
  refine ⟨Act.perm_agentOf' σ hv hl, ?_⟩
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

omit hv in
theorem isReflexive_permLit {τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (S : Sig TS) (l : GLit Ag) :
    (permLit σ l).IsReflexive S ↔ l.IsReflexive S := by
  have key : ∀ σ : Ag → Ag, ∀ l : GLit Ag, l.IsReflexive S → (permLit σ l).IsReflexive S := by
    rintro σ l ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by simp [permLit, mapAtom, h3, Tm.map]⟩
  refine ⟨fun h1 => ?_, key σ l⟩
  have := key τ _ h1
  rwa [permLit_cancel h] at this

theorem Act.perm_head' {τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (S : Sig TS) :
    (a.perm σ).head W S = (a.head W S).map (permLit σ) := by
  classical
  simp only [Act.head, List.filter_map, List.map_map]
  have h1 : ∀ l ∈ a.imp.head, (a.perm σ).bodyLit W l = permLit σ (a.bodyLit W l) := fun l hl =>
    Act.perm_bodyLit' σ hv (Or.inl ⟨l, hl, rfl⟩)
  show List.map ((a.perm σ).bodyLit W) (List.filter _ a.imp.head) = _
  have h2 : List.filter ((fun l => decide (¬ l.IsReflexive S)) ∘ (a.perm σ).bodyLit W) a.imp.head =
      List.filter ((fun l => decide (¬ l.IsReflexive S)) ∘ a.bodyLit W) a.imp.head := by
    apply List.filter_congr
    intro l hl
    simp only [Function.comp, h1 l hl, isReflexive_permLit σ h]
  rw [show List.filter ((fun l => decide (¬ l.IsReflexive S)) ∘ (a.perm σ).headLit W) a.imp.head = _
    from h2]
  apply List.map_congr_left
  intro l hl
  exact h1 l (List.mem_of_mem_filter hl)

end

variable (hf : a.imp.Form) (ht : a.WellTyped W)
include hf ht

theorem Act.perm_agentOf {x : Var} (hx : x ∈ a.imp.agents) :
    W.agentOf (Tm.map σ (a.val x)) = σ (W.agentOf (a.val x)) :=
  Act.perm_agentOf' σ (fun _ h => ⟨_, Act.val_agent hf ht h⟩) hx

theorem Act.perm_bodyLit {l : BLit} (hl : l.agent ∈ a.imp.agents) :
    (a.perm σ).bodyLit W l = permLit σ (a.bodyLit W l) :=
  Act.perm_bodyLit' σ (fun _ h => ⟨_, Act.val_agent hf ht h⟩) hl

theorem Act.perm_head {τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (S : Sig TS) :
    (a.perm σ).head W S = (a.head W S).map (permLit σ) :=
  Act.perm_head' σ (fun _ h => ⟨_, Act.val_agent hf ht h⟩) h S

theorem Act.perm_body : (a.perm σ).body W = (a.body W).map (permLit σ) := by
  simp only [Act.body, List.map_map]
  show List.map ((a.perm σ).bodyLit W) a.imp.body = _
  apply List.map_congr_left
  intro l hl
  exact Act.perm_bodyLit σ hf ht (Or.inr ⟨l, hl, rfl⟩)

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
    exact ⟨_, ⟨x, hx, rfl⟩, (Act.perm_agentOf σ hf ht (hf.guards x hx)).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, Act.perm_agentOf σ hf ht (hf.guards x hx)⟩

theorem Act.perm_created : (a.perm σ).created W = σ '' a.created W := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (Act.perm_agentOf σ hf ht hx.2.1).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, Act.perm_agentOf σ hf ht hx.2.1⟩

omit hf ht in
/-- "The volition and the guards of `σ ∘ g` are those of `g` under `σ`." -/
theorem Act.perm_volition {𝒢 : Set (Contract TS)} (hS : ContractSet.WellFormed 𝒢) (ha : a.IsAct W 𝒢)
    {τ : Ag → Ag} (h : ∀ a, τ (σ a) = a) (S : Sig TS) :
    (a.perm σ).volition W S = (a.volition W S).perm σ := by
  have key : ∀ D ∈ a.contract.named a.imp,
      ((a.perm σ).withImp D).head W S = ((a.withImp D).head W S).map (permLit σ) := fun D hD =>
    Act.perm_head' (a := a.withImp D) σ
      (fun x hx => (Act.named_agent hS ha.mem ha.impIn ha.wellTyped hD hx).2) h S
  simp only [Act.volition, Volition.perm,
    Act.perm_participants σ (ha.impIn.form hS ha.mem) ha.wellTyped]
  refine Volition.ext rfl rfl ?_
  ext l
  constructor
  · rintro ⟨D, hD, hl⟩
    rw [key D hD] at hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨l', ⟨D, hD, hl'⟩, rfl⟩
  · rintro ⟨l', ⟨D, hD, hl'⟩, rfl⟩
    exact ⟨D, hD, by rw [key D hD]; exact List.mem_map.2 ⟨l', hl', rfl⟩⟩

end ActFacts

/-! ## The permutation -/

/-- "Let `σ` be a permutation of `Π` that maps the persons onto the persons and the operated agents
onto the operated agents, and under which the computable predicates of the contracts of `𝒢` are
invariant."  A term is a well-typed value of a
type if and only if it is one under `σ`.
Difference: reading.  Decision 51. -/
structure World.Invariant (W : World TS Ag) (𝒢 : Set (Contract TS)) (σ : Equiv.Perm Ag) :
    Prop where
  person : ∀ p, W.person (σ p) ↔ W.person p
  operated : ∀ p, W.operated (σ p) ↔ W.operated p
  comp : ∀ p (s : LocalState Ag) (a : GAtom Ag), (sig 𝒢).computable a.pred →
    (W.compTrue (σ p) (mapAtom σ '' s) (mapAtom σ a) ↔ W.compTrue p s a)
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
  operated := by
    intro p
    have := hσ.operated (σ.symm p)
    rw [σ.apply_symm_apply] at this
    exact this.symm
  comp := by
    intro p s a hc
    have := hσ.comp (σ.symm p) (mapAtom σ.symm '' s) (mapAtom σ.symm a) hc
    rw [σ.apply_symm_apply, mapAtom_cancel (s_cancel' σ), Set.image_image] at this
    simp only [mapAtom_cancel (s_cancel' σ), Set.image_id'] at this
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

theorem mem_model_perm (hσ : W.Invariant 𝒢 σ) {S : Sig TS} {c : Config Ag} {p : Ag} {a : GAtom Ag}
    (h : a ∈ model W S c p) : mapAtom σ a ∈ model W S (permConf σ c) (σ p) := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ((mem_permConf σ).2 h)
  · exact Or.inr (Or.inl ⟨h1, by simp [mapAtom, h2, Tm.map]⟩)
  · exact Or.inr (Or.inr ⟨(hσ.person p).2 h1, h2, by simp [mapAtom, h3]⟩)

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
    rwa [mapAtom_cancel (opt_cancel (s_cancel σ)), mapAtom_cancel (s_cancel σ)] at this
  · exact fun h => h.map σ

theorem TrueIn.perm {M M' : Set (GAtom Ag)} (hM : ∀ a ∈ M, mapAtom σ a ∈ M')
    {s : Atom (Tm (Option Ag))} (h : TrueIn M s) : TrueIn M' (mapAtom (Option.map σ) s) := by
  obtain ⟨a, ha, hi⟩ := h
  exact ⟨_, hM a ha, hi.map σ⟩

theorem mem_base_perm (hσ : W.Invariant 𝒢 σ) {c : Config Ag} {p : Ag} {a : GAtom Ag}
    (h : a ∈ base W (sig 𝒢) c p) : mapAtom σ a ∈ base W (sig 𝒢) (permConf σ c) (σ p) := by
  rcases h with h | ⟨hc, b, hb, hbp, ts, m, n, h1, h2, h3, h4⟩ | ⟨hc, h⟩
  · exact Or.inl (mem_model_perm σ hσ h)
  · exact Or.inr (Or.inl ⟨hc, mapAtom σ b, (mem_permConf σ).2 hb, hbp, ts.map (Tm.map σ), m, n, h1, h2,
      by simp [mapAtom, h3, Tm.map], by simp [mapAtom, h4, Tm.map]⟩)
  · refine Or.inr (Or.inr ⟨hc, ?_⟩)
    have : permConf σ c (σ p) = mapAtom σ '' c p := by simp [permConf]
    rw [this]
    exact (hσ.comp p (c p) a hc).2 h

theorem mapAtom_at (g : Var → Tm Ag) (b : Atom (Tm (Option Var))) :
    mapAtom (Option.map σ) (b.at g) = b.at (fun x => Tm.map σ (g x)) := by
  simp only [mapAtom, Atom.at, List.map_map, Atom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t _
  show Tm.map (Option.map σ) (Tm.bind (bodyVal g) t) = Tm.bind (bodyVal fun x => Tm.map σ (g x)) t
  rw [Tm.map_bind]
  congr 1
  funext o
  cases o with
  | none => simp [bodyVal, Tm.map]
  | some x => simp [bodyVal, Tm.map_map]

theorem TrueAt.perm (hσ : W.Invariant 𝒢 σ) {c : Config Ag} {p : Ag}
    {s : Atom (Tm (Option Ag))} (h : TrueAt W (sig 𝒢) c p s) :
    TrueAt W (sig 𝒢) (permConf σ c) (σ p) (mapAtom (Option.map σ) s) := by
  refine TrueIn.perm σ (fun a ha => ?_) h
  rcases ha with ha | ⟨cl, hcl, g, h1, h2, h3, h4⟩
  · exact Or.inl (mem_base_perm σ hσ ha)
  · refine Or.inr ⟨cl, hcl, fun x => Tm.map σ (g x), fun x => (hσ.typed _ _).2 (h1 x),
      by simp [h2, Tm.map], by simp [mapAtom, h3, Function.comp_def], fun b hb => ?_⟩
    rw [← mapAtom_at]
    exact (h4 b hb).perm σ fun a ha => mem_base_perm σ hσ ha

/-- "The body of `g` holds in `c` exactly if the body of `σ ∘ g` holds in `σ(c)`, the computable
predicates, the atoms of reflexive predicates and the persons being invariant." -/
theorem trueAt_perm (hσ : W.Invariant 𝒢 σ) (c : Config Ag) (p : Ag)
    (s : Atom (Tm (Option Ag))) :
    TrueAt W (sig 𝒢) (permConf σ c) (σ p) (mapAtom (Option.map σ) s) ↔
      TrueAt W (sig 𝒢) c p s := by
  refine ⟨fun h => ?_, fun h => h.perm σ hσ⟩
  have := h.perm σ.symm (hσ.symm σ)
  rwa [permConf_cancel (s_cancel σ), s_cancel, mapAtom_cancel (opt_cancel (s_cancel σ))] at this

theorem holds_perm (hσ : W.Invariant 𝒢 σ) (c : Config Ag) (b : List (PLit Ag)) :
    Holds W (sig 𝒢) (permConf σ c) (b.map (permLit σ)) ↔ Holds W (sig 𝒢) c b := by
  simp only [Holds, List.forall_mem_map]
  apply forall₂_congr
  intro l _
  exact and_congr (imp_congr Iff.rfl (trueAt_perm σ hσ c l.agent l.atom))
    (imp_congr Iff.rfl (not_congr (trueAt_perm σ hσ c l.agent l.atom)))

theorem permLit_mem_map {l : GLit Ag} {h : List (GLit Ag)} :
    permLit σ l ∈ h.map (permLit σ) ↔ l ∈ h :=
  List.mem_map_of_injective (permLit_injective (s_cancel σ))

theorem CountsAt.perm {S : Sig TS} {s : Atom (Tm (Option Ag))} {a : GAtom Ag} {n m : ℤ}
    (h : CountsAt S s a n m) : CountsAt S (mapAtom (Option.map σ) s) (mapAtom σ a) n m := by
  obtain ⟨h1, h2, ts, h3, h4⟩ := h
  refine ⟨h1, h2, ts.map (Tm.map σ), ?_, by simp [mapAtom, h4, Tm.map]⟩
  simp only [mapAtom, h3, List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine congrArg₂ _ ?_ (by simp [Tm.map])
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, Tm.map_map]
  rfl

theorem countsAt_perm_iff {S : Sig TS} {s : Atom (Tm (Option Ag))} {a : GAtom Ag} {n m : ℤ} :
    CountsAt S (mapAtom (Option.map σ) s) (mapAtom σ a) n m ↔ CountsAt S s a n m := by
  refine ⟨fun h => ?_, fun h => h.perm σ⟩
  have := h.perm σ.symm
  rwa [mapAtom_cancel (opt_cancel (s_cancel σ)), mapAtom_cancel (s_cancel σ)] at this

theorem mem_remove_perm {S : Sig TS} {h : List (GLit Ag)} {p : Ag} {s : LocalState Ag} {a : GAtom Ag}
    (ha : a ∈ remove S h p s) :
    mapAtom σ a ∈ remove S (h.map (permLit σ)) (σ p) (mapAtom σ '' s) := by
  rcases ha with ⟨h1, h2⟩ | ⟨l, h1, h2, h3, b, hb, n, m, h4, h5, rfl⟩
  · refine Or.inl ⟨⟨a, h1, rfl⟩, ?_⟩
    simp only [List.forall_mem_map]
    intro l hl hn hag
    have := h2 l hl hn (σ.injective hag)
    exact ⟨fun h => this.1 ((Atom.isInstance_perm_iff σ).1 h),
      fun n m h => this.2 n m ((countsAt_perm_iff σ).1 h)⟩
  · exact Or.inr ⟨_, List.mem_map_of_mem h1, h2, congrArg σ h3, _, ⟨b, hb, rfl⟩, n, m, h4.perm σ, h5,
      mapAtom_setLast _ _ _⟩

theorem mem_add_perm {S : Sig TS} {h : List (GLit Ag)} {p : Ag} {s : LocalState Ag} {a : GAtom Ag}
    (ha : a ∈ add S h p s) :
    mapAtom σ a ∈ add S (h.map (permLit σ)) (σ p) (mapAtom σ '' s) := by
  rcases ha with ⟨h1, h2⟩ | ⟨l, h1, h2, h3, h4, h5⟩ | ⟨l, h1, h2, h3, b, hb, n, m, h4, rfl⟩
  · refine Or.inl ⟨⟨a, h1, rfl⟩, ?_⟩
    simp only [List.forall_mem_map]
    intro l hl hn hag n m h
    exact h2 l hl hn (σ.injective hag) n m ((countsAt_perm_iff σ).1 h)
  · refine Or.inr (Or.inl ⟨_, List.mem_map_of_mem h1, h2, congrArg σ h3, ?_, ?_⟩)
    · show mapAtom (Option.map σ) l.atom = _
      rw [h4, mapAtom_up]
    · rintro hc _ ⟨b, hb, rfl⟩ n m h
      exact h5 hc b hb n m ((countsAt_perm_iff σ).1 h)
  · exact Or.inr (Or.inr ⟨_, List.mem_map_of_mem h1, h2, congrArg σ h3, _, ⟨b, hb, rfl⟩, n, m,
      h4.perm σ, mapAtom_setLast _ _ _⟩)

theorem image_eq_of_perm {f : List (GLit Ag) → Ag → LocalState Ag → LocalState Ag}
    (hf : ∀ (σ : Equiv.Perm Ag) h p s a, a ∈ f h p s →
      mapAtom σ a ∈ f (h.map (permLit σ)) (σ p) (mapAtom σ '' s))
    (h : List (GLit Ag)) (p : Ag) (s : LocalState Ag) :
    f (h.map (permLit σ)) (σ p) (mapAtom σ '' s) = mapAtom σ '' f h p s := by
  ext a
  constructor
  · intro ha
    have := hf σ.symm _ _ _ _ ha
    rw [list_map_cancel (permLit_cancel (s_cancel σ)), s_cancel, Set.image_image] at this
    simp only [mapAtom_cancel (s_cancel σ), Set.image_id'] at this
    exact ⟨_, this, mapAtom_cancel (s_cancel' σ) a⟩
  · rintro ⟨a, ha, rfl⟩
    exact hf σ _ _ _ _ ha

/-- "The head of `σ ∘ g` produces `σ(c′)` from `σ(c)` if the head of `g` produces `c′` from
`c`." -/
theorem produce_perm {S : Sig TS} (c : Config Ag) (h : List (GLit Ag)) :
    produce S (permConf σ c) (h.map (permLit σ)) = permConf σ (produce S c h) := by
  funext p'
  obtain ⟨p, rfl⟩ := σ.surjective p'
  have h1 : permConf σ c (σ p) = mapAtom σ '' c p := by simp [permConf]
  have h2 : permConf σ (produce S c h) (σ p) = mapAtom σ '' produce S c h p := by simp [permConf]
  rw [h2]
  show add S _ _ (remove S _ _ (permConf σ c (σ p))) = _
  rw [h1, image_eq_of_perm σ (f := remove S) (fun σ _ _ _ _ => mem_remove_perm σ),
    image_eq_of_perm σ (f := add S) (fun σ _ _ _ _ => mem_add_perm σ)]
  rfl

theorem undertaken_perm (c : Config Ag) (p : Ag) (T : String) :
    Undertaken (permConf σ c) (σ p) T ↔ Undertaken c p T := by
  unfold Undertaken
  have h := mem_permConf σ (c := c) (p := p) (a := undertakeAtom T)
  rwa [mapAtom_undertake] at h

theorem undertakes_perm {a : Act TS Ag} (hf : a.imp.Form) (ht : a.WellTyped W) (p : Ag)
    (T : String) : (a.perm σ).Undertakes W (sig 𝒢) (σ p) T ↔ a.Undertakes W (sig 𝒢) p T := by
  unfold Act.Undertakes
  rw [Act.perm_head σ hf ht (s_cancel σ)]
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Act.perm_body σ hf ht]
    exact (holds_perm σ hσ c _).2 h.body
  · intro p' hp'
    rw [Act.perm_participants σ hf ht] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    show Undertaken _ (σ p) a.contract.text ∨ (a.perm σ).Undertakes W (sig 𝒢) (σ p) a.contract.text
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

omit hS hσ in
theorem Imp.rep_perm {C : Imp TS} {f : Var → Tm Ag} :
    C.rep (fun x => Tm.map σ (f x)) = C.rep f := by
  classical
  funext v
  by_cases hv : v ∈ C.vars ∧ TS.overAgents (C.ty v)
  · simp only [Imp.rep, hv, and_self, ite_true, (Tm.map_injective (s_cancel σ)).eq_iff]
  · rw [Imp.rep_of_not hv, Imp.rep_of_not hv]

omit hS in
/-- "Then `σ ∘ g` is a ground instance of it: two variables have one agent in their place under it
exactly if they have under `g`." -/
theorem Act.IsAct.perm {a : Act TS Ag} (h : a.IsAct W 𝒢) : (a.perm σ).IsAct W 𝒢 := by
  have hm : (a.perm σ).imp.merge (sig 𝒢) (a.perm σ).val = a.imp.merge (sig 𝒢) a.val := by
    simp only [Act.perm, Imp.merge, Imp.rep_perm]
  refine ⟨h.mem, h.impIn, fun x hx => (hσ.typed _ _).2 (h.wellTyped x hx), ?_, ?_, ?_⟩
  · intro x hx y hy tx ty hxy heq
    exact h.one x hx y hy tx ty hxy (Tm.map_injective (s_cancel σ) heq)
  · rw [hm]; exact h.wf
  · intro t
    rw [hm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := (h.creates _).1 ⟨x, hx, rfl⟩
      exact ⟨y, hy, congrArg (Tm.map σ) he⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := (h.creates _).2 ⟨x, hx, rfl⟩
      exact ⟨y, hy, congrArg (Tm.map σ) he⟩

omit hσ in
/-- The permutation carries one act to one act. -/
theorem Act.Same.perm {a b : Act TS Ag} (h : a.Same W (sig 𝒢) b) (ha : a.IsAct W 𝒢)
    (hb : b.IsAct W 𝒢) : (a.perm σ).Same W (sig 𝒢) (b.perm σ) := by
  have fa := ha.impIn.form hS ha.mem
  have fb := hb.impIn.form hS hb.mem
  have ta := ha.wellTyped
  have tb := hb.wellTyped
  refine ⟨h.contract, h.imp, fun l => ?_, fun l => ?_, ?_, ?_, ?_⟩
  · simp only [Act.perm_head σ fa ta (s_cancel σ), Act.perm_head σ fb tb (s_cancel σ), List.mem_map,
      h.head]
  · simp only [Act.perm_body σ fa ta, Act.perm_body σ fb tb, List.mem_map, h.body]
  · rw [Act.perm_participants σ fa ta, Act.perm_participants σ fb tb, h.participants]
  · rw [Act.perm_created σ fa ta, Act.perm_created σ fb tb, h.created]
  · rw [Act.perm_volition σ hS ha (s_cancel σ), Act.perm_volition σ hS hb (s_cancel σ), h.volition]

theorem GuardsVolition.perm {p : Ag} {i : Volition TS Ag} (h : GuardsVolition W 𝒢 p i) :
    GuardsVolition W 𝒢 (σ p) (i.perm σ) := by
  obtain ⟨a, ha, rfl, hg⟩ := h
  have hf := ha.impIn.form hS ha.mem
  refine ⟨a.perm σ, ha.perm σ hσ, Act.perm_volition σ hS ha (s_cancel σ) _, ?_⟩
  rw [Act.perm_guards σ hf ha.wellTyped]
  exact ⟨p, hg, rfl⟩

omit hS hσ in
theorem Volition.Over.perm {i : Volition TS Ag} (h : i.Over P) : (i.perm σ).Over (σ '' P) := by
  refine ⟨Set.image_mono h.1, ?_⟩
  rintro _ ⟨l, hl, rfl⟩ t ht q hq
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
  obtain ⟨a, ha, hqa⟩ := Tm.occurs_map.1 hq
  cases a with
  | none => simp at hqa
  | some a =>
    obtain rfl : q = σ a := by simpa using hqa
    exact ⟨a, h.2 l hl t0 ht0 a ha, rfl⟩

theorem MayBeTaken.perm {s : State TS Ag} {a : Act TS Ag} (h : MayBeTaken W 𝒢 P s a) :
    MayBeTaken W 𝒢 (σ '' P) (s.perm σ) (a.perm σ) := by
  have hf := h.isAct.impIn.form hS h.isAct.mem
  have ht := h.isAct.wellTyped
  refine ⟨h.isAct.perm σ hσ, ?_, h.ready.perm σ hS hσ h.isAct, ?_⟩
  · rw [Act.perm_participants σ hf ht]
    exact Set.image_mono h.parts
  · intro q' hq'
    rw [Act.perm_guards σ hf ht] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    rw [Act.perm_volition σ hS h.isAct (s_cancel σ)]
    exact ⟨(q, a.volition W (sig 𝒢)), h.willed q hq, rfl⟩

/-- The alternatives of an act are carried onto the alternatives of its image. -/
theorem Act.Alternative.perm {a b : Act TS Ag} (h : Act.Alternative W 𝒢 a b) :
    Act.Alternative W 𝒢 (a.perm σ) (b.perm σ) := by
  obtain ⟨ha, hb, a', b', h1, ha', h2, hb', h3, h4, h5⟩ := h
  exact ⟨ha.perm σ hσ, hb.perm σ hσ, a'.perm σ, b'.perm σ, h1.perm σ hS ha ha', ha'.perm σ hσ,
    h2.perm σ hS hb hb', hb'.perm σ hσ, h3, h4, fun x hx => congrArg (Tm.map σ) (h5 x hx)⟩

theorem MayBeTakenBy.perm {s : State TS Ag} {a : Act TS Ag} {Q : Set Ag} (ha : a.IsAct W 𝒢)
    (h : MayBeTakenBy W 𝒢 P s a Q) : MayBeTakenBy W 𝒢 (σ '' P) (s.perm σ) (a.perm σ) (σ '' Q) := by
  obtain ⟨b, h1, h2, rfl⟩ := h
  exact ⟨b.perm σ, h1.perm σ hS ha h2.isAct, h2.perm σ hS hσ,
    Act.perm_guards σ (h2.isAct.impIn.form hS h2.isAct.mem) h2.isAct.wellTyped⟩

/-- "A state `e` of `𝒢` over `P` has a transition to `e′` by a rule exactly if `σ(e)`, a state of
`𝒢` over `σ(P)`, has a transition to `σ(e′)` by that rule." -/
theorem Step.perm {s s' : State TS Ag} {l : Label TS Ag} (h : Step W 𝒢 P s l s') :
    Step W 𝒢 (σ '' P) (s.perm σ) (l.perm σ) (s'.perm σ) := by
  cases h with
  | @will c w p i hi ho pers hn =>
    show Step W 𝒢 _ ⟨permConf σ c, permWill σ '' w⟩ (.will (σ p) (i.perm σ))
      ⟨permConf σ c, permWill σ '' insert (p, i) w⟩
    rw [Set.image_insert_eq]
    refine Step.will (hi.perm σ hS hσ) (ho.perm σ)
      (pers.imp (hσ.person p).2 (And.imp (hσ.operated p).2 fun h he => h
        (by simpa [permConf] using he))) ?_
    exact fun hmem => hn ((permWill_injective (s_cancel σ)).mem_set_image.1 hmem)
  | @unwill c w p i hm =>
    show Step W 𝒢 _ ⟨permConf σ c, permWill σ '' w⟩ (.unwill (σ p) (i.perm σ))
      ⟨permConf σ c, permWill σ '' (w \ {(p, i)})⟩
    rw [Set.image_sdiff (permWill_injective (s_cancel σ)), Set.image_singleton]
    exact Step.unwill (Set.mem_image_of_mem _ hm)
  | @act s a hm =>
    have hf := hm.isAct.impIn.form hS hm.isAct.mem
    have ht := hm.isAct.wellTyped
    have hst : (⟨produce (sig 𝒢) s.conf (a.head W (sig 𝒢)),
        {x ∈ s.wills | x.2 ≠ a.volition W (sig 𝒢)}⟩ :
        State TS Ag).perm σ =
        ⟨produce (sig 𝒢) (s.perm σ).conf ((a.perm σ).head W (sig 𝒢)),
          {x ∈ (s.perm σ).wills | x.2 ≠ (a.perm σ).volition W (sig 𝒢)}⟩ := by
      simp only [State.perm, Act.perm_head σ hf ht (s_cancel σ), produce_perm, Act.perm_volition σ hS hm.isAct (s_cancel σ),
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

/-- "An act `g` may be taken by `Q` in `e` exactly if `σ ∘ g` may be taken by `σ(Q)` in `σ(e)`, and the alternatives
of `σ ∘ g` are those of `g` under `σ`, so `σ` carries the correct runs to the correct runs." -/
theorem Run.perm_correct (r : Run W 𝒢 P) (hc : r.Correct) : (r.perm σ hS hσ).Correct := by
  intro a' Q n hen
  obtain ⟨m, hm, b, hb, halt⟩ := hc (a'.perm σ.symm) (σ.symm '' Q) n (fun m hm => by
    obtain ⟨b, h1, h2⟩ := hen m hm
    refine ⟨b.perm σ.symm, h1.perm σ.symm hS (hσ.symm σ), ?_⟩
    have h3 := h2.perm σ.symm hS (hσ.symm σ) h1.2.1
    rw [image_symm_image] at h3
    have hst : ((r.perm σ hS hσ).state m).perm σ.symm = r.state m :=
      State.perm_cancel (s_cancel σ) (r.state m)
    rwa [hst] at h3)
  refine ⟨m, hm, b.perm σ, ?_, ?_⟩
  · show (r.label m).map (Label.perm σ) = some (.act (b.perm σ))
    rw [show r.label m = some (.act b) from hb]
    rfl
  · have := halt.perm σ hS hσ
    rwa [Act.perm_cancel (s_cancel' σ)] at this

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
