/-
A set of contracts with other canonical texts: the operational semantics.  Grassroots Contracts:
The Digital Sphere, Section 3, Definition (Digital contracts): "In `𝒢^D` the values of the type
contract are the canonical texts of the contracts Digital `G`", and "we consider computable
predicates such that a computable atom `s` is true of an agent if and only if `μ(s)` is".  Here
the map is a one-to-one map `e` of the strings onto the strings, and a run of a set of contracts
is carried to a run of the set of the contracts with `e(T)` for each canonical text `T`.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit 3d22ca37, main.tex.
-/
import Grassroots.Digital.Retext

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-! ## The world -/

/-- The world in which a term `t` is a well-typed value if `e(t)` is, and a computable atom `s`
is true of an agent if `e(s)` is. -/
def World.pull (W : World TS Ag) (e : String ≃ String) : World TS Ag :=
  { W with
    hasType := fun t τ => W.hasType (t.retext e) τ
    over_iff := by
      intro τ h t
      rw [W.over_iff τ h]
      simp only [Tm.retext_eq_leaf]
    no_agent := fun τ h t ht p hp => W.no_agent τ h _ ht p (Tm.occurs_retext.2 hp)
    inhabited := fun τ => by
      obtain ⟨t, ht⟩ := W.inhabited τ
      refine ⟨t.retext e.symm, ?_⟩
      rw [Tm.retext_cancel (fun s => e.apply_symm_apply s)]
      exact ht
    compTrue := fun p a => W.compTrue p (a.retext e) }

theorem World.pull_pull (W : World TS Ag) (e : String ≃ String) :
    (W.pull e).pull e.symm = W := by
  obtain ⟨person, cnt, pi, oi, hasType, ov, na, inh, compTrue⟩ := W
  have h1 : (fun (t : Tm Ag) (τ : TS.Ty) => hasType ((t.retext e.symm).retext e) τ) = hasType := by
    funext t τ
    rw [Tm.retext_cancel (fun s => e.apply_symm_apply s)]
  have h2 : (fun (p : Ag) (a : Atom (Tm Ag)) => compTrue p ((a.retext e.symm).retext e))
      = compTrue := by
    funext p a
    rw [Atom.retext_cancel (fun s => e.apply_symm_apply s)]
  simp only [World.pull, World.mk.injEq, true_and]
  exact ⟨h1, h2⟩

@[simp] theorem World.pull_agentOf (W : World TS Ag) (e : String ≃ String) (t : Tm Ag) :
    (W.pull e).agentOf t = W.agentOf t := by
  cases t <;> rfl

@[simp] theorem World.agentOf_retext (W : World TS Ag) (f : String → String) (t : Tm Ag) :
    W.agentOf (t.retext f) = W.agentOf t := by
  cases t <;> simp [World.agentOf]

@[simp] theorem World.pull_person (W : World TS Ag) (e : String ≃ String) :
    (W.pull e).person = W.person := rfl

/-! ## Acts -/

/-- An act with `f(T)` for each canonical text `T`. -/
def Act.retext (f ν : String → String) (a : Act TS Ag) : Act TS Ag :=
  ⟨a.contract.retext f ν, a.imp.retext f, fun x => (a.val x).retext f⟩

theorem Act.retext_cancel {f g ν ν' : String → String} (h : ∀ s, g (f s) = s)
    (hν : ∀ s, ν' (ν s) = s) (a : Act TS Ag) : (a.retext f ν).retext g ν' = a := by
  cases a
  simp only [Act.retext, Contract.retext_cancel h hν, Imp.retext_cancel h, Tm.retext_cancel h]

theorem bodyVal_retext (f : String → String) (g : Var → Tm Ag) (o : Option Var) :
    bodyVal (fun x => (g x).retext f) o = (bodyVal g o).retext f := by
  cases o with
  | none => simp [bodyVal]
  | some x => simp [bodyVal, Tm.retext_map]

section ActFacts
variable (W : World TS Ag) (e : String ≃ String) (ν : String → String) (a : Act TS Ag)

theorem Act.retext_head :
    (a.retext e ν).head W = (a.head (W.pull e)).map (Lit.retext e) := by
  simp only [Act.head, Act.retext, Imp.retext, List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp, Act.headLit, Lit.retext, Atom.retext, List.map_map,
    World.agentOf_retext, World.pull_agentOf, Lit.mk.injEq, Atom.mk.injEq, true_and]
  exact List.map_congr_left (fun t _ => (Tm.retext_bind e a.val t).symm)

theorem Act.retext_body :
    (a.retext e ν).body W = (a.body (W.pull e)).map (Lit.retext e) := by
  simp only [Act.body, Act.retext, Imp.retext, List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp, Act.bodyLit, Lit.retext, Atom.retext, List.map_map,
    World.agentOf_retext, World.pull_agentOf, Lit.mk.injEq, Atom.mk.injEq, true_and]
  apply List.map_congr_left
  intro t _
  show Tm.bind (bodyVal fun x => Tm.retext (⇑e) (a.val x)) (Tm.retext e t) =
    Tm.retext e (Tm.bind (bodyVal a.val) t)
  rw [Tm.retext_bind]
  congr 1
  funext o
  exact bodyVal_retext e a.val o

theorem Act.retext_participants :
    (a.retext e ν).participants W = a.participants (W.pull e) := by
  ext p
  simp [Act.participants, Act.retext]

theorem Act.retext_guards : (a.retext e ν).guards W = a.guards (W.pull e) := by
  ext p
  simp [Act.guards, Act.retext]

theorem Act.retext_created : (a.retext e ν).created W = a.created (W.pull e) := by
  ext p
  simp [Act.created, Act.retext, Imp.retext_creates]

end ActFacts

/-! ## Configurations, volitions and states -/

/-- A configuration with `f(T)` for each canonical text `T`: "It is applied to local states …
atom by atom."
Difference: none. -/
def retextConf (f : String → String) (c : Config Ag) : Config Ag := fun p => Atom.retext f '' c p

/-- A volition with `f(T)` for each canonical text `T`. -/
def Volition.retext (f : String → String) (i : Volition Ag) : Volition Ag :=
  ⟨i.parts, Lit.retext f '' i.head⟩

/-- A will with `f(T)` for each canonical text `T`. -/
def retextWill (f : String → String) (x : Ag × Volition Ag) : Ag × Volition Ag :=
  (x.1, x.2.retext f)

/-- A state with `f(T)` for each canonical text `T`. -/
def State.retext (f : String → String) (s : State Ag) : State Ag :=
  ⟨retextConf f s.conf, retextWill f '' s.wills⟩

/-- A label with `f(T)` for each canonical text `T`. -/
def Label.retext (f ν : String → String) : Label TS Ag → Label TS Ag
  | .will p i => .will p (i.retext f)
  | .unwill p i => .unwill p (i.retext f)
  | .act a => .act (a.retext f ν)

theorem retextConf_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (c : Config Ag) :
    retextConf g (retextConf f c) = c := by
  funext p
  simp only [retextConf, Set.image_image, Atom.retext_cancel h, Set.image_id']

theorem Volition.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (i : Volition Ag) :
    (i.retext f).retext g = i := by
  cases i
  simp only [Volition.retext, Set.image_image, Lit.retext_cancel h, Set.image_id']

theorem Volition.retext_injective {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (Volition.retext f : Volition Ag → Volition Ag) :=
  Function.LeftInverse.injective (g := Volition.retext g) (Volition.retext_cancel h)

theorem retextWill_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (x : Ag × Volition Ag) :
    retextWill g (retextWill f x) = x := by
  cases x
  simp only [retextWill, Volition.retext_cancel h]

theorem retextWill_injective {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (retextWill f : Ag × Volition Ag → Ag × Volition Ag) :=
  Function.LeftInverse.injective (g := retextWill g) (retextWill_cancel h)

theorem State.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (s : State Ag) :
    (s.retext f).retext g = s := by
  cases s
  simp only [State.retext, retextConf_cancel h, Set.image_image, retextWill_cancel h,
    Set.image_id']

theorem State.retext_initial (f : String → String) :
    (State.initial : State Ag).retext f = State.initial := by
  simp only [State.retext, State.initial, Set.image_empty, State.mk.injEq, and_true]
  funext p
  simp only [retextConf, Set.image_empty]

theorem Act.retext_volition (W : World TS Ag) (e : String ≃ String) (ν : String → String)
    (a : Act TS Ag) : (a.retext e ν).volition W = (a.volition (W.pull e)).retext e := by
  simp only [Act.volition, Volition.retext, Act.retext_participants, Act.retext_head]
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]

/-! ## The declarations -/

/-- The declarations `S'` are those of `S`, of the predicates with `e(T)` for `T`. -/
structure SigRel (e : String → String) (S S' : Sig) : Prop where
  primitive : ∀ φ, S'.primitive (φ.retext e) ↔ S.primitive φ
  computable : ∀ φ, S'.computable (φ.retext e) ↔ S.computable φ
  reflexive : ∀ φ, S'.reflexive (φ.retext e) ↔ S.reflexive φ
  persistent : ∀ φ, S'.persistent (φ.retext e) ↔ S.persistent φ
  functional : ∀ φ, S'.functional (φ.retext e) ↔ S.functional φ

section Equivs
variable (e : String ≃ String)

theorem e_cancel : ∀ s, e.symm (e s) = s := e.symm_apply_apply
theorem e_cancel' : ∀ s, e (e.symm s) = s := e.apply_symm_apply

theorem Pred.retext_eq_iff {φ ψ : Pred} : φ.retext e = ψ.retext e ↔ φ = ψ :=
  (Pred.retext_injective (e_cancel e)).eq_iff

theorem Pred.retext_person_iff {φ : Pred} : φ.retext e = Pred.person ↔ φ = Pred.person := by
  cases φ <;> simp [Pred.retext]

theorem Pred.retext_undertake_iff {φ : Pred} :
    φ.retext e = Pred.undertake ↔ φ = Pred.undertake := by
  cases φ <;> simp [Pred.retext]

theorem exists_decl_retext (ν : String → String) (𝒢 : Set (Contract TS)) (φ : Pred)
    (Q : Decl → Prop) (hQ : ∀ d, Q (d.retext e) ↔ Q d) :
    (∃ G ∈ Contract.retext e ν '' 𝒢, ∃ d ∈ G.decls, d.pred = φ.retext e ∧ Q d) ↔
      ∃ G ∈ 𝒢, ∃ d ∈ G.decls, d.pred = φ ∧ Q d := by
  constructor
  · rintro ⟨_, ⟨G, hG, rfl⟩, d', hd', hp, hq⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    exact ⟨G, hG, d, hd, (Pred.retext_eq_iff e).1 hp, (hQ d).1 hq⟩
  · rintro ⟨G, hG, d, hd, rfl, hq⟩
    exact ⟨_, ⟨G, hG, rfl⟩, d.retext e, List.mem_map_of_mem hd, rfl, (hQ d).2 hq⟩

theorem sig_retext (ν : String → String) (𝒢 : Set (Contract TS)) :
    SigRel e (sig 𝒢) (sig (Contract.retext e ν '' 𝒢)) where
  primitive φ := by
    simp only [sig, Pred.retext_person_iff, Pred.retext_undertake_iff]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.computable = false) (fun _ => Iff.rfl)]
  computable φ := by
    simp only [sig]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.computable = true) (fun _ => Iff.rfl)]
  reflexive φ := by
    simp only [sig]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.reflexive = true) (fun _ => Iff.rfl)]
  persistent φ := by
    simp only [sig, Pred.retext_undertake_iff]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.persistent = true) (fun _ => Iff.rfl)]
  functional φ := by
    simp only [sig]
    rw [exists_decl_retext e ν 𝒢 φ (fun d => d.functional = true) (fun _ => Iff.rfl)]

/-! ## Truth -/

theorem Atom.retext_surjective {α : Type} (a : Atom (Tm α)) :
    ∃ a0 : Atom (Tm α), a0.retext e = a :=
  ⟨a.retext e.symm, Atom.retext_cancel (e_cancel' e) a⟩

theorem Atom.retext_mem_image {α : Type} {a : Atom (Tm α)} {s : Set (Atom (Tm α))} :
    a.retext e ∈ Atom.retext e '' s ↔ a ∈ s :=
  (Atom.retext_injective (e_cancel e)).mem_set_image

theorem Atom.retext_args_eq_iff {α : Type} {a : Atom (Tm α)} {ts : List (Tm α)} :
    (a.retext e).args = ts.map (Tm.retext e) ↔ a.args = ts :=
  (List.map_injective_iff.2 (Tm.retext_injective (e_cancel e))).eq_iff

theorem mem_model_retext {W : World TS Ag} {S S' : Sig} (hS : SigRel e S S') (c : Config Ag)
    (p : Ag) (a : GAtom Ag) :
    a.retext e ∈ model W S' (retextConf e c) p ↔ a ∈ model (W.pull e) S c p := by
  simp only [model, Set.mem_ofPred_eq, retextConf, Atom.retext_mem_image]
  have h1 : (a.retext e).args = [Tm.leaf p] ↔ a.args = [Tm.leaf p] := by
    have := Atom.retext_args_eq_iff e (a := a) (ts := [Tm.leaf p])
    simpa using this
  have h2 : (a.retext e).args = [] ↔ a.args = [] := Atom.retext_args_eq_iff e (a := a) (ts := [])
  rw [h1, h2]
  simp only [Atom.retext, hS.reflexive, Pred.retext_person_iff, World.pull_person]

theorem Atom.IsInstance.retext (f : String → String) {s : Atom (Tm (Option Ag))} {a : GAtom Ag}
    (h : Atom.IsInstance s a) : Atom.IsInstance (s.retext f) (a.retext f) := by
  refine ⟨by simp only [Atom.retext, h.1], ?_⟩
  simp only [Atom.retext, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.2.imp (fun _ _ h => Tm.IsInstance.retext f h)

theorem Atom.isInstance_retext_iff {s : Atom (Tm (Option Ag))} {a : GAtom Ag} :
    Atom.IsInstance (s.retext e) (a.retext e) ↔ Atom.IsInstance s a := by
  constructor
  · intro h
    have := h.retext e.symm
    rwa [Atom.retext_cancel (e_cancel e), Atom.retext_cancel (e_cancel e)] at this
  · exact fun h => h.retext e

theorem trueAt_retext {W : World TS Ag} {S S' : Sig} (hS : SigRel e S S') (c : Config Ag) (p : Ag)
    (s : Atom (Tm (Option Ag))) :
    TrueAt W S' (retextConf e c) p (s.retext e) ↔ TrueAt (W.pull e) S c p s := by
  unfold TrueAt
  have hp : (s.retext e).pred = s.pred.retext e := rfl
  rw [hp, hS.primitive, hS.computable]
  apply or_congr
  · apply and_congr Iff.rfl
    constructor
    · rintro ⟨a', ha', hi⟩
      obtain ⟨a, rfl⟩ := Atom.retext_surjective e a'
      exact ⟨a, (mem_model_retext e hS c p a).1 ha', (Atom.isInstance_retext_iff e).1 hi⟩
    · rintro ⟨a, ha, hi⟩
      exact ⟨a.retext e, (mem_model_retext e hS c p a).2 ha, (Atom.isInstance_retext_iff e).2 hi⟩
  · apply and_congr Iff.rfl
    constructor
    · rintro ⟨a', hpa, hargs, ht⟩
      obtain ⟨a, rfl⟩ := Atom.retext_surjective e a'
      refine ⟨a, (Pred.retext_eq_iff e).1 hpa, ?_, ht⟩
      apply List.map_injective_iff.2 (Tm.retext_injective (e_cancel e))
      have : (s.retext e).args = s.args.map (Tm.retext e) := rfl
      rw [← this, hargs]
      simp only [Atom.retext, List.map_map]
      exact List.map_congr_left (fun t _ => (Tm.retext_map e some t).symm)
    · rintro ⟨a, hpa, hargs, ht⟩
      refine ⟨a.retext e, by simp only [Atom.retext, hpa], ?_, ht⟩
      simp only [Atom.retext, hargs, List.map_map]
      exact List.map_congr_left (fun t _ => Tm.retext_map e some t)

theorem holds_retext {W : World TS Ag} {S S' : Sig} (hS : SigRel e S S') (c : Config Ag)
    (b : List (PLit Ag)) :
    Holds W S' (retextConf e c) (b.map (Lit.retext e)) ↔ Holds (W.pull e) S c b := by
  simp only [Holds, List.forall_mem_map]
  apply forall₂_congr
  intro l _
  exact and_congr (imp_congr Iff.rfl (trueAt_retext e hS c l.agent l.atom))
    (imp_congr Iff.rfl (not_congr (trueAt_retext e hS c l.agent l.atom)))

theorem changes_retext (c : Config Ag) (l : GLit Ag) :
    Changes (retextConf e c) (l.retext e) ↔ Changes c l := by
  simp only [Changes, Lit.retext, retextConf, Atom.retext_mem_image]

theorem Lit.retext_mem_map {A α : Type} {l : Lit A (Tm α)} {h : List (Lit A (Tm α))} :
    l.retext e ∈ h.map (Lit.retext e) ↔ l ∈ h :=
  List.mem_map_of_injective (Lit.retext_injective (e_cancel e))

theorem produce_retext (c : Config Ag) (h : List (GLit Ag)) :
    produce (retextConf e c) (h.map (Lit.retext e)) = retextConf e (produce c h) := by
  funext p
  ext s'
  obtain ⟨s, rfl⟩ := Atom.retext_surjective e s'
  have h1 : (⟨true, p, s.retext e⟩ : GLit Ag) = Lit.retext e ⟨true, p, s⟩ := rfl
  have h2 : (⟨false, p, s.retext e⟩ : GLit Ag) = Lit.retext e ⟨false, p, s⟩ := rfl
  show (_ ∧ _) ∨ _ ↔ s.retext e ∈ Atom.retext e '' produce c h p
  rw [h1, h2, Lit.retext_mem_map, Lit.retext_mem_map, Atom.retext_mem_image]
  simp only [retextConf, Atom.retext_mem_image]
  rfl

theorem undertaken_retext (c : Config Ag) (p : Ag) (T : String) :
    Undertaken (retextConf e c) p (e T) ↔ Undertaken c p T := by
  unfold Undertaken
  rw [← undertakeAtom_retext e T]
  exact Atom.retext_mem_image e

theorem undertakes_retext (W : World TS Ag) (ν : String → String) (a : Act TS Ag) (p : Ag)
    (T : String) : (a.retext e ν).Undertakes W p (e T) ↔ a.Undertakes (W.pull e) p T := by
  unfold Act.Undertakes
  rw [Act.retext_head, ← undertakeAtom_retext e T]
  exact Lit.retext_mem_map e (l := (⟨false, p, undertakeAtom T⟩ : GLit Ag))

/-! ## Ready, acts and transitions -/

variable (ν : String → String) {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem Ready.retext {c : Config Ag} {a : Act TS Ag} (h : Ready (W.pull e) 𝒢 c a) :
    Ready W (Contract.retext e ν '' 𝒢) (retextConf e c) (a.retext e ν) where
  body := by
    rw [Act.retext_body]
    exact (holds_retext e (sig_retext e ν 𝒢) c _).2 h.body
  changes := by
    rw [Act.retext_head]
    intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact (changes_retext e c l0).2 (h.changes l0 hl0)
  r2 := by
    intro p hp
    rw [Act.retext_participants] at hp
    show Undertaken _ p (e a.contract.text) ∨ (a.retext e ν).Undertakes W p (e a.contract.text)
    rw [undertaken_retext, undertakes_retext]
    exact h.r2 p hp
  r3 := by
    intro p hp
    rw [Act.retext_created] at hp
    obtain ⟨h1, h2⟩ := h.r3 p hp
    exact ⟨h1, by simp only [retextConf, h2, Set.image_empty]⟩
  r4 := by
    rintro p T hu _ ⟨K, hK, rfl⟩ rfl
    have hu' : a.Undertakes (W.pull e) p K.text := (undertakes_retext e W ν a p K.text).1 hu
    obtain ⟨h1, h2⟩ := h.r4 p K.text hu' K hK rfl
    refine ⟨?_, ?_⟩
    · intro T' hT'
      obtain ⟨T0, hT0, rfl⟩ := List.mem_map.1 hT'
      rw [undertaken_retext, undertakes_retext]
      exact h1 T0 hT0
    · intro hg hc
      rw [Act.retext_guards] at hg
      rw [Act.retext_created] at hc
      obtain ⟨h3, h4⟩ := h2 hg hc
      exact ⟨h3, (undertaken_retext e c p a.contract.text).2 h4⟩

theorem Act.IsAct.retext {a : Act TS Ag} (h : a.IsAct (W.pull e) 𝒢) :
    (a.retext e ν).IsAct W (Contract.retext e ν '' 𝒢) where
  mem := ⟨a.contract, h.mem, rfl⟩
  impIn := h.impIn.retext
  wellTyped := fun x => h.wellTyped x
  proper := by
    intro x hx y hy tx ty hxy heq
    simp only [Act.retext, Imp.retext_vars] at hx hy
    exact h.proper x hx y hy tx ty hxy (Tm.retext_injective (e_cancel e) heq)

theorem IsVolition.retext {i : Volition Ag} (h : IsVolition (W.pull e) 𝒢 i) :
    IsVolition W (Contract.retext e ν '' 𝒢) (i.retext e) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a.retext e ν, ha.retext e ν, Act.retext_volition W e ν a⟩

theorem Volition.Over.retext (f : String → String) {i : Volition Ag} (h : i.Over P) :
    (i.retext f).Over P := by
  refine ⟨h.1, ?_⟩
  rintro _ ⟨l, hl, rfl⟩ t ht q hq
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
  exact h.2 l hl t0 ht0 q (Tm.occurs_retext.1 hq)

theorem MayBeTaken.retext {s : State Ag} {a : Act TS Ag} (h : MayBeTaken (W.pull e) 𝒢 P s a) :
    MayBeTaken W (Contract.retext e ν '' 𝒢) P (s.retext e) (a.retext e ν) where
  isAct := h.isAct.retext e ν
  parts := by
    rw [Act.retext_participants]
    exact h.parts
  ready := h.ready.retext e ν
  willed := by
    intro q hq
    rw [Act.retext_guards] at hq
    rw [Act.retext_volition]
    exact ⟨(q, a.volition (W.pull e)), h.willed q hq, rfl⟩

theorem Step.retext {s s' : State Ag} {l : Label TS Ag} (h : Step (W.pull e) 𝒢 P s l s') :
    Step W (Contract.retext e ν '' 𝒢) P (s.retext e) (l.retext e ν) (s'.retext e) := by
  cases h with
  | @will c w p i hi ho hp pers hn =>
    show Step W _ P ⟨retextConf e c, retextWill e '' w⟩ (.will p (i.retext e))
      ⟨retextConf e c, retextWill e '' insert (p, i) w⟩
    rw [Set.image_insert_eq]
    refine Step.will (hi.retext e ν) (ho.retext e) hp pers ?_
    exact fun hmem => hn ((retextWill_injective (e_cancel e)).mem_set_image.1 hmem)
  | @unwill c w p i hm =>
    show Step W _ P ⟨retextConf e c, retextWill e '' w⟩ (.unwill p (i.retext e))
      ⟨retextConf e c, retextWill e '' (w \ {(p, i)})⟩
    rw [Set.image_sdiff (retextWill_injective (e_cancel e)), Set.image_singleton]
    exact Step.unwill (Set.mem_image_of_mem _ hm)
  | @act s a hm =>
    have hst : (⟨produce s.conf (a.head (W.pull e)),
        {x ∈ s.wills | x.2 ≠ a.volition (W.pull e)}⟩ : State Ag).retext e =
        ⟨produce (s.retext e).conf ((a.retext e ν).head W),
          {x ∈ (s.retext e).wills | x.2 ≠ (a.retext e ν).volition W}⟩ := by
      simp only [State.retext, Act.retext_head, produce_retext, Act.retext_volition,
        State.mk.injEq, true_and]
      ext x'
      constructor
      · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun heq => hne (Volition.retext_injective (e_cancel e) heq)⟩
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        exact ⟨x, ⟨hx, fun heq => hne (by simp only [retextWill, heq])⟩, rfl⟩
    rw [hst]
    exact Step.act (hm.retext e ν)

/-- A run of `𝒢` in the world `W.pull e` is carried to a run, in `W`, of the set of the
contracts with `e(T)` for each canonical text `T`. -/
def Run.retext (r : Run (W.pull e) 𝒢 P) : Run W (Contract.retext e ν '' 𝒢) P where
  state n := (r.state n).retext e
  label n := (r.label n).map (Label.retext e ν)
  init := by rw [r.init, State.retext_initial]
  step := by
    intro n l' hl
    obtain ⟨l, hl0, rfl⟩ := Option.map_eq_some_iff.1 hl
    exact (r.step n l hl0).retext e ν
  stop := by
    intro n hl
    have hl0 : r.label n = none := Option.map_eq_none_iff.1 hl
    obtain ⟨h1, h2⟩ := r.stop n hl0
    exact ⟨by rw [h1], by rw [h2]; rfl⟩

end Equivs

/-! ## The map back, and correct runs -/

section Back
variable (e ν : String ≃ String) {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem Ready.of_retext {c : Config Ag} {a : Act TS Ag}
    (h : Ready W (Contract.retext e ν '' 𝒢) (retextConf e c) (a.retext e ν)) :
    Ready (W.pull e) 𝒢 c a := by
  have h' : Ready ((W.pull e).pull e.symm) (Contract.retext e ν '' 𝒢) (retextConf e c)
      (a.retext e ν) := by
    rw [World.pull_pull]
    exact h
  have := Ready.retext e.symm ν.symm h'
  rwa [Contract.image_retext_cancel (e_cancel e) (e_cancel ν), retextConf_cancel (e_cancel e),
    Act.retext_cancel (e_cancel e) (e_cancel ν)] at this

theorem ready_retext_iff {c : Config Ag} {a : Act TS Ag} :
    Ready W (Contract.retext e ν '' 𝒢) (retextConf e c) (a.retext e ν) ↔
      Ready (W.pull e) 𝒢 c a :=
  ⟨Ready.of_retext e ν, Ready.retext e ν⟩

theorem MayBeTaken.of_retext {s : State Ag} {a : Act TS Ag}
    (h : MayBeTaken W (Contract.retext e ν '' 𝒢) P (s.retext e) a) :
    MayBeTaken (W.pull e) 𝒢 P s (a.retext e.symm ν.symm) := by
  have h' : MayBeTaken ((W.pull e).pull e.symm) (Contract.retext e ν '' 𝒢) P (s.retext e) a := by
    rw [World.pull_pull]
    exact h
  have := MayBeTaken.retext e.symm ν.symm h'
  rwa [Contract.image_retext_cancel (e_cancel e) (e_cancel ν), State.retext_cancel (e_cancel e)]
    at this

/-- A correct run is carried to a correct run. -/
theorem Run.retext_correct (r : Run (W.pull e) 𝒢 P) (hc : r.Correct) :
    (r.retext e ν).Correct := by
  rintro ⟨i', n, hen, hnt⟩
  apply hc
  refine ⟨i'.retext e.symm, n, ?_, ?_⟩
  · intro m hm
    obtain ⟨a', hv, hmt⟩ := hen m hm
    refine ⟨a'.retext e.symm ν.symm, ?_, MayBeTaken.of_retext e ν hmt⟩
    have h1 := Act.retext_volition W e ν (a'.retext e.symm ν.symm)
    rw [Act.retext_cancel (e_cancel' e) (e_cancel' ν), hv] at h1
    rw [h1, Volition.retext_cancel (e_cancel e)]
  · intro m hm a ht hv
    refine hnt m hm (a.retext e ν) ?_ ?_
    · show (r.label m).map (Label.retext e ν) = some (.act (a.retext e ν))
      rw [ht]
      rfl
    · rw [Act.retext_volition, hv, Volition.retext_cancel (e_cancel' e)]

/-- A run of a set of contracts as a run of an equal set. -/
def Run.cast {𝒢' : Set (Contract TS)} (h : 𝒢 = 𝒢') (r : Run W 𝒢 P) : Run W 𝒢' P where
  state := r.state
  label := r.label
  init := r.init
  step := by subst h; exact r.step
  stop := r.stop

theorem Run.cast_correct {𝒢' : Set (Contract TS)} (h : 𝒢 = 𝒢') (r : Run W 𝒢 P)
    (hc : r.Correct) : (r.cast h).Correct := by
  subst h
  exact hc

end Back

end Grassroots.Calculus
