/-
A set of contracts with other canonical texts: the operational semantics.  Grassroots Contracts:
The Digital Sphere, Section 3, Definition (The map μ).  "We consider computable
predicates such that a computable atom `s` is true of an agent in a local state if and only if `μ(s)`
is true of the agent in `μ` of that local state."  Here the map is a one-to-one map `e` of the
strings onto the strings, and a run of a set of contracts is carried to a run of the set of the
contracts with `e(T)` for each canonical text `T`.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit db67f26a, main.tex.
-/
import Grassroots.Digital.RetextImp

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type}

/-! ## The world -/

/-- The world in which a term `t` is a well-typed value if `e(t)` is, and a computable atom `s` is
true of an agent in a local state if `e(s)` is in `e` of that local state.
"We consider computable predicates such that a computable atom `s` is true of an agent in a local state
if and only if `μ(s)` is true of the agent in `μ` of that local state."
Difference: representation.  Decision 42. -/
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
    count_val := fun τ h t ht => by
      obtain ⟨n, hn, hq⟩ := W.count_val τ h _ ht
      refine ⟨n, hn, ?_⟩
      have := congrArg (Tm.retext e.symm) hq
      rw [Tm.retext_cancel (fun s => e.symm_apply_apply s)] at this
      rw [this]
      simp [Const.retext]
    compTrue := fun p s a => W.compTrue p (Atom.retext e '' s) (a.retext e) }

theorem World.pull_pull (W : World TS Ag) (e : String ≃ String) :
    (W.pull e).pull e.symm = W := by
  have h1 : (fun (t : Tm Ag) (τ : TS.Ty) => W.hasType ((t.retext e.symm).retext e) τ)
      = W.hasType := by
    funext t τ
    rw [Tm.retext_cancel (fun s => e.apply_symm_apply s)]
  have h2 : (fun (p : Ag) (s : Set (Atom (Tm Ag))) (a : Atom (Tm Ag)) =>
      W.compTrue p (Atom.retext e '' (Atom.retext e.symm '' s)) ((a.retext e.symm).retext e))
      = W.compTrue := by
    funext p s a
    rw [Atom.retext_cancel (fun s => e.apply_symm_apply s), Set.image_image]
    simp only [Atom.retext_cancel (fun s => e.apply_symm_apply s), Set.image_id']
  cases W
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

/-- An act with `f(T)` for each canonical text `T`.
"An act of `C` and of Digital `G` is carried to an act of `μ(C)` and of `G`."
Difference: representation.  Decision 40. -/
def Act.retext (f ν : String → String) (a : Act TS Ag) : Act TS Ag :=
  ⟨a.contract.retext f ν, a.imp.retext f, fun x => (a.val x).retext f⟩

theorem Act.retext_cancel {f g ν ν' : String → String} (h : ∀ s, g (f s) = s)
    (hν : ∀ s, ν' (ν s) = s) (a : Act TS Ag) : (a.retext f ν).retext g ν' = a := by
  cases a
  simp only [Act.retext, Contract.retext_cancel h hν, Imp.retext_cancel h, Tm.retext_cancel h]

section ActFacts
variable (W : World TS Ag) (e : String ≃ String) (ν : String → String) (a : Act TS Ag)

theorem Act.retext_bodyLit (l : BLit) :
    (a.retext e ν).bodyLit W (l.retext e) = (a.bodyLit (W.pull e) l).retext e := by
  simp only [Act.bodyLit, Act.retext, Lit.retext, Atom.retext, World.agentOf_retext,
    World.pull_agentOf, map_bind_bodyVal_retext]

theorem Lit.isReflexive_retext {S S' : Sig TS} (hS : SigRel e S S') (l : GLit Ag) :
    (l.retext e).IsReflexive S' ↔ l.IsReflexive S := by
  have h : (l.retext e).atom.args = [Tm.leaf (some (l.retext e).agent)] ↔
      l.atom.args = [Tm.leaf (some l.agent)] :=
    ⟨Tm.map_retext_eq_singleton_leaf, fun h => by simp [Lit.retext, Atom.retext, h]⟩
  exact and_congr Iff.rfl (and_congr (hS.reflexive _) h)

theorem Act.retext_head {S S' : Sig TS} (hS : SigRel e S S') :
    (a.retext e ν).head W S' = (a.head (W.pull e) S).map (Lit.retext e) := by
  have h : (a.retext e ν).imp.head.map ((a.retext e ν).headLit W) =
      (a.imp.head.map (a.headLit (W.pull e))).map (Lit.retext e) := by
    simp only [Act.retext, Imp.retext, List.map_map]
    exact List.map_congr_left (fun l _ => Act.retext_bodyLit W e ν a l)
  simp only [Act.head, h, List.filter_map]
  exact congrArg _ (congrArg _ (List.filter_congr
    (fun l _ => decide_eq_decide.2 (not_congr (Lit.isReflexive_retext e hS _)))))

theorem Act.retext_body :
    (a.retext e ν).body W = (a.body (W.pull e)).map (Lit.retext e) := by
  simp only [Act.body, List.map_map]
  simp only [Act.retext, Imp.retext, List.map_map]
  exact List.map_congr_left (fun l _ => Act.retext_bodyLit W e ν a l)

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

theorem Imp.retext_rep (C : Imp TS) (val : Var → Tm Ag) :
    (C.retext e).rep (fun x => (val x).retext e) = C.rep val := by
  funext v
  have hv : (v ∈ (C.retext e).vars ∧ TS.overAgents ((C.retext e).ty v)) ↔
      (v ∈ C.vars ∧ TS.overAgents (C.ty v)) := by rw [Imp.retext_vars, Imp.retext_ty]
  unfold Imp.rep
  by_cases h : v ∈ C.vars ∧ TS.overAgents (C.ty v)
  · rw [if_pos h, if_pos (hv.2 h)]
    simp only [Imp.retext_vars, Imp.retext_ty,
      (Tm.retext_injective (α := Ag) e.symm_apply_apply).eq_iff]
  · rw [if_neg h, if_neg (fun h' => h (hv.1 h'))]

theorem Lit.isSelf_retext {S S' : Sig TS} (hS : SigRel e S S') (l : HLit) :
    (l.retext e).IsSelf S' ↔ l.IsSelf S := by
  have h : (l.retext e).atom.args = [Tm.leaf (some (l.retext e).agent)] ↔
      l.atom.args = [Tm.leaf (some l.agent)] :=
    ⟨Tm.map_retext_eq_singleton_leaf, fun h => by simp [Lit.retext, Atom.retext, h]⟩
  exact and_congr Iff.rfl (and_congr (hS.reflexive _) h)

theorem Imp.retext_merge {S S' : Sig TS} (hS : SigRel e S S') (C : Imp TS) (val : Var → Tm Ag) :
    (C.retext e).merge S' (fun x => (val x).retext e) = (C.merge S val).retext e := by
  have h : ∀ ls : List BLit, (ls.map (Lit.retext e)).map (Lit.ren (C.rep val)) =
      (ls.map (Lit.ren (C.rep val))).map (Lit.retext e) := by
    intro ls
    simp only [List.map_map]
    exact List.map_congr_left (fun l _ => Lit.ren_retext e _ l)
  simp only [Imp.merge, Imp.retext_rep]
  simp only [Imp.retext, h, List.filter_map, Imp.mk.injEq, and_true]
  exact congrArg _ (congrArg _ (List.filter_congr
    (fun l _ => decide_eq_decide.2 (not_congr (Lit.isSelf_retext e hS _)))))

end ActFacts

/-! ## Configurations, volitions and states -/

/-- A configuration with `f(T)` for each canonical text `T`: "So `μ` is applied to atoms,
implications, local states, configurations, volitions, states, transitions and runs, with
`μ(⟨C, A ⊢ h⟩) = ⟨μ(C), A ⊢ μ(h)⟩`."
Difference: none. -/
def retextConf (f : String → String) (c : Config Ag) : Config Ag := fun p => Atom.retext f '' c p

theorem Imp.retext_parts (f : String → String) (C : Imp TS) :
    (C.retext f).parts = C.parts.map (Lit.retext f) (Lit.retext f) := by
  ext <;> simp [Imp.parts, Parts.map, Imp.retext]

/-- A volition with `f(T)` for each canonical text `T`. -/
def Volition.retext (f : String → String) (i : Volition TS Ag) : Volition TS Ag :=
  ⟨Parts.map (Lit.retext f) (Lit.retext f) '' i.named, i.parts, Lit.retext f '' i.head⟩

/-- A will with `f(T)` for each canonical text `T`. -/
def retextWill (f : String → String) (x : Ag × Volition TS Ag) : Ag × Volition TS Ag :=
  (x.1, x.2.retext f)

/-- A state with `f(T)` for each canonical text `T`. -/
def State.retext (f : String → String) (s : State TS Ag) : State TS Ag :=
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

theorem Volition.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (i : Volition TS Ag) :
    (i.retext f).retext g = i := by
  cases i
  simp only [Volition.retext, Set.image_image, Parts.map, Lit.retext_cancel h, Set.image_id']

theorem Volition.retext_injective {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (Volition.retext f : Volition TS Ag → Volition TS Ag) :=
  Function.LeftInverse.injective (g := Volition.retext g) (Volition.retext_cancel h)

theorem retextWill_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (x : Ag × Volition TS Ag) :
    retextWill g (retextWill f x) = x := by
  cases x
  simp only [retextWill, Volition.retext_cancel h]

theorem retextWill_injective {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (retextWill f : Ag × Volition TS Ag → Ag × Volition TS Ag) :=
  Function.LeftInverse.injective (g := retextWill g) (retextWill_cancel h)

theorem State.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (s : State TS Ag) :
    (s.retext f).retext g = s := by
  cases s
  simp only [State.retext, retextConf_cancel h, Set.image_image, retextWill_cancel h,
    Set.image_id']

theorem State.retext_initial (f : String → String) :
    (State.initial : State TS Ag).retext f = State.initial := by
  simp only [State.retext, State.initial, Set.image_empty, State.mk.injEq, and_true]
  funext p
  simp only [retextConf, Set.image_empty]

theorem Act.retext_volition (W : World TS Ag) (e ν : String ≃ String)
    {S S' : Sig TS} (hS : SigRel e S S') (a : Act TS Ag) :
    (a.retext e ν).volition W S' = (a.volition (W.pull e) S).retext e := by
  have hn : (a.retext e ν).contract.named (a.retext e ν).imp = Imp.retext e '' a.contract.named a.imp :=
    Contract.named_retext e.symm_apply_apply ν.injective _ _
  have hh (D : Imp TS) : ((a.retext e ν).withImp (D.retext e)).head W S' =
      ((a.withImp D).head (W.pull e) S).map (Lit.retext e) := Act.retext_head W e ν (a.withImp D) hS
  simp only [Act.volition, Volition.retext, Act.retext_participants, hn, Set.image_image, Imp.retext_parts,
    Volition.mk.injEq, true_and, Set.exists_mem_image, hh]
  ext l
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨D, hD, l, hl, h⟩ => ⟨l, ⟨D, hD, hl⟩, h⟩, fun ⟨l, ⟨D, hD, hl⟩, h⟩ => ⟨D, hD, l, hl, h⟩⟩

/-! ## Truth -/

section Equivs
variable (e : String ≃ String)

theorem Atom.retext_surjective {α : Type} (a : Atom (Tm α)) :
    ∃ a0 : Atom (Tm α), a0.retext e = a :=
  ⟨a.retext e.symm, Atom.retext_cancel (e_cancel' e) a⟩

theorem Atom.retext_mem_image {α : Type} {a : Atom (Tm α)} {s : Set (Atom (Tm α))} :
    a.retext e ∈ Atom.retext e '' s ↔ a ∈ s :=
  (Atom.retext_injective (e_cancel e)).mem_set_image

theorem Atom.retext_args_eq_iff {α : Type} {a : Atom (Tm α)} {ts : List (Tm α)} :
    (a.retext e).args = ts.map (Tm.retext e) ↔ a.args = ts :=
  (List.map_injective_iff.2 (Tm.retext_injective (e_cancel e))).eq_iff

theorem mem_model_retext {W : World TS Ag} {S S' : Sig TS} (hS : SigRel e S S') (c : Config Ag)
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

theorem Tm.isInstance_retext_iff {α : Type} {s : Tm (Option α)} {t : Tm α} :
    Tm.IsInstance (s.retext e) (t.retext e) ↔ Tm.IsInstance s t := by
  constructor
  · intro h
    have := h.retext e.symm
    rwa [Tm.retext_cancel (e_cancel e), Tm.retext_cancel (e_cancel e)] at this
  · exact fun h => h.retext e

theorem trueIn_retext {M M' : Set (GAtom Ag)} (hM : ∀ a, a.retext e ∈ M' ↔ a ∈ M)
    (s : Atom (Tm (Option Ag))) : TrueIn M' (s.retext e) ↔ TrueIn M s := by
  constructor
  · rintro ⟨a', ha', hi⟩
    obtain ⟨a, rfl⟩ := Atom.retext_surjective e a'
    exact ⟨a, (hM a).1 ha', (Atom.isInstance_retext_iff e).1 hi⟩
  · rintro ⟨a, ha, hi⟩
    exact ⟨a.retext e, (hM a).2 ha, (Atom.isInstance_retext_iff e).2 hi⟩

theorem Atom.up_retext (f : String → String) {α : Type} (a : Atom (Tm α)) :
    (a.retext f).up = a.up.retext f := by
  simp only [Atom.up, Atom.retext, List.map_map, Atom.mk.injEq, true_and]
  exact List.map_congr_left (fun t _ => (Tm.retext_map f some t).symm)

theorem mem_counts_retext {S S' : Sig TS} (hS : SigRel e S S') (s : LocalState Ag) (a : GAtom Ag) :
    a.retext e ∈ counts S' (Atom.retext e '' s) ↔ a ∈ counts S s := by
  refine and_congr (hS.counted _) ?_
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hp, ts, m, n, h1, h2, h3, h4⟩
    refine ⟨b, hb, (Pred.retext_eq_iff e).1 hp, ts.map (Tm.retext e.symm), m, n, h1, h2, ?_, ?_⟩
    · simpa [Const.retext] using args_retext_split (e_cancel e) h3
    · simpa [Const.retext] using args_retext_split (e_cancel e) h4
  · rintro ⟨b, hb, hp, ts, m, n, h1, h2, h3, h4⟩
    refine ⟨b.retext e, Set.mem_image_of_mem _ hb, congrArg (Pred.retext e) hp, ts.map (Tm.retext e), m, n,
      h1, h2, ?_, ?_⟩
    · simp [Atom.retext, h3, Const.retext]
    · simp [Atom.retext, h4, Const.retext]

theorem mem_base_retext {W : World TS Ag} {S S' : Sig TS} (hS : SigRel e S S') (c : Config Ag)
    (p : Ag) (a : GAtom Ag) : a.retext e ∈ base W S' (retextConf e c) p ↔ a ∈ base (W.pull e) S c p :=
  or_congr (mem_model_retext e hS c p a) (or_congr (mem_counts_retext e hS (c p) a)
    (and_congr (hS.computable _) Iff.rfl))

theorem Atom.at_retext (f : String → String) (g : Var → Tm Ag) (b : Atom (Tm (Option Var))) :
    (b.retext f).at (fun x => (g x).retext f) = (b.at g).retext f := by
  simp only [Atom.at, Atom.retext, map_bind_bodyVal_retext]

theorem trueAt_retext {W : World TS Ag} {S S' : Sig TS} (hS : SigRel e S S') (c : Config Ag)
    (p : Ag) (s : Atom (Tm (Option Ag))) :
    TrueAt W S' (retextConf e c) p (s.retext e) ↔ TrueAt (W.pull e) S c p s := by
  rw [trueAt_iff, trueAt_iff]
  refine or_congr (trueIn_retext e (mem_base_retext e hS c p) s) ?_
  have key : ∀ (cl : Clause TS) (g : Var → Tm Ag),
      ((∀ x, W.hasType ((g x).retext e) (cl.ty x)) ∧ (g cl.self).retext e = Tm.leaf p ∧
        List.Forall₂ Tm.IsInstance (s.retext e).args (cl.params.map fun x => (g x).retext e) ∧
        ∀ b ∈ (cl.retext e).body, TrueIn (base W S' (retextConf e c) p)
          (b.at fun x => (g x).retext e)) ↔
      ((∀ x, (W.pull e).hasType (g x) (cl.ty x)) ∧ g cl.self = Tm.leaf p ∧
        List.Forall₂ Tm.IsInstance s.args (cl.params.map g) ∧
        ∀ b ∈ cl.body, TrueIn (base (W.pull e) S c p) (b.at g)) := by
    intro cl g
    refine and_congr Iff.rfl (and_congr Tm.retext_eq_leaf (and_congr ?_ ?_))
    · rw [show (cl.params.map fun x => (g x).retext e) = (cl.params.map g).map (Tm.retext e) by
        simp [Function.comp_def]]
      simp only [Atom.retext]
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact ⟨fun h => h.imp (fun _ _ => (Tm.isInstance_retext_iff e).1),
        fun h => h.imp (fun _ _ => (Tm.isInstance_retext_iff e).2)⟩
    · simp only [Clause.retext, List.forall_mem_map, Atom.at_retext, trueIn_retext e (mem_base_retext e hS c p)]
  constructor
  · rintro ⟨cl', hcl, g', h⟩
    obtain ⟨cl, rfl⟩ : ∃ cl : Clause TS, cl.retext e = cl' :=
      ⟨cl'.retext e.symm, Clause.retext_cancel (e_cancel' e) cl'⟩
    obtain ⟨g, rfl⟩ : ∃ g : Var → Tm Ag, (fun x => (g x).retext e) = g' :=
      ⟨fun x => (g' x).retext e.symm, funext fun x => Tm.retext_cancel (e_cancel' e) _⟩
    exact ⟨cl, (hS.clause _ _).1 hcl, g, (key cl g).1 h⟩
  · rintro ⟨cl, hcl, g, h⟩
    exact ⟨cl.retext e, (hS.clause _ _).2 hcl, fun x => (g x).retext e, (key cl g).2 h⟩

theorem holds_retext {W : World TS Ag} {S S' : Sig TS} (hS : SigRel e S S') (c : Config Ag)
    (b : List (PLit Ag)) :
    Holds W S' (retextConf e c) (b.map (Lit.retext e)) ↔ Holds (W.pull e) S c b := by
  simp only [Holds, List.forall_mem_map]
  apply forall₂_congr
  intro l _
  exact and_congr (imp_congr Iff.rfl (trueAt_retext e hS c l.agent l.atom))
    (imp_congr Iff.rfl (not_congr (trueAt_retext e hS c l.agent l.atom)))

theorem Lit.retext_mem_map {A α : Type} {l : Lit A (Tm α)} {h : List (Lit A (Tm α))} :
    l.retext e ∈ h.map (Lit.retext e) ↔ l ∈ h :=
  List.mem_map_of_injective (Lit.retext_injective (e_cancel e))

theorem countsAt_retext {S S' : Sig TS} (hS : SigRel e S S') (s : Atom (Tm (Option Ag)))
    (a : GAtom Ag) (n m : ℤ) : CountsAt S' (s.retext e) (a.retext e) n m ↔ CountsAt S s a n m := by
  refine and_congr (hS.counted _) (and_congr (Pred.retext_eq_iff e) ?_)
  have hmap : ∀ (f : String → String) (ts : List (Tm Ag)),
      (ts.map (Tm.map some)).map (Tm.retext f) = (ts.map (Tm.retext f)).map (Tm.map some) := by
    intro f ts
    simp only [List.map_map]
    exact List.map_congr_left (fun t _ => Tm.retext_map f some t)
  constructor
  · rintro ⟨ts, h1, h2⟩
    refine ⟨ts.map (Tm.retext e.symm), ?_, ?_⟩
    · have := args_retext_split (e_cancel e) h1
      rw [hmap] at this
      simpa [Const.retext] using this
    · simpa [Const.retext] using args_retext_split (e_cancel e) h2
  · rintro ⟨ts, h1, h2⟩
    refine ⟨ts.map (Tm.retext e), ?_, ?_⟩
    · simp only [Atom.retext, h1, List.map_append, hmap]
      simp [Const.retext]
    · simp [Atom.retext, h2, Const.retext]

theorem Atom.setLast_retext (f : String → String) (a : GAtom Ag) (m : ℤ) :
    (a.retext f).setLast m = (a.setLast m).retext f := by
  simp [Atom.setLast, Atom.retext, Const.retext, List.map_dropLast]

theorem exists_map_iff {α β : Type} {f : α → β} {l : List α} {Q : β → Prop} :
    (∃ y ∈ l.map f, Q y) ↔ ∃ x ∈ l, Q (f x) := by
  simp

theorem remove_retext {S S' : Sig TS} (hS : SigRel e S S') (h : List (GLit Ag)) (p : Ag)
    (s : LocalState Ag) :
    remove S' (h.map (Lit.retext e)) p (Atom.retext e '' s) = Atom.retext e '' remove S h p s := by
  ext a'
  obtain ⟨a, rfl⟩ := Atom.retext_surjective e a'
  rw [Atom.retext_mem_image]
  simp only [remove, Set.mem_ofPred_eq, Atom.retext_mem_image, List.forall_mem_map,
    exists_map_iff, Set.exists_mem_image, Atom.setLast_retext]
  simp only [Lit.retext, Atom.isInstance_retext_iff, countsAt_retext e hS,
    (Atom.retext_injective (α := Ag) (e_cancel e)).eq_iff]

theorem add_retext {S S' : Sig TS} (hS : SigRel e S S') (h : List (GLit Ag)) (p : Ag)
    (s : LocalState Ag) :
    add S' (h.map (Lit.retext e)) p (Atom.retext e '' s) = Atom.retext e '' add S h p s := by
  ext a'
  obtain ⟨a, rfl⟩ := Atom.retext_surjective e a'
  rw [Atom.retext_mem_image]
  have hc : S'.counted (a.retext e).pred ↔ S.counted a.pred := hS.counted _
  simp only [add, Set.mem_ofPred_eq, Atom.retext_mem_image, List.forall_mem_map,
    exists_map_iff, Set.exists_mem_image, Set.forall_mem_image, Atom.setLast_retext, hc]
  simp only [Lit.retext, countsAt_retext e hS, Atom.up_retext,
    (Atom.retext_injective (α := Ag) (e_cancel e)).eq_iff,
    (Atom.retext_injective (α := Option Ag) (e_cancel e)).eq_iff]

theorem produce_retext {S S' : Sig TS} (hS : SigRel e S S') (c : Config Ag) (h : List (GLit Ag)) :
    produce S' (retextConf e c) (h.map (Lit.retext e)) = retextConf e (produce S c h) := by
  funext p
  simp only [produce, retextConf, remove_retext e hS, add_retext e hS]

theorem undertaken_retext (c : Config Ag) (p : Ag) (T : String) :
    Undertaken (retextConf e c) p (e T) ↔ Undertaken c p T := by
  unfold Undertaken
  rw [← undertakeAtom_retext e T]
  exact Atom.retext_mem_image e

theorem undertakes_retext (W : World TS Ag) (ν : String → String) {S S' : Sig TS}
    (hS : SigRel e S S') (a : Act TS Ag) (p : Ag) (T : String) :
    (a.retext e ν).Undertakes W S' p (e T) ↔ a.Undertakes (W.pull e) S p T := by
  unfold Act.Undertakes
  rw [Act.retext_head W e ν a hS, ← undertakeAtom_retext e T]
  exact Lit.retext_mem_map e (l := (⟨false, p, undertakeAtom T⟩ : GLit Ag))

/-! ## Ready, acts and transitions -/

variable (ν : String ≃ String) {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

theorem Ready.retext {c : Config Ag} {a : Act TS Ag} (h : Ready (W.pull e) 𝒢 c a) :
    Ready W (Contract.retext e ν '' 𝒢) (retextConf e c) (a.retext e ν) where
  body := by
    rw [Act.retext_body]
    exact (holds_retext e (sig_retext e ν 𝒢) c _).2 h.body
  r2 := by
    intro p hp
    rw [Act.retext_participants] at hp
    show Undertaken _ p (e a.contract.text) ∨
      (a.retext e ν).Undertakes W _ p (e a.contract.text)
    rw [undertaken_retext, undertakes_retext e W ν (sig_retext e ν 𝒢)]
    exact h.r2 p hp
  r3 := by
    intro p hp
    rw [Act.retext_created] at hp
    obtain ⟨h1, h2⟩ := h.r3 p hp
    exact ⟨h1, by simp only [retextConf, h2, Set.image_empty]⟩
  r4 := by
    rintro p T hu _ ⟨K, hK, rfl⟩ rfl
    have hu' : a.Undertakes (W.pull e) (sig 𝒢) p K.text :=
      (undertakes_retext e W ν (sig_retext e ν 𝒢) a p K.text).1 hu
    obtain ⟨h1, h2⟩ := h.r4 p K.text hu' K hK rfl
    refine ⟨?_, ?_⟩
    · intro T' hT'
      obtain ⟨T0, hT0, rfl⟩ := List.mem_map.1 hT'
      rw [undertaken_retext, undertakes_retext e W ν (sig_retext e ν 𝒢)]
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
  wellTyped := by
    intro x hx
    simp only [Act.retext, Imp.retext_vars] at hx
    exact h.wellTyped x hx
  one := by
    intro x hx y hy tx ty hxy heq
    simp only [Act.retext, Imp.retext_vars] at hx hy
    exact h.one x hx y hy tx ty hxy (Tm.retext_injective (e_cancel e) heq)
  wf := by
    show ((a.imp.retext e).merge _ (fun x => (a.val x).retext e)).WellFormed _
    rw [Imp.retext_merge e (sig_retext e ν 𝒢)]
    exact h.wf.retext (sig_retext e ν 𝒢)
  creates := by
    intro t
    show (∃ x, ((a.imp.retext e).merge _ (fun x => (a.val x).retext e)).Creates x ∧
      (a.val x).retext e = t) ↔ ∃ x, (a.imp.retext e).Creates x ∧ (a.val x).retext e = t
    rw [Imp.retext_merge e (sig_retext e ν 𝒢)]
    simp only [Imp.retext_creates]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (h.creates (a.val x)).1 ⟨x, hx, rfl⟩
      exact ⟨y, hy, by rw [hyx]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (h.creates (a.val x)).2 ⟨x, hx, rfl⟩
      exact ⟨y, hy, by rw [hyx]⟩

/-- "`μ` carries the acts of Digital `G` one-to-one onto the acts of `G`". -/
theorem Act.Same.retext {a b : Act TS Ag} (h : a.Same (W.pull e) (sig 𝒢) b) :
    (a.retext e ν).Same W (sig (Contract.retext e ν '' 𝒢)) (b.retext e ν) where
  contract := congrArg (Contract.retext e ν) h.contract
  imp := (Imp.retext_parts _ _).trans ((congrArg (Parts.map _ _) h.imp).trans (Imp.retext_parts _ _).symm)
  head l := by simp only [Act.retext_head W e ν _ (sig_retext e ν 𝒢), List.mem_map, h.head]
  body l := by simp only [Act.retext_body, List.mem_map, h.body]
  volition := by rw [Act.retext_volition W e ν (sig_retext e ν 𝒢), Act.retext_volition W e ν (sig_retext e ν 𝒢), h.volition]
  participants := by rw [Act.retext_participants, Act.retext_participants, h.participants]
  created := by rw [Act.retext_created, Act.retext_created, h.created]

/-- Two alternatives are carried to two alternatives. -/
theorem Act.Alternative.retext {a b : Act TS Ag} (h : Act.Alternative (W.pull e) 𝒢 a b) :
    Act.Alternative W (Contract.retext e ν '' 𝒢) (a.retext e ν) (b.retext e ν) := by
  obtain ⟨ha, hb, a', b', h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hn : (a'.retext e ν).contract.named (a'.retext e ν).imp = Imp.retext e '' a'.contract.named a'.imp :=
    Contract.named_retext e.symm_apply_apply ν.injective _ _
  refine ⟨ha.retext e ν, hb.retext e ν, _, _, h1.retext e ν, h2.retext e ν, h3.retext e ν, h4.retext e ν,
    congrArg (Contract.retext e ν) h5, hn ▸ Set.mem_image_of_mem _ h6, fun x hx => ?_⟩
  refine congrArg (Tm.retext e) (h7 x fun D hD => ?_)
  have := hx (D.retext e) (hn ▸ Set.mem_image_of_mem _ hD)
  rwa [Imp.retext_vars] at this

theorem GuardsVolition.retext {p : Ag} {i : Volition TS Ag} (h : GuardsVolition (W.pull e) 𝒢 p i) :
    GuardsVolition W (Contract.retext e ν '' 𝒢) p (i.retext e) := by
  obtain ⟨a, ha, rfl, hg⟩ := h
  exact ⟨a.retext e ν, ha.retext e ν, Act.retext_volition W e ν (sig_retext e ν 𝒢) a,
    by rw [Act.retext_guards]; exact hg⟩

theorem Volition.Over.retext (f : String → String) {i : Volition TS Ag} (h : i.Over P) :
    (i.retext f).Over P := by
  refine ⟨h.1, ?_⟩
  rintro _ ⟨l, hl, rfl⟩ t ht q hq
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
  exact h.2 l hl t0 ht0 q (Tm.occurs_retext.1 hq)

theorem MayBeTaken.retext {s : State TS Ag} {a : Act TS Ag} (h : MayBeTaken (W.pull e) 𝒢 P s a) :
    MayBeTaken W (Contract.retext e ν '' 𝒢) P (s.retext e) (a.retext e ν) where
  isAct := h.isAct.retext e ν
  parts := by
    rw [Act.retext_participants]
    exact h.parts
  ready := h.ready.retext e ν
  willed := by
    intro q hq
    rw [Act.retext_guards] at hq
    rw [Act.retext_volition W e ν (sig_retext e ν 𝒢)]
    exact ⟨(q, a.volition (W.pull e) (sig 𝒢)), h.willed q hq, rfl⟩

theorem Step.retext {s s' : State TS Ag} {l : Label TS Ag} (h : Step (W.pull e) 𝒢 P s l s') :
    Step W (Contract.retext e ν '' 𝒢) P (s.retext e) (l.retext e ν) (s'.retext e) := by
  cases h with
  | @will c w p i hi ho hp hn =>
    show Step W _ P ⟨retextConf e c, retextWill e '' w⟩ (.will p (i.retext e))
      ⟨retextConf e c, retextWill e '' insert (p, i) w⟩
    rw [Set.image_insert_eq]
    refine Step.will (hi.retext e ν) (ho.retext e) (hp.imp id (And.imp id ?_)) ?_
    · exact fun hne h0 => hne (Set.image_eq_empty.1 h0)
    · exact fun hmem => hn ((retextWill_injective (e_cancel e)).mem_set_image.1 hmem)
  | @unwill c w p i hm =>
    show Step W _ P ⟨retextConf e c, retextWill e '' w⟩ (.unwill p (i.retext e))
      ⟨retextConf e c, retextWill e '' (w \ {(p, i)})⟩
    rw [Set.image_sdiff (retextWill_injective (e_cancel e)), Set.image_singleton]
    exact Step.unwill (Set.mem_image_of_mem _ hm)
  | @act s a hm =>
    have hS := sig_retext e ν 𝒢
    have hst : (⟨produce (sig 𝒢) s.conf (a.head (W.pull e) (sig 𝒢)),
        {x ∈ s.wills | x.2 ≠ a.volition (W.pull e) (sig 𝒢)}⟩ : State TS Ag).retext e =
        ⟨produce (sig (Contract.retext e ν '' 𝒢)) (s.retext e).conf
            ((a.retext e ν).head W (sig (Contract.retext e ν '' 𝒢))),
          {x ∈ (s.retext e).wills |
            x.2 ≠ (a.retext e ν).volition W (sig (Contract.retext e ν '' 𝒢))}⟩ := by
      simp only [State.retext, Act.retext_head W e ν a hS, produce_retext e hS,
        Act.retext_volition W e ν hS, State.mk.injEq, true_and]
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

theorem MayBeTaken.of_retext {s : State TS Ag} {a : Act TS Ag}
    (h : MayBeTaken W (Contract.retext e ν '' 𝒢) P (s.retext e) a) :
    MayBeTaken (W.pull e) 𝒢 P s (a.retext e.symm ν.symm) := by
  have h' : MayBeTaken ((W.pull e).pull e.symm) (Contract.retext e ν '' 𝒢) P (s.retext e) a := by
    rw [World.pull_pull]
    exact h
  have := MayBeTaken.retext e.symm ν.symm h'
  rwa [Contract.image_retext_cancel (e_cancel e) (e_cancel ν), State.retext_cancel (e_cancel e)]
    at this

theorem Act.Alternative.of_retext {a b : Act TS Ag}
    (h : Act.Alternative W (Contract.retext e ν '' 𝒢) a b) :
    Act.Alternative (W.pull e) 𝒢 (a.retext e.symm ν.symm) (b.retext e.symm ν.symm) := by
  have h' : Act.Alternative ((W.pull e).pull e.symm) (Contract.retext e ν '' 𝒢) a b := by
    rw [World.pull_pull]
    exact h
  have := h'.retext e.symm ν.symm
  rwa [Contract.image_retext_cancel (e_cancel e) (e_cancel ν)] at this

/-- The sets of guards of an act: those of its ground instances, by Definition (Alternatives and volition) of the
Calculus. -/
def _root_.Grassroots.Calculus.Act.guardSets (W : World TS Ag) (𝒢 : Set (Contract TS)) (a : Act TS Ag) :
    Set (Set Ag) := {Q | ∃ b : Act TS Ag, a.Same W (sig 𝒢) b ∧ b.IsAct W 𝒢 ∧ b.guards W = Q}

theorem Act.guardSets_retext (a : Act TS Ag) :
    (a.retext e ν).guardSets W (Contract.retext e ν '' 𝒢) = a.guardSets (W.pull e) 𝒢 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b, h1, h2, rfl⟩
    have key : ∀ W0 : World TS Ag, (W.pull e).pull e.symm = W0 → ∀ 𝒢0, 𝒢0 = Contract.retext e ν '' 𝒢 →
        (a.retext e ν).Same W0 (sig 𝒢0) b → b.IsAct W0 𝒢0 →
        ∃ b' : Act TS Ag, a.Same (W.pull e) (sig 𝒢) b' ∧ b'.IsAct (W.pull e) 𝒢 ∧ b'.guards (W.pull e) = b.guards W0 := by
      rintro _ rfl _ rfl h1 h2
      have h1' := h1.retext e.symm ν.symm
      have h2' := h2.retext e.symm ν.symm
      rw [Contract.image_retext_cancel (e_cancel e) (e_cancel ν)] at h1' h2'
      rw [Act.retext_cancel (e_cancel e) (e_cancel ν)] at h1'
      exact ⟨_, h1', h2', Act.retext_guards _ _ _ _⟩
    exact key W (World.pull_pull W e) _ rfl h1 h2
  · rintro _ ⟨b, h1, h2, rfl⟩
    exact ⟨_, h1.retext e ν, h2.retext e ν, Act.retext_guards W e ν b⟩

/-- An act that may be taken by `Q` is carried to one that may be taken by `Q`. -/
theorem MayBeTakenBy.of_retext {s : State TS Ag} {a : Act TS Ag} {Q : Set Ag}
    (h : MayBeTakenBy W (Contract.retext e ν '' 𝒢) P (s.retext e) a Q) :
    MayBeTakenBy (W.pull e) 𝒢 P s (a.retext e.symm ν.symm) Q := by
  obtain ⟨b, hs, hm, hQ⟩ := h
  have hs' : a.Same ((W.pull e).pull e.symm) (sig (Contract.retext e ν '' 𝒢)) b := by
    rw [World.pull_pull]
    exact hs
  have := hs'.retext e.symm ν.symm
  rw [Contract.image_retext_cancel (e_cancel e) (e_cancel ν)] at this
  refine ⟨_, this, hm.of_retext e ν, ?_⟩
  rw [← hQ, ← Act.retext_guards W e ν, Act.retext_cancel (e_cancel' e) (e_cancel' ν)]

/-- A correct run is carried to a correct run. -/
theorem Run.retext_correct (r : Run (W.pull e) 𝒢 P) (hc : r.Correct) :
    (r.retext e ν).Correct := by
  intro a' Q n hen
  have ha' := Act.retext_cancel (e_cancel' e) (e_cancel' ν) a'
  obtain ⟨m, hm, b, hb, hab⟩ := hc (a'.retext e.symm ν.symm) Q n
    (fun m hm => let ⟨b, h1, h2⟩ := hen m hm; ⟨_, h1.of_retext e ν, h2.of_retext e ν⟩)
  refine ⟨m, hm, b.retext e ν, ?_, ?_⟩
  · show (r.label m).map (Label.retext e ν) = some (.act (b.retext e ν))
    rw [hb]
    rfl
  · rw [← ha']
    exact hab.retext e ν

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
