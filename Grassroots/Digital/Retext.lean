/-
A set of contracts with other canonical texts.  Grassroots Contracts: The Digital Sphere,
Section 3, Definition (The map μ): "The map `μ` carries the canonical text of Digital `G` to that of `G`, for
each `G ∈ 𝒢`, as a value of the type contract, also inside a compound term, and as the text of a predicate."  Here are a map of the canonical
texts, on terms, atoms, implications, contracts and acts, and its facts.
Source: EShapiro2/DigitalRealisation-of-Grassroots-Contracts, commit db67f26a, main.tex; and
EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 06c348d1, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Meeting
import Mathlib.Logic.Equiv.Defs

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {α β : Type}

/-! ## Terms -/

/-- A constant with `f(T)` for the canonical text `T`. -/
def Const.retext (f : String → String) : Const → Const
  | .text s => .text (f s)
  | .int n => .int n
  | .rat q => .rat q
  | .str s => .str s

theorem Const.retext_retext (f g : String → String) (c : Const) :
    (c.retext f).retext g = c.retext (g ∘ f) := by
  cases c <;> rfl

theorem Const.retext_id (c : Const) : c.retext id = c := by
  cases c <;> rfl

namespace Tm

/-- A term with `f(T)` for each canonical text `T`, "also inside a compound term".
"The map `μ` carries the canonical text of Digital `G` to that of `G`, for each `G ∈ 𝒢`, as a value of the type
contract, also inside a compound term, and as the text of a predicate."
Difference: representation.  Decision 38. -/
def retext (f : String → String) : Tm α → Tm α
  | leaf a => leaf a
  | const c => const (c.retext f)
  | app g ts => app g (ts.map (retext f))

@[simp] theorem retext_leaf (f : String → String) (a : α) : retext f (leaf a) = leaf a := by
  simp [retext]
@[simp] theorem retext_const (f : String → String) (c : Const) :
    retext f (const c : Tm α) = const (c.retext f) := by simp [retext]
@[simp] theorem retext_app (f : String → String) (g : String) (ts : List (Tm α)) :
    retext f (app g ts) = app g (ts.map (retext f)) := by simp [retext]

theorem retext_retext (f g : String → String) (t : Tm α) :
    retext g (retext f t) = retext (g ∘ f) t := by
  induction t using induct with
  | hleaf a => simp
  | hconst c => simp [Const.retext_retext]
  | happ h ts ih =>
    simp only [retext_app, List.map_map, app.injEq, true_and]
    exact List.map_congr_left (fun t ht => ih t ht)

theorem retext_id (t : Tm α) : retext id t = t := by
  induction t using induct with
  | hleaf a => simp
  | hconst c => simp [Const.retext_id]
  | happ h ts ih =>
    simp only [retext_app, app.injEq, true_and]
    conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left (fun t ht => by simpa using ih t ht)

theorem retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (t : Tm α) :
    retext g (retext f t) = t := by
  rw [retext_retext, show g ∘ f = id from funext h, retext_id]

theorem retext_bind (f : String → String) (σ : α → Tm β) (t : Tm α) :
    retext f (bind σ t) = bind (fun a => retext f (σ a)) (retext f t) := by
  induction t using induct with
  | hleaf a => simp
  | hconst c => simp
  | happ h ts ih =>
    simp only [bind_app, retext_app, List.map_map, app.injEq, true_and]
    exact List.map_congr_left (fun t ht => ih t ht)

theorem retext_map (f : String → String) (g : α → β) (t : Tm α) :
    retext f (map g t) = map g (retext f t) := by
  simp [map, retext_bind]

@[simp] theorem occurs_retext {f : String → String} {a : α} {t : Tm α} :
    Occurs a (retext f t) ↔ Occurs a t := by
  induction t using induct with
  | hleaf b => simp
  | hconst c => simp
  | happ h ts ih =>
    simp only [retext_app, occurs_app, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, ho⟩
      exact ⟨t, ht, (ih t ht).1 ho⟩
    · rintro ⟨t, ht, ho⟩
      exact ⟨_, ⟨t, ht, rfl⟩, (ih t ht).2 ho⟩

theorem retext_eq_leaf {f : String → String} {t : Tm α} {a : α} :
    retext f t = leaf a ↔ t = leaf a := by
  cases t <;> simp

/-- An instance of a term with the anonymous variable, with other canonical texts. -/
theorem IsInstance.retext (f : String → String) {pat : Tm (Option α)} {t : Tm α}
    (h : IsInstance pat t) : IsInstance (Tm.retext f pat) (Tm.retext f t) := by
  obtain ⟨r, rfl, rfl⟩ := h
  refine ⟨Tm.map (Sum.map id (Tm.retext f)) (Tm.retext f r), ?_, ?_⟩
  · rw [retext_map]
    simp only [Tm.map, bind_bind, bind_leaf]
    congr 1
    funext x
    cases x <;> rfl
  · rw [retext_bind]
    simp only [Tm.map, bind_bind, bind_leaf]
    congr 1
    funext x
    cases x <;> simp

end Tm

/-! ## Atoms and literals -/

/-- A predicate with `f(T)` for the canonical text `T` of the contract that declares it. -/
def Pred.retext (f : String → String) : Pred → Pred
  | .decl T n => .decl (f T) n
  | .person => .person
  | .undertake => .undertake

theorem Pred.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (φ : Pred) :
    (φ.retext f).retext g = φ := by
  cases φ <;> simp [Pred.retext, h]

/-- "A predicate that Digital `G` declares, other than `person`, is the pair of its canonical text and a name
(S3 of the Calculus).  So `μ` is applied to atoms".
Difference: representation.  Decision 38. -/
def Atom.retext (f : String → String) (a : Atom (Tm α)) : Atom (Tm α) :=
  ⟨a.pred.retext f, a.args.map (Tm.retext f)⟩

theorem Atom.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (a : Atom (Tm α)) :
    (a.retext f).retext g = a := by
  cases a with
  | mk φ args =>
    simp only [Atom.retext, Pred.retext_cancel h, List.map_map, Atom.mk.injEq, true_and]
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left (fun t _ => Tm.retext_cancel h t)

/-- A literal with `f(T)` for each canonical text `T`: "So `μ` is applied to atoms". -/
def Lit.retext {A : Type} (f : String → String) (l : Lit A (Tm α)) : Lit A (Tm α) :=
  ⟨l.neg, l.agent, l.atom.retext f⟩

theorem Lit.retext_cancel {A : Type} {f g : String → String} (h : ∀ s, g (f s) = s)
    (l : Lit A (Tm α)) : (l.retext f).retext g = l := by
  cases l
  simp only [Lit.retext, Atom.retext_cancel h]

theorem Atom.retext_injective {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (Atom.retext f : Atom (Tm α) → Atom (Tm α)) :=
  Function.LeftInverse.injective (g := Atom.retext g) (Atom.retext_cancel h)

theorem Lit.retext_injective {A : Type} {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (Lit.retext f : Lit A (Tm α) → Lit A (Tm α)) :=
  Function.LeftInverse.injective (g := Lit.retext g) (Lit.retext_cancel h)

theorem Tm.retext_injective {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (Tm.retext f : Tm α → Tm α) :=
  Function.LeftInverse.injective (g := Tm.retext g) (Tm.retext_cancel h)

theorem Pred.retext_injective {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (Pred.retext f) :=
  Function.LeftInverse.injective (g := Pred.retext g) (Pred.retext_cancel h)

@[simp] theorem undertakeAtom_retext (f : String → String) (T : String) :
    (undertakeAtom T : Atom (Tm α)).retext f = undertakeAtom (f T) := by
  simp [Atom.retext, undertakeAtom, textTm, Pred.retext, Const.retext]

/-! ## Implications -/

/-- An implication with `f(T)` for each canonical text `T`. -/
def Imp.retext (f : String → String) (C : Imp TS) : Imp TS where
  head := C.head.map (Lit.retext f)
  body := C.body.map (Lit.retext f)
  guards := C.guards
  ty := C.ty
  one := C.one

namespace Imp
variable (f : String → String) (C : Imp TS)

@[simp] theorem retext_agents : (C.retext f).agents = C.agents := by
  ext x
  simp [agents, retext, Lit.retext]

@[simp] theorem retext_headVars : (C.retext f).headVars = C.headVars := by
  ext x
  simp [headVars, retext, Lit.retext, Atom.retext]

@[simp] theorem retext_bodyVars : (C.retext f).bodyVars = C.bodyVars := by
  ext x
  simp [bodyVars, retext, Lit.retext, Atom.retext]

@[simp] theorem retext_vars : (C.retext f).vars = C.vars := by
  simp [vars, retext_headVars, retext_bodyVars]
  rfl

@[simp] theorem retext_guards : (C.retext f).guards = C.guards := rfl
@[simp] theorem retext_ty : (C.retext f).ty = C.ty := rfl
@[simp] theorem retext_one : (C.retext f).one = C.one := rfl

theorem retext_creates {x : Var} : (C.retext f).Creates x ↔ C.Creates x := by
  simp only [Creates, retext_agents, retext_bodyVars, retext_guards]

theorem Same.retext {C D : Imp TS} (h : C.Same D) : (C.retext f).Same (D.retext f) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  refine ⟨⟨fun l => ?_, fun l => ?_, h3⟩, by simpa only [retext_vars, retext_ty] using h4, h5⟩
  · simp only [Imp.retext, List.mem_map, h1]
  · simp only [Imp.retext, List.mem_map, h2]

theorem OneNamed.retext {C D : Imp TS} (h : C.OneNamed D) : (C.retext f).OneNamed (D.retext f) where
  agents x hx := by rw [retext_agents] at hx ⊢; exact h.agents x hx
  one := h.one
  creates x hx := (retext_creates f D).2 (h.creates x ((retext_creates f C).1 hx))
  head x hx := by rw [retext_headVars] at hx; rw [retext_vars]; exact h.head x hx

open Classical in
theorem retext_createdList : (C.retext f).createdList = C.createdList := by
  simp only [createdList, retext, List.map_map]
  have : (fun l : HLit => l.agent) ∘ Lit.retext f = fun l : HLit => l.agent := rfl
  rw [this]
  apply List.filter_congr
  intro x _
  exact decide_eq_decide.2 (retext_creates f C)

end Imp

/-! ## Contracts -/

/-- A clause with `f(T)` for each canonical text `T`. -/
def Clause.retext (f : String → String) (cl : Clause TS) : Clause TS :=
  { cl with body := cl.body.map (Atom.retext f) }

/-- A declaration with `f(T)` for each canonical text `T`. -/
def Decl.retext (f : String → String) (d : Decl TS) : Decl TS :=
  { d with pred := d.pred.retext f, origin := f d.origin, clause := d.clause.map (Clause.retext f) }

/-- An implication of a contract, with `f(T)` for each canonical text `T`, and `ν(n)` for the
name `n` of the contract of its origin. -/
def NamedImp.retext (f ν : String → String) (n : NamedImp TS) : NamedImp TS :=
  ⟨n.name, n.imp.retext f, ν n.originContract, n.originName, n.originImp.retext f⟩

/-- A contract with `f(T)` for each canonical text `T` and `ν(n)` for each name `n` of a
contract.  "For each `G ∈ 𝒢`, Digital `G` is `G` with Digital `G′` in place of each contract `G′` among its
supercontracts and in the origins of its predicates and implications.  Its terms of the type contract have
the canonical text of Digital `G′` in place of that of `G′`."
Difference: representation.  Decisions 39, 41. -/
def Contract.retext (f ν : String → String) (G : Contract TS) : Contract TS where
  name := ν G.name
  text := f G.text
  decls := G.decls.map (Decl.retext f)
  imps := G.imps.map (NamedImp.retext f ν)
  supers := G.supers.map f

namespace Contract
variable (f ν : String → String) (G : Contract TS)

theorem undLit_retext (x : Var) (T : String) : (undLit x T).retext f = undLit x (f T) := by
  simp [undLit, Lit.retext]

theorem impliedUndertaking_retext :
    ((G.retext f ν).impliedUndertaking : Imp TS) = (G.impliedUndertaking : Imp TS).retext f := by
  simp [impliedUndertaking, Imp.retext, Contract.retext, Imp.personLit, Lit.retext,
    Atom.retext, Pred.retext, undLit, undertakeAtom, textTm, Const.retext,
    Function.comp_def]

theorem withUndertakings_retext (C : Imp TS) :
    (G.retext f ν).withUndertakings (C.retext f) = (G.withUndertakings C).retext f := by
  have h : ∀ x : Var, List.map (Lit.retext f) (List.map (undLit x) (G.text :: G.supers)) =
      List.map (undLit x) (f G.text :: List.map f G.supers) := by
    intro x
    simp [undLit_retext, Function.comp_def]
  have hc := Imp.retext_createdList f C
  simp only [withUndertakings, hc]
  simp only [Imp.retext, Contract.retext, List.map_append, List.map_flatMap, h]

variable {f ν G}

theorem ImpIn.retext {C : Imp TS} (h : G.ImpIn C) : (G.retext f ν).ImpIn (C.retext f) := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · exact Or.inl (impliedUndertaking_retext f ν G).symm
  · exact Or.inr ⟨n.retext f ν, List.mem_map_of_mem hn, (withUndertakings_retext f ν G n.imp).symm⟩

theorem ImpIn.of_retext {C' : Imp TS} (h : (G.retext f ν).ImpIn C') :
    ∃ C, G.ImpIn C ∧ C' = C.retext f := by
  rcases h with rfl | ⟨n', hn', rfl⟩
  · exact ⟨_, Or.inl rfl, impliedUndertaking_retext f ν G⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hn'
    exact ⟨_, Or.inr ⟨n, hn, rfl⟩, withUndertakings_retext f ν G n.imp⟩

end Contract

/-! ## A map and its inverse -/

theorem map_cancel {α β : Type} {f : α → β} {g : β → α} (h : ∀ x, g (f x) = x) (l : List α) :
    (l.map f).map g = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.map_cons, h, ih]

theorem Imp.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (C : Imp TS) :
    (C.retext f).retext g = C := by
  cases C
  simp only [Imp.retext, map_cancel (Lit.retext_cancel h)]

theorem Imp.retext_injective {f g : String → String} (h : ∀ s, g (f s) = s) :
    Function.Injective (Imp.retext f : Imp TS → Imp TS) :=
  Function.LeftInverse.injective (g := Imp.retext g) (Imp.retext_cancel h)

/-- The named acts of a contract are carried to the named acts of its image. -/
theorem Contract.named_retext {f g ν : String → String} (h : ∀ s, g (f s) = s) (hν : Function.Injective ν)
    (G : Contract TS) (C : Imp TS) : (G.retext f ν).named (C.retext f) = Imp.retext f '' G.named C := by
  have key (n m : NamedImp TS) : (n.retext f ν).SameAct (m.retext f ν) ↔ n.SameAct m :=
    and_congr hν.eq_iff Iff.rfl
  ext D
  constructor
  · rintro (rfl | ⟨n', hn, m', hm, hs, h1, rfl⟩)
    · exact ⟨C, named_self, rfl⟩
    · obtain ⟨n, hn', rfl⟩ := List.mem_map.1 hn
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hm
      refine ⟨_, Or.inr ⟨n, hn', m, hm', (key n m).1 hs, ?_, rfl⟩, (withUndertakings_retext f ν G m.imp).symm⟩
      exact Imp.retext_injective h (h1.trans (withUndertakings_retext f ν G n.imp))
  · rintro ⟨D, rfl | ⟨n, hn, m, hm, hs, rfl, rfl⟩, rfl⟩
    · exact named_self
    · exact Or.inr ⟨n.retext f ν, List.mem_map_of_mem hn, m.retext f ν, List.mem_map_of_mem hm, (key n m).2 hs,
        (withUndertakings_retext f ν G n.imp).symm, (withUndertakings_retext f ν G m.imp).symm⟩

theorem Clause.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (cl : Clause TS) :
    (cl.retext f).retext g = cl := by
  cases cl
  simp only [Clause.retext, map_cancel (Atom.retext_cancel h)]

theorem Decl.retext_cancel {f g : String → String} (h : ∀ s, g (f s) = s) (d : Decl TS) :
    (d.retext f).retext g = d := by
  obtain ⟨_, _, _, _, _, _, _, cl⟩ := d
  cases cl <;> simp [Decl.retext, Pred.retext_cancel h, h, Clause.retext_cancel h]

theorem NamedImp.retext_cancel {f g ν ν' : String → String} (h : ∀ s, g (f s) = s)
    (hν : ∀ s, ν' (ν s) = s) (n : NamedImp TS) : (n.retext f ν).retext g ν' = n := by
  cases n
  simp only [NamedImp.retext, Imp.retext_cancel h, hν]

theorem Contract.retext_cancel {f g ν ν' : String → String} (h : ∀ s, g (f s) = s)
    (hν : ∀ s, ν' (ν s) = s) (G : Contract TS) : (G.retext f ν).retext g ν' = G := by
  cases G
  simp only [Contract.retext, map_cancel (Decl.retext_cancel h),
    map_cancel (NamedImp.retext_cancel h hν), map_cancel h, h, hν]

theorem Contract.image_retext_cancel {f g ν ν' : String → String} (h : ∀ s, g (f s) = s)
    (hν : ∀ s, ν' (ν s) = s) (𝒢 : Set (Contract TS)) :
    Contract.retext g ν' '' (Contract.retext f ν '' 𝒢) = 𝒢 := by
  rw [Set.image_image]
  simp only [Contract.retext_cancel h hν, Set.image_id']

/-! ## Further facts of an implication -/

theorem Lit.ren_retext (f : String → String) (ρ : Var → Var) (l : BLit) :
    Lit.ren ρ (Lit.retext f l) = Lit.retext f (Lit.ren ρ l) := by
  simp only [Lit.ren, Lit.retext, Atom.retext, List.map_map, Lit.mk.injEq, Atom.mk.injEq, true_and]
  exact List.map_congr_left (fun t _ => (Tm.retext_map f (Option.map ρ) t).symm)

theorem Lit.inst_retext (f : String → String) (σ : Var → Tm Var) (ρ : Var → Var) (l : BLit) :
    Lit.inst (fun v => Tm.retext f (σ v)) ρ (Lit.retext f l) = Lit.retext f (Lit.inst σ ρ l) := by
  simp only [Lit.inst, Lit.retext, Atom.retext, List.map_map, Lit.mk.injEq, Atom.mk.injEq, true_and]
  refine List.map_congr_left (fun t _ => ?_)
  simp only [Function.comp, Tm.retext_bind]
  congr 1
  funext o
  cases o <;> simp [bodyVal, Tm.retext_map]

@[simp] theorem Imp.personLit_retext (f : String → String) (x : Var) :
    Lit.retext f (Imp.personLit x) = Imp.personLit x := by
  simp [Imp.personLit, Lit.retext, Atom.retext, Pred.retext]

theorem Imp.inst_retext (f : String → String) (C : Imp TS) (σ : Var → Tm Var) (ρ : Var → Var)
    (ty : Var → TS.Ty) :
    (C.retext f).inst (fun v => Tm.retext f (σ v)) ρ ty = (C.inst σ ρ ty).retext f := by
  simp only [Imp.inst, Imp.retext, List.map_map, Imp.mk.injEq, and_true]
  exact ⟨List.map_congr_left (fun l _ => Lit.inst_retext f σ ρ l),
    List.map_congr_left (fun l _ => Lit.inst_retext f σ ρ l)⟩

theorem Imp.Terms.retext (f : String → String) {C C' : Imp TS} {σ : Var → Tm Var} {ρ : Var → Var}
    (h : C.Terms C' σ ρ) : (C.retext f).Terms (C'.retext f) (fun v => Tm.retext f (σ v)) ρ where
  over := by
    intro x hx tx
    rw [Imp.retext_vars] at hx
    exact ⟨by rw [(h.over x hx tx).1, Tm.retext_leaf], (h.over x hx tx).2⟩
  one := by
    intro x hx y hy
    rw [Imp.retext_vars] at hx hy
    exact h.one x hx y hy

theorem Imp.Augments.retext (f : String → String) {C' C : Imp TS} (h : C'.Augments C) :
    (C'.retext f).Augments (C.retext f) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, h3, ?_⟩
  · intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact List.mem_map_of_mem (h1 l0 hl0)
  · intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact List.mem_map_of_mem (h2 l0 hl0)
  · intro x hx
    rw [Imp.retext_agents] at hx
    rw [Imp.retext_creates, Imp.retext_creates]
    exact h4 x hx

theorem Imp.Introductory.retext (f : String → String) {C : Imp TS} (h : C.Introductory) :
    (C.retext f).Introductory := by
  obtain ⟨x, y, hxy, hag, hx, hy, hb, hneg, h1, h2⟩ := h
  refine ⟨x, y, hxy, ?_, hx, hy, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [Imp.retext_agents]
    exact hag z
  · intro l
    constructor
    · intro hl
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      rcases (hb l0).1 hl0 with rfl | rfl
      · exact Or.inl (Imp.personLit_retext f x)
      · exact Or.inr (Imp.personLit_retext f y)
    · rintro (rfl | rfl)
      · rw [← Imp.personLit_retext f x]
        exact List.mem_map_of_mem ((hb _).2 (Or.inl rfl))
      · rw [← Imp.personLit_retext f y]
        exact List.mem_map_of_mem ((hb _).2 (Or.inr rfl))
  · intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    exact hneg l0 hl0
  · intro l hl ha
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t, ht, ho⟩ := h1 l0 hl0 ha
    exact ⟨t.retext f, List.mem_map_of_mem ht, Tm.occurs_retext.2 ho⟩
  · intro l hl ha
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t, ht, ho⟩ := h2 l0 hl0 ha
    exact ⟨t.retext f, List.mem_map_of_mem ht, Tm.occurs_retext.2 ho⟩

theorem bodyVal_retext {α β : Type} (f : String → String) (g : β → Tm α) (o : Option β) :
    bodyVal (fun x => (g x).retext f) o = (bodyVal g o).retext f := by
  cases o with
  | none => simp [bodyVal]
  | some x => simp [bodyVal, Tm.retext_map]

theorem bind_bodyVal_retext {α β : Type} (f : String → String) (g : β → Tm α)
    (t : Tm (Option β)) : Tm.bind (bodyVal fun x => (g x).retext f) (t.retext f) =
      (Tm.bind (bodyVal g) t).retext f := by
  rw [Tm.retext_bind]
  congr 1
  funext o
  exact bodyVal_retext f g o

theorem map_bind_bodyVal_retext {α β : Type} (f : String → String) (g : β → Tm α)
    (ts : List (Tm (Option β))) :
    (ts.map (Tm.retext f)).map (Tm.bind (bodyVal fun x => (g x).retext f)) =
      (ts.map (Tm.bind (bodyVal g))).map (Tm.retext f) := by
  simp only [List.map_map]
  exact List.map_congr_left (fun t _ => bind_bodyVal_retext f g t)

/-- A list of terms that, with `f(T)` for each canonical text `T`, is `ts ++ [u]`. -/
theorem args_retext_split {α : Type} {f g : String → String} (h : ∀ s, g (f s) = s)
    {l ts : List (Tm α)} {u : Tm α} (hl : l.map (Tm.retext f) = ts ++ [u]) :
    l = ts.map (Tm.retext g) ++ [u.retext g] := by
  have := congrArg (List.map (Tm.retext g)) hl
  rw [map_cancel (Tm.retext_cancel h)] at this
  simpa using this

theorem Imp.CommonInstance.retext (f : String → String) {s s' : Atom (Tm (Option Var))}
    (h : Imp.CommonInstance s s') : Imp.CommonInstance (s.retext f) (s'.retext f) := by
  obtain ⟨hp, g, g', u, h1, h2⟩ := h
  refine ⟨congrArg (Pred.retext f) hp, fun v => (g v).retext f, fun v => (g' v).retext f,
    u.map (Tm.retext f), ?_, ?_⟩
  · simp only [Atom.retext]
    rw [map_bind_bodyVal_retext, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h1.imp (fun _ _ h => h.retext f)
  · simp only [Atom.retext]
    rw [map_bind_bodyVal_retext, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h2.imp (fun _ _ h => h.retext f)

theorem Imp.InstanceOf.retext (f : String → String) {s s' : Atom (Tm (Option Var))}
    (h : Imp.InstanceOf s s') : Imp.InstanceOf (s.retext f) (s'.retext f) := by
  obtain ⟨hp, u, h1, h2⟩ := h
  refine ⟨congrArg (Pred.retext f) hp, u.map (Tm.retext f), ?_, ?_⟩
  · simp only [Atom.retext, h1, List.map_map]
    exact List.map_congr_left (fun t _ => Tm.retext_map f some t)
  · simp only [Atom.retext, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h2.imp (fun _ _ h => h.retext f)

end Grassroots.Calculus
