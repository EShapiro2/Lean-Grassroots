/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 6 (A Check of the Contracts),
"The check on the implications".
Source: EShapiro2/IVMAT, commit 062315d, sections/check.tex, with the 2 items of
docs/marked-2026-12-30-check.md, which Udi has not approved.
-/
import Grassroots.IVMAT.Find

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

open Grassroots.Calculus

/-! ## Substitutions -/

/-- An atom of an implication with no anonymous variable. -/
abbrev VAtom := Atom (Tm Var)
/-- An atom of an implication. -/
abbrev BAtom := Atom (Tm (Option Var))

/-- An atom of an implication under a substitution; an anonymous variable stays. -/
def bsub {Z : Type} (θ : Var → Tm Z) (s : BAtom) : Atom (Tm (Option Z)) :=
  ⟨s.pred, s.args.map (Tm.bind (bodyVal θ))⟩

/-- An atom with no anonymous variable under a substitution. -/
def vsub {Z : Type} (θ : Var → Tm Z) (v : VAtom) : Atom (Tm Z) := ⟨v.pred, v.args.map (Tm.bind θ)⟩

theorem bsub_up {Z : Type} (θ : Var → Tm Z) (v : VAtom) : bsub θ v.up = (vsub θ v).up := by
  simp only [bsub, vsub, Atom.up, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => bind_bodyVal_map_some θ t

theorem isInstance_sub {Z : Type} (θ : Var → Tm Z) {s : BAtom} {v : VAtom} (h : Atom.IsInstance s v) :
    Atom.IsInstance (bsub θ s) (vsub θ v) := by
  refine ⟨h.1, ?_⟩
  simp only [bsub, vsub, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.2.imp fun _ _ h => Tm.IsInstance.value θ h

theorem bsub_undertake {Z : Type} (θ : Var → Tm Z) (T : String) :
    bsub θ (undertakeAtom T) = undertakeAtom T := by simp [bsub, undertakeAtom, textTm]

theorem vsub_undertake {Z : Type} (θ : Var → Tm Z) (T : String) :
    vsub θ (undertakeAtom T) = undertakeAtom T := by simp [vsub, undertakeAtom, textTm]

theorem up_undertake {α : Type} (T : String) : (undertakeAtom T : Atom (Tm α)).up = undertakeAtom T := by
  simp [Atom.up, undertakeAtom, textTm, Tm.map]

/-- A substitution after a substitution. -/
theorem bind_bodyVal_comp {Y Z : Type} (σ : Var → Tm Y) (ρ : Y → Tm Z) (t : Tm (Option Var)) :
    Tm.bind (fun o : Option Y => o.elim (Tm.leaf none) fun y => Tm.map some (ρ y)) (Tm.bind (bodyVal σ) t) =
      Tm.bind (bodyVal fun v => Tm.bind ρ (σ v)) t := by
  rw [Tm.bind_bind]
  congr 1
  funext o
  cases o with
  | none => simp [bodyVal]
  | some v => simp only [bodyVal, Tm.map, Tm.bind_bind, Tm.bind_leaf, Option.elim]

theorem bsub_comp {Y Z : Type} {σ : Var → Tm Y} {ρ : Y → Tm Z} {θ : Var → Tm Z}
    (h : ∀ v, θ v = Tm.bind ρ (σ v)) (s : BAtom) : bsub θ s =
      ⟨(bsub σ s).pred, (bsub σ s).args.map
        (Tm.bind fun o : Option Y => o.elim (Tm.leaf none) fun y => Tm.map some (ρ y))⟩ := by
  obtain rfl : θ = fun v => Tm.bind ρ (σ v) := funext h
  simp only [bsub, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => (bind_bodyVal_comp σ ρ t).symm

theorem vsub_comp {Y Z : Type} {σ : Var → Tm Y} {ρ : Y → Tm Z} {θ : Var → Tm Z}
    (h : ∀ v, θ v = Tm.bind ρ (σ v)) (s : VAtom) : vsub θ s =
      ⟨(vsub σ s).pred, (vsub σ s).args.map (Tm.bind ρ)⟩ := by
  obtain rfl : θ = fun v => Tm.bind ρ (σ v) := funext h
  simp only [vsub, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => by simp [Function.comp, Tm.bind_bind]

/-- An instance stays one under a substitution. -/
theorem isInstance_comp {Y Z : Type} (ρ : Y → Tm Z) {s : Atom (Tm (Option Y))} {v : Atom (Tm Y)}
    (h : Atom.IsInstance s v) : Atom.IsInstance
      ⟨s.pred, s.args.map (Tm.bind fun o : Option Y => o.elim (Tm.leaf none) fun y => Tm.map some (ρ y))⟩
      ⟨v.pred, v.args.map (Tm.bind ρ)⟩ := by
  refine ⟨h.1, ?_⟩
  simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h.2.imp ?_
  rintro _ _ ⟨r, rfl, rfl⟩
  refine ⟨Tm.bind (Sum.elim (fun x => Tm.map Sum.inl (ρ x)) (fun u => Tm.leaf (Sum.inr (Tm.bind ρ u)))) r, ?_, ?_⟩
  · simp only [Tm.map, Tm.bind_bind]
    congr 1; funext o
    cases o <;> simp [Tm.map, Tm.bind_bind]
  · simp only [Tm.bind_bind]
    congr 1; funext o
    cases o <;> simp [Tm.map, Tm.bind_bind, Tm.bind_leaf_eq]

/-! ## The implications of the check -/

variable {TS : TypeSystem}

/-- An implication as the mapping takes it, with one variable in place of each set of variables that have one
agent as their value: with its contract, its variables, its agents and its voters. -/
structure Case (TS : TypeSystem) where
  contract : Contract TS
  imp : Imp TS
  vars : Set Var
  agents : Set Var
  voters : Set Var

/-- "one variable in place of each set": the variables of `C` with one value in `val` are one variable.
"The one variable is a voter if a variable of its set is a voter of `C`." -/
noncomputable def caseOf (𝒢 : Set (Contract TS)) (V : ImpVoters TS) (G : Contract TS) (C : Imp TS) {Z : Type}
    (val : Var → Tm Z) : Case TS where
  contract := G
  imp := C.merge (sig 𝒢) val
  vars := C.rep val '' C.vars
  agents := C.rep val '' C.agents
  voters := C.rep val '' {w | w ∈ C.agents ∧ ((G, C), w) ∈ V}

/-- "So it takes each implication once more for each choice of sets of variables that may have one agent as
their value, with one variable in place of each set."
Difference: representation.  A choice of sets is given by values of the variables.  Decision 172. -/
def IsCase (𝒢 : Set (Contract TS)) (V : ImpVoters TS) (K : Case TS) : Prop :=
  ∃ (G : Contract TS) (C : Imp TS) (Z : Type) (val : Var → Tm Z), G ∈ 𝒢 ∧ G.ImpIn C ∧
    (∀ x ∈ C.vars, ∀ y ∈ C.vars, TS.overAgents (C.ty x) → TS.overAgents (C.ty y) → x ≠ y →
      val x = val y → (x, y) ∈ C.one ∨ (y, x) ∈ C.one) ∧
    (C.merge (sig 𝒢) val).WellFormed (sig 𝒢) ∧ K = caseOf 𝒢 V G C val

/-- "Two variables over agents of one implication then have two agents as their values." -/
def Case.Dist (K : Case TS) {Z : Type} (θ : Var → Tm Z) : Prop :=
  ∀ x ∈ K.vars, ∀ y ∈ K.vars, TS.overAgents (K.imp.ty x) → TS.overAgents (K.imp.ty y) → θ x = θ y → x = y

/-- A condition on the substitutions of two implications. -/
abbrev Unif := ∀ Z : Type, (Var → Tm Z) → (Var → Tm Z) → Prop

/-- The condition holds of some substitutions that keep the variables over agents of each of the two
implications apart. -/
def Meets2 (K K' : Case TS) (U : Unif) : Prop :=
  ∃ (Z : Type) (θ θ' : Var → Tm Z), U Z θ θ' ∧ K.Dist θ ∧ K'.Dist θ'

/-- The substitutions are a most general unifier. -/
def Mgu (U : Unif) {Y : Type} (σ σ' : Var → Tm Y) : Prop :=
  U Y σ σ' ∧ ∀ (Z : Type) (θ θ' : Var → Tm Z), U Z θ θ' →
    ∃ ρ : Y → Tm Z, (∀ v, θ v = Tm.bind ρ (σ v)) ∧ ∀ v, θ' v = Tm.bind ρ (σ' v)

/-- The atom `v` at `x` and the literal `l` are one atom at one agent. -/
def Unifies (x : Var) (v : VAtom) (l : BLit) : Unif := fun _ θ θ' =>
  θ x = θ' l.agent ∧ bsub θ v.up = bsub θ' l.atom

/-- The atom `u` at `q` is an instance of the atom of the literal `l`, at one agent. -/
def Removed (q : Var) (u : VAtom) (l : BLit) : Unif := fun _ θ θ' =>
  θ q = θ' l.agent ∧ Atom.IsInstance (bsub θ' l.atom) (vsub θ u)

variable (𝒢 : Set (Contract TS))

/-- The implication requires or adds the atom `s` at its agent `y`. -/
def Case.Needs (K : Case TS) (y : Var) (s : BAtom) : Prop :=
  ((sig 𝒢).primitive s.pred ∧ (⟨false, y, s⟩ : BLit) ∈ K.imp.body) ∨
  (y ∈ K.agents ∧ s = undertakeAtom K.contract.text) ∨
  (∃ G ∈ 𝒢, ∃ T ∈ G.supers, s = undertakeAtom T ∧ (⟨false, y, undertakeAtom G.text⟩ : BLit) ∈ K.imp.head) ∨
  (⟨false, y, s⟩ : BLit) ∈ K.imp.head

/-- "We prove of two atoms of the implications that each instance of the first rests directly on its instance
of the second.  For this, neither of the two is of a counted predicate.  The first is not `person`, and is not
`φ(x)` at an agent `x` for a reflexive predicate `φ`.  Each implication with a head atom that unifies with the
first requires or adds the second, under the unifier.  Also each implication that removes an atom that unifies
with the second removes each instance of the first, and has no head atom at that agent that unifies with the
first."
The two atoms are of the variables of the implication `K`, at agents of it.
Difference: representation.  Decision 172. -/
structure SDirect (V : ImpVoters TS) (K : Case TS) (x y : Var × VAtom) : Prop where
  agents : x.1 ∈ K.agents ∧ y.1 ∈ K.agents
  primitive : (sig 𝒢).primitive x.2.pred ∧ (sig 𝒢).primitive y.2.pred
  counted : ¬ (sig 𝒢).counted x.2.pred ∧ ¬ (sig 𝒢).counted y.2.pred
  not_person : x.2.pred ≠ Pred.person
  not_self : (sig 𝒢).reflexive x.2.pred → x.2.args ≠ [Tm.leaf x.1] ∧
    ∀ z, x.2.args = [Tm.leaf z] → z ∈ K.vars ∧ TS.overAgents (K.imp.ty z)
  adds : ∀ K', IsCase 𝒢 V K' → ∀ l ∈ K'.imp.head, l.neg = false → Meets2 K K' (Unifies x.1 x.2 l) →
    ∃ (Y : Type) (σ σ' : Var → Tm Y), Mgu (Unifies x.1 x.2 l) σ σ' ∧
      ∃ z s, K'.Needs 𝒢 z s ∧ σ' z = σ y.1 ∧ bsub σ' s = bsub σ y.2.up
  removes : ∀ K', IsCase 𝒢 V K' → ∀ l ∈ K'.imp.head, l.neg = true → Meets2 K K' (Removed y.1 y.2 l) →
    (∃ (Y : Type) (σ σ' : Var → Tm Y), Mgu (Removed y.1 y.2 l) σ σ' ∧
      ∃ l' ∈ K'.imp.head, l'.neg = true ∧ σ' l'.agent = σ x.1 ∧
        Atom.IsInstance (bsub σ' l'.atom) (vsub σ x.2)) ∧
    ∀ l' ∈ K'.imp.head, l'.neg = false →
      ¬ Meets2 K K' fun Z θ θ' => Removed y.1 y.2 l Z θ θ' ∧ Unifies x.1 x.2 l' Z θ θ'

/-- "We prove that an atom rests on another by a chain of such steps". -/
def SRests (V : ImpVoters TS) (K : Case TS) : Var × VAtom → Var × VAtom → Prop :=
  Relation.ReflTransGen (SDirect 𝒢 V K)

/-- "A computable predicate is taken to depend on each predicate whose atoms its algorithm is given."
The algorithm is given the atoms of the predicates of the contract that declares it. -/
def Given' (ψ φ : Pred) : Prop :=
  ∃ G ∈ 𝒢, (∃ d ∈ G.decls, d.pred = ψ ∧ d.computable = true) ∧ G.HasPred 𝒢 φ

/-- The conditions at the voter `x`: no delivery, a head atom at a recipient of some implication, is what the
implication adds, removes or forbids at `x`, or of a predicate that it derives from at `x`. -/
structure SVoter (V : ImpVoters TS) (K : Case TS) (x : Var) : Prop where
  adds : ∀ K', IsCase 𝒢 V K' → ∀ d ∈ K'.imp.head, d.neg = false → d.agent ∉ K'.voters →
    ∀ l ∈ K.imp.head, l.agent = x → l.neg = false →
      ¬ Meets2 K K' fun _ θ θ' => θ x = θ' d.agent ∧ bsub θ l.atom = bsub θ' d.atom
  removes : ∀ K', IsCase 𝒢 V K' → ∀ d ∈ K'.imp.head, d.neg = false → d.agent ∉ K'.voters →
    ∀ l, l ∈ K.imp.head ∨ l ∈ K.imp.body → l.agent = x → l.neg = true →
      ¬ Meets2 K K' fun _ θ θ' => θ x = θ' d.agent ∧
        ∃ b, bsub θ' d.atom = b.up ∧ Atom.IsInstance (bsub θ l.atom) b
  derives : ∀ K', IsCase 𝒢 V K' → ∀ d ∈ K'.imp.head, d.neg = false → d.agent ∉ K'.voters →
    (∃ (Z : Type) (θ θ' : Var → Tm Z), θ x = θ' d.agent ∧ K.Dist θ ∧ K'.Dist θ') →
    ∀ l ∈ K.imp.body, l.agent = x → ¬ Given' 𝒢 l.atom.pred d.atom.pred ∧
      ∀ cl, (sig 𝒢).clause l.atom.pred cl → ∀ s ∈ cl.body, s.pred ≠ d.atom.pred ∧ ¬ Given' 𝒢 s.pred d.atom.pred

/-- The conditions at the recipient `x`. -/
structure SRecipient (V : ImpVoters TS) (K : Case TS) (x : Var) : Prop where
  primitive : ∀ l ∈ K.imp.body, l.agent = x → (sig 𝒢).primitive l.atom.pred
  plain : ∀ l ∈ K.imp.body, l.agent = x → l.neg = true → l.atom.pred ≠ Pred.person ∧
    ((sig 𝒢).reflexive l.atom.pred → ∀ (Z : Type) (θ : Var → Tm Z), K.Dist θ →
      ¬ Atom.IsInstance (bsub θ l.atom) ⟨l.atom.pred, [θ x]⟩)
  created : ¬ K.imp.Creates x
  head : ∀ l ∈ K.imp.head, l.agent = x → l.neg = false ∧ l.atom.pred ≠ Pred.undertake ∧
    ¬ (sig 𝒢).functional l.atom.pred ∧ ¬ (sig 𝒢).counted l.atom.pred
  requires : ∀ s, ((⟨false, x, s⟩ : BLit) ∈ K.imp.body ∨ s = undertakeAtom K.contract.text) →
    ∃ u, Atom.IsInstance s u ∧ ∃ y ∈ K.voters, ∃ v,
      (((sig 𝒢).primitive v.pred ∧ (⟨false, y, v.up⟩ : BLit) ∈ K.imp.body) ∨
        v = undertakeAtom K.contract.text ∧ ∀ l ∈ K.imp.head, l.agent = y → l.atom.pred ≠ Pred.undertake) ∧
      SRests 𝒢 V K (y, v) (x, u)
  forbids : ∀ s, (⟨true, x, s⟩ : BLit) ∈ K.imp.body → ∃ u : VAtom, s = u.up ∧
    ∃ y ∈ K.voters, ∃ f v, (sig 𝒢).primitive f.pred ∧ (⟨true, y, f⟩ : BLit) ∈ K.imp.body ∧ Atom.IsInstance f v ∧
      SRests 𝒢 V K (x, u) (y, v)

/-- "The check on the implications is of each condition of Definition (Check of the Voters)."
Difference: representation.  Decision 172. -/
structure SCheck (V : ImpVoters TS) : Prop where
  voter : ∀ K, IsCase 𝒢 V K → ∀ x ∈ K.voters, SVoter 𝒢 V K x
  recipient : ∀ K, IsCase 𝒢 V K → ∀ x ∈ K.agents, x ∉ K.voters → SRecipient 𝒢 V K x

/-! ## The implication of an act -/

section
variable {𝒢} {Ag : Type} {W : World TS Ag} {P : Set Ag} {V : ImpVoters TS}

/-- The implication that the check takes for an act. -/
noncomputable def kase (V : ImpVoters TS) (g : ActOver W 𝒢 P) : Case TS :=
  caseOf 𝒢 V g.1.contract g.1.imp g.1.val

theorem kase_isCase (g : ActOver W 𝒢 P) : IsCase 𝒢 V (kase V g) :=
  ⟨_, _, _, _, g.2.1.mem, g.2.1.impIn, g.2.1.one, g.2.1.wf, rfl⟩

theorem kase_dist (g : ActOver W 𝒢 P) : (kase V g).Dist g.1.val := by
  have key : ∀ v ∈ g.1.imp.vars, TS.overAgents (g.1.imp.ty (g.1.imp.rep g.1.val v)) →
      TS.overAgents (g.1.imp.ty v) := by
    intro v hv h
    by_contra hn
    rw [Imp.rep_of_not fun h => hn h.2] at h; exact hn h
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h1 h2 h
  rw [Imp.val_rep (val := g.1.val), Imp.val_rep (val := g.1.val)] at h
  exact Imp.rep_eq hv (key v hv h1) hw (key w hw h2) h

variable (hS : Setting W 𝒢)
include hS

theorem kase_agents {g : ActOver W 𝒢 P} {x : Var} (hx : x ∈ (kase V g).agents) :
    x ∈ (kase V g).vars ∧ TS.overAgents ((kase V g).imp.ty x) ∧
      g.1.val x = Tm.leaf (W.agentOf (g.1.val x)) ∧ W.agentOf (g.1.val x) ∈ g.1.participants W := by
  have hf := g.2.1.impIn.form hS.wf g.2.1.mem
  obtain ⟨w, hw, rfl⟩ := hx
  have h1 := Imp.agents_subset_vars hw
  refine ⟨⟨w, h1, rfl⟩, (Imp.rep_spec h1 (hf.3 w hw)).2.1, ?_, ⟨w, hw, ?_⟩⟩
  · rw [Imp.val_rep (val := g.1.val)]; exact Act.val_agent hf g.2.1.wellTyped hw
  · rw [Imp.val_rep (val := g.1.val)]

theorem kase_agent_eq {g : ActOver W 𝒢 P} {x y : Var} (hx : x ∈ (kase V g).agents)
    (hy : y ∈ (kase V g).agents) (h : W.agentOf (g.1.val x) = W.agentOf (g.1.val y)) : x = y := by
  obtain ⟨h1, h2, h3, -⟩ := kase_agents hS hx
  obtain ⟨h1', h2', h3', -⟩ := kase_agents hS hy
  exact kase_dist g _ h1 _ h1' h2 h2' (by rw [h3, h3', h])

omit hS in
theorem kase_lit_agent {g : ActOver W 𝒢 P} {l : BLit} (h : l ∈ (kase V g).imp.head ∨ l ∈ (kase V g).imp.body) :
    l.agent ∈ (kase V g).agents := by
  obtain ⟨y, hy, he⟩ := Imp.merge_agents (C := g.1.imp) (val := g.1.val) (S := sig 𝒢) (x := l.agent)
    (h.elim (fun h => .inl ⟨l, h, rfl⟩) fun h => .inr ⟨l, h, rfl⟩)
  exact ⟨y, hy, he⟩

omit hS in
theorem kase_voters {g : ActOver W 𝒢 P} {m : P} : m ∈ votersOf V g ↔
    ∃ x ∈ (kase V g).voters, W.agentOf (g.1.val x) = m.1 := by
  constructor
  · rintro ⟨v, h1, h2, h3⟩
    exact ⟨_, ⟨v, ⟨h1, h2⟩, rfl⟩, by rw [Imp.val_rep (val := g.1.val)]; exact h3⟩
  · rintro ⟨_, ⟨v, ⟨h1, h2⟩, rfl⟩, h3⟩
    exact ⟨v, h1, h2, by rw [Imp.val_rep (val := g.1.val)] at h3; exact h3⟩

omit hS in
theorem voters_agents {g : ActOver W 𝒢 P} : (kase V g).voters ⊆ (kase V g).agents := by
  rintro _ ⟨v, ⟨h1, -⟩, rfl⟩; exact ⟨v, h1, rfl⟩

theorem kase_adds {g : ActOver W 𝒢 P} {m : Ag} {b : GAtom Ag} : AddsAt W 𝒢 g.1 m b ↔
    ∃ l ∈ (kase V g).imp.head, l.neg = false ∧ W.agentOf (g.1.val l.agent) = m ∧ bsub g.1.val l.atom = b.up := by
  have hf := g.2.1.impIn.form hS.wf g.2.1.mem
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := Act.mem_head_merged hf g.2.1.wellTyped h
    simp only [Act.bodyLit, Lit.mk.injEq] at he
    exact ⟨l, hl, he.1, he.2.1, he.2.2⟩
  · rintro ⟨l, hl, h1, h2, h3⟩
    have he : g.1.bodyLit W l = ⟨false, m, b.up⟩ := by
      simp only [Act.bodyLit, Lit.mk.injEq]; exact ⟨h1, h2, h3⟩
    obtain ⟨h, hh, hr, hns⟩ := Imp.mem_merge_head.1 hl
    refine Act.mem_head.2 ⟨h, hh, ?_, ?_⟩
    · rw [← Act.bodyLit_ren, hr, he]
    · rintro ⟨-, hrf, ha⟩
      have hp : l.atom.pred = b.pred := congrArg Atom.pred h3
      have hrf' : (sig 𝒢).reflexive l.atom.pred := by rw [hp]; exact hrf
      obtain ⟨u, hu, hov⟩ := (g.2.1.wf.typed l (.inl hl)).2 hrf'
      have h4 : (bsub g.1.val l.atom).args = [Tm.leaf (some m)] := by rw [h3]; exact ha
      simp only [bsub, hu, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h4
      have h5 : ∃ v, u = Tm.leaf (some v) ∧ g.1.val v = Tm.leaf m := by
        cases u with
        | const c => simp at h4
        | app f ts => simp at h4
        | leaf o =>
          cases o with
          | none => simp [bodyVal] at h4
          | some v =>
            refine ⟨v, rfl, ?_⟩
            simp only [Tm.bind_leaf, bodyVal] at h4
            obtain ⟨a, h5, h6⟩ := Tm.map_eq_leaf.1 h4
            injection h6 with h6; rw [h5, h6]
      obtain ⟨v, rfl, hv⟩ := h5
      have hag := kase_lit_agent (V := V) (.inl hl)
      obtain ⟨h6, h7, h8, -⟩ := kase_agents hS hag
      have hvv : v ∈ (kase V g).vars := by
        have : (Tm.leaf (some v) : Tm (Option Var)) ∈ (Lit.ren (g.1.imp.rep g.1.val) h).atom.args := by
          rw [hr, hu]; exact List.mem_singleton_self _
        obtain ⟨t, ht, he⟩ := List.mem_map.1 this
        obtain ⟨o, rfl, ho⟩ := Tm.map_eq_leaf.1 he
        cases o with
        | none => simp at ho
        | some w =>
          injection ho with ho
          exact ⟨w, Act.occurs_vars (.inl hh) ht (Tm.occurs_leaf.2 rfl), ho⟩
      have := kase_dist g v hvv _ h6 (hov v rfl) h7 (by rw [hv, h8, h2])
      exact hns ⟨h1, hrf', by rw [hu, this]⟩

theorem kase_removes {g : ActOver W 𝒢 P} {m : Ag} {b : GAtom Ag} : RemovesAt W 𝒢 g.1 m b ↔
    ∃ l ∈ (kase V g).imp.head, l.neg = true ∧ W.agentOf (g.1.val l.agent) = m ∧
      Atom.IsInstance (bsub g.1.val l.atom) b := by
  have hf := g.2.1.impIn.form hS.wf g.2.1.mem
  constructor
  · rintro ⟨l0, hl0, h1, h2, h3⟩
    obtain ⟨l, hl, rfl⟩ := Act.mem_head_merged hf g.2.1.wellTyped hl0
    exact ⟨l, hl, h1, h2, h3⟩
  · rintro ⟨l, hl, h1, h2, h3⟩
    obtain ⟨h, hh, hr, -⟩ := Imp.mem_merge_head.1 hl
    refine ⟨g.1.bodyLit W l, Act.mem_head.2 ⟨h, hh, ?_, ?_⟩, h1, h2, h3⟩
    · rw [← Act.bodyLit_ren, hr]
    · rintro ⟨h4, -⟩
      exact absurd (h1.symm.trans h4) (by simp)

/-- "No head of its implications has a literal of `person`", by C4. -/
theorem kase_not_person {g : ActOver W 𝒢 P} {l : BLit} (hl : l ∈ (kase V g).imp.head) :
    l.atom.pred ≠ Pred.person := by
  obtain ⟨h, hh, rfl, -⟩ := Imp.mem_merge_head.1 hl
  show h.atom.pred ≠ Pred.person
  rcases g.2.1.impIn with himp | ⟨n, hn, himp⟩
  · rw [himp] at hh
    simp only [Contract.impliedUndertaking, List.mem_singleton] at hh
    rw [hh]; simp [Contract.undLit, undertakeAtom]
  · rw [himp] at hh
    rcases Contract.mem_withUndertakings_head.1 hh with hin | ⟨u, -, -, T', -, rfl⟩
    · exact ((hS.wf.wf _ g.2.1.mem).c4 n hn h hin).1
    · simp [Contract.undLit, undertakeAtom]

/-- A literal of the body, with its variable at `x`. -/
theorem kase_body {g : ActOver W 𝒢 P} {n : Bool} {x : Var} (hx : x ∈ (kase V g).agents) {s : PatAtom Ag}
    (h : (⟨n, W.agentOf (g.1.val x), s⟩ : PLit Ag) ∈ g.1.body W) :
    ∃ b : BAtom, (⟨n, x, b⟩ : BLit) ∈ (kase V g).imp.body ∧ bsub g.1.val b = s := by
  obtain ⟨⟨n', y, b⟩, hb, he⟩ := Act.mem_body_merged (S := sig 𝒢).1 h
  simp only [Act.bodyLit, Lit.mk.injEq] at he
  obtain ⟨rfl, h2, h3⟩ := he
  obtain rfl := kase_agent_eq (V := V) hS (kase_lit_agent (V := V) (.inr hb)) hx h2
  exact ⟨b, hb, h3⟩

omit hS in
theorem body_kase {g : ActOver W 𝒢 P} {n : Bool} {x : Var} {b : BAtom}
    (h : (⟨n, x, b⟩ : BLit) ∈ (kase V g).imp.body) :
    (⟨n, W.agentOf (g.1.val x), bsub g.1.val b⟩ : PLit Ag) ∈ g.1.body W :=
  Act.mem_body_merged (S := sig 𝒢).2 ⟨_, h, rfl⟩

/-! ## The check on the implications is sufficient -/

/-- "each instance of the first rests directly on its instance of the second" -/
theorem SDirect.rests {g : ActOver W 𝒢 P} {x y : Var × VAtom} (h : SDirect 𝒢 V (kase V g) x y) {p q : P}
    (hp : W.agentOf (g.1.val x.1) = p.1) (hq : W.agentOf (g.1.val y.1) = q.1) :
    RestsDirectly W 𝒢 P (p, vsub g.1.val x.2) (q, vsub g.1.val y.2) := by
  obtain ⟨x, v⟩ := x
  obtain ⟨y, u⟩ := y
  have hx := kase_agents hS h.agents.1
  have hy := kase_agents hS h.agents.2
  have hx3 : g.1.val x = Tm.leaf p.1 := by rw [← hp]; exact hx.2.2.1
  have hy3 : g.1.val y = Tm.leaf q.1 := by rw [← hq]; exact hy.2.2.1
  have hlit : ∀ (g' : ActOver W 𝒢 P) (l : BLit), l ∈ (kase V g').imp.head → ∀ r : P,
      W.agentOf (g'.1.val l.agent) = r.1 → g'.1.val l.agent = Tm.leaf r.1 := fun g' l hl r hr => by
    rw [← hr]; exact (kase_agents hS (kase_lit_agent (V := V) (.inl hl))).2.2.1
  refine ⟨h.primitive, ?_, ?_, h.counted, ?_, ?_⟩
  · intro e; exact h.not_person (congrArg Atom.pred e)
  · rintro (⟨h1, h2⟩ | ⟨-, h1, -⟩)
    · obtain ⟨h3, h4⟩ := h.not_self h1
      simp only [vsub] at h2 h3 h4
      obtain ⟨t, ht⟩ : ∃ t, v.args = [t] := by
        rcases e : v.args with - | ⟨t, _ | ⟨t', ts⟩⟩ <;> simp [e] at h2 ⊢
      rw [ht] at h2 h3 h4
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
      cases t with
      | const c => simp at h2
      | app f ts => simp at h2
      | leaf z =>
        rw [Tm.bind_leaf] at h2
        obtain ⟨h5, h6⟩ := h4 z rfl
        exact h3 (by rw [kase_dist g z h5 x hx.1 h6 hx.2.1 (by rw [h2, hx3])])
    · exact h.not_person h1
  · intro g' hg'
    obtain ⟨l, hl, h1, h2, h3⟩ := (kase_adds (V := V) hS).1 hg'
    have hu : Unifies x v l Ag g.1.val g'.1.val :=
      ⟨by rw [hx3, hlit g' l hl p h2], by rw [bsub_up, h3]⟩
    obtain ⟨Y, σ, σ', ⟨-, hm⟩, z, s, hn, hz, hs⟩ := h.adds _ (kase_isCase g') l hl h1
      ⟨_, _, _, hu, kase_dist g, kase_dist g'⟩
    obtain ⟨ρ, h4, h5⟩ := hm _ _ _ hu
    have hz' : g'.1.val z = Tm.leaf q.1 := by rw [h5, hz, ← h4]; exact hy3
    have hz2 : W.agentOf (g'.1.val z) = q.1 := by rw [hz']; rfl
    have hs' : bsub g'.1.val s = (vsub g.1.val u).up := by
      rw [← bsub_up, bsub_comp h5, bsub_comp h4, hs]
    have hund : ∀ T, s = undertakeAtom T → vsub g.1.val u = undertakeAtom T := by
      rintro T rfl
      refine Atom.up_injective ?_
      rw [← hs', bsub_undertake, up_undertake]
    have hor : ∀ T, s = undertakeAtom T → q.1 ∈ g'.1.participants W →
        (T = g'.1.contract.text ∨ ∃ K ∈ 𝒢, g'.1.Undertakes W (sig 𝒢) q.1 K.text ∧ T ∈ K.supers) →
        Requires W 𝒢 g'.1 q.1 (vsub g.1.val u).up ∨ AddsAt W 𝒢 g'.1 q.1 (vsub g.1.val u) := by
      intro T hT hpt hh
      rw [hund T hT]
      by_cases hut : g'.1.Undertakes W (sig 𝒢) q.1 T
      · right; rw [AddsAt, up_undertake]; exact hut
      · left; exact ⟨hpt, .inr (.inl ⟨T, up_undertake T, hut, hh⟩)⟩
    rcases hn with ⟨hpr, hb⟩ | ⟨hz3, hT⟩ | ⟨K, hK, T, hTK, hT, hb⟩ | hb
    · left
      have := body_kase hb
      rw [hz2, hs'] at this
      refine ⟨hz2 ▸ (kase_agents hS (kase_lit_agent (V := V) (.inr hb))).2.2.2, .inl ⟨h.primitive.2, this⟩⟩
    · exact hor _ hT (hz2 ▸ (kase_agents hS hz3).2.2.2) (.inl rfl)
    · have hu' : g'.1.Undertakes W (sig 𝒢) q.1 K.text := by
        have := (kase_adds (V := V) hS (g := g') (m := q.1) (b := undertakeAtom K.text)).2
          ⟨_, hb, rfl, hz2, by rw [bsub_undertake, up_undertake]⟩
        rw [AddsAt, up_undertake] at this; exact this
      exact hor _ hT (hz2 ▸ (kase_agents hS (kase_lit_agent (V := V) (.inl hb))).2.2.2) (.inr ⟨K, hK, hu', hTK⟩)
    · right
      exact (kase_adds (V := V) hS).2 ⟨_, hb, rfl, hz2, hs'⟩
  · intro g' hg'
    obtain ⟨l, hl, h1, h2, h3⟩ := (kase_removes (V := V) hS).1 hg'
    have hu : Removed y u l Ag g.1.val g'.1.val := ⟨by rw [hy3, hlit g' l hl q h2], h3⟩
    obtain ⟨⟨Y, σ, σ', ⟨-, hm⟩, l', hl', h4, h5, h6⟩, h7⟩ := h.removes _ (kase_isCase g') l hl h1
      ⟨_, _, _, hu, kase_dist g, kase_dist g'⟩
    obtain ⟨ρ, h8, h9⟩ := hm _ _ _ hu
    refine ⟨(kase_removes (V := V) hS).2 ⟨l', hl', h4, ?_, ?_⟩, fun hadd => ?_⟩
    · rw [h9, h5, ← h8, hx3]; rfl
    · rw [bsub_comp h9, vsub_comp h8]
      exact isInstance_comp ρ h6
    · obtain ⟨l'', hl'', i1, i2, i3⟩ := (kase_adds (V := V) hS).1 hadd
      exact h7 l'' hl'' i1 ⟨_, _, _, ⟨hu, by rw [hx3, hlit g' l'' hl'' p i2], by rw [bsub_up, i3]⟩,
        kase_dist g, kase_dist g'⟩

theorem SRests.rests {g : ActOver W 𝒢 P} {x y : Var × VAtom} (h : SRests 𝒢 V (kase V g) x y) {p q : P}
    (hp : W.agentOf (g.1.val x.1) = p.1) (hq : W.agentOf (g.1.val y.1) = q.1) :
    Rests W 𝒢 P (p, vsub g.1.val x.2) (q, vsub g.1.val y.2) := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing p with
  | refl =>
    obtain rfl : p = q := Subtype.ext (hp.symm.trans hq)
    exact .refl
  | @head a c h1 _ ih =>
    have hc := (kase_agents hS h1.agents.2).2.2.2
    exact .head (h1.rests hS hp (q := ⟨_, g.2.2.1.1 hc⟩) rfl) (ih rfl)

theorem depends_given {ψ φ : Pred} (h : DependsOn W 𝒢 ψ φ) : Given' 𝒢 ψ φ := by
  obtain ⟨⟨G, hG, d, hd, hp, hc⟩, p, s, s', b, hb, h1, h2, h3⟩ := h
  refine ⟨G, hG, ⟨d, hd, hp, hc⟩, ?_⟩
  by_contra hn
  exact h3 ((hS.comp_local G hG p b s s' ⟨d, hd, hp.trans hb.symm, hc⟩ fun e he =>
    h1 e fun h => hn (h ▸ he)).1 h2)

/-- "So voters that pass this check pass the check above for every `P`." -/
theorem implications_suffice (h : SCheck 𝒢 V) :
    PassCheck (votersOf (W := W) (𝒢 := 𝒢) (P := P) V) (deliveriesOf (W := W) (𝒢 := 𝒢) V) := by
  -- a delivery is a head atom at a recipient of an implication
  have hdel : ∀ (m : P) d, d ∈ deliveriesOf (W := W) (𝒢 := 𝒢) V m → ∃ (g' : ActOver W 𝒢 P) (l : BLit),
      l ∈ (kase V g').imp.head ∧ l.neg = false ∧ l.agent ∉ (kase V g').voters ∧ g'.1.val l.agent = Tm.leaf m.1 ∧
      bsub g'.1.val l.atom = d.up := by
    rintro m d ⟨-, g', h1, h2⟩
    obtain ⟨l, hl, h3, h4, h5⟩ := (kase_adds (V := V) hS).1 h2
    refine ⟨g', l, hl, h3, fun hv => h1 (kase_voters.2 ⟨_, hv, h4⟩), ?_, h5⟩
    rw [← h4]; exact (kase_agents hS (kase_lit_agent (V := V) (.inl hl))).2.2.1
  refine ⟨fun m d hd => hd.1, fun g m hm => ?_, fun g m hpt hm => ?_⟩
  · -- a voter
    obtain ⟨x, hx, hxm⟩ := kase_voters.1 hm
    have hv := h.voter _ (kase_isCase g) x hx
    have hxa := kase_agents hS (voters_agents hx)
    have hx3 : g.1.val x = Tm.leaf m.1 := by rw [← hxm]; exact hxa.2.2.1
    refine ⟨fun d hd => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun d hd u hu hi => ?_, fun d hd hder => ?_⟩
    · obtain ⟨g', l', i1, i2, i3, i4, i5⟩ := hdel m d hd
      obtain ⟨l, hl, h2, h3, h4⟩ := (kase_adds (V := V) hS).1 h1
      have := kase_agent_eq (V := V) hS (kase_lit_agent (.inl hl)) (voters_agents hx) (h3.trans hxm.symm)
      exact hv.adds _ (kase_isCase g') l' i1 i2 i3 l hl this h2
        ⟨_, g.1.val, g'.1.val, ⟨by rw [hx3, i4], by rw [h4, i5]⟩, kase_dist g, kase_dist g'⟩
    · obtain ⟨g', l', i1, i2, i3, i4, i5⟩ := hdel m d hd
      obtain ⟨l, hl, h2, h3, h4⟩ := (kase_removes (V := V) hS).1 h1
      have := kase_agent_eq (V := V) hS (kase_lit_agent (.inl hl)) (voters_agents hx) (h3.trans hxm.symm)
      exact hv.removes _ (kase_isCase g') l' i1 i2 i3 l (.inl hl) this h2
        ⟨_, g.1.val, g'.1.val, ⟨by rw [hx3, i4], d, i5, h4⟩, kase_dist g, kase_dist g'⟩
    · obtain ⟨g', l', i1, i2, i3, i4, i5⟩ := hdel m d hd
      have hr := h.recipient _ (kase_isCase g') _ (kase_lit_agent (.inl i1)) i3
      have hpd : l'.atom.pred = d.pred := congrArg Atom.pred i5
      have hnu := (hr.head l' i1 rfl).2.1
      rcases hu.2 with ⟨-, hb⟩ | ⟨-, T, rfl⟩ | ⟨rfl, -⟩
      · rw [← hxm] at hb
        obtain ⟨b, hb, he⟩ := kase_body (V := V) hS (voters_agents hx) hb
        exact hv.removes _ (kase_isCase g') l' i1 i2 i3 _ (.inr hb) rfl rfl
          ⟨_, g.1.val, g'.1.val, ⟨by rw [hx3, i4], d, i5, by rw [he]; exact hi⟩, kase_dist g, kase_dist g'⟩
      · exact hnu (hpd.trans hi.1.symm)
      · exact kase_not_person hS i1 (hpd.trans hi.1.symm)
    · obtain ⟨g', l', i1, i2, i3, i4, i5⟩ := hdel m d hd
      have hpd : l'.atom.pred = d.pred := congrArg Atom.pred i5
      obtain ⟨l, hl, hag, hl2⟩ := hder
      obtain ⟨n, a, s⟩ := l
      obtain rfl : a = W.agentOf (g.1.val x) := hag.trans hxm.symm
      obtain ⟨b, hb, rfl⟩ := kase_body (V := V) hS (voters_agents hx) hl
      obtain ⟨j1, j2⟩ := hv.derives _ (kase_isCase g') l' i1 i2 i3
        ⟨_, g.1.val, g'.1.val, by rw [hx3, i4], kase_dist g, kase_dist g'⟩ _ hb rfl
      rw [hpd] at j1 j2
      rcases hl2 with h2 | ⟨cl, hcl, s, hs, h2⟩
      · exact j1 (depends_given hS h2)
      · rcases h2 with h2 | h2
        · exact (j2 cl hcl s hs).1 h2
        · exact (j2 cl hcl s hs).2 (depends_given hS h2)
  · -- a recipient
    obtain ⟨w, hw, hwm⟩ := hpt
    let x := g.1.imp.rep g.1.val w
    have hx : x ∈ (kase V g).agents := ⟨w, hw, rfl⟩
    have hxm : W.agentOf (g.1.val x) = m.1 := by rw [← hwm]; simp only [x, Imp.val_rep]
    have hxv : x ∉ (kase V g).voters := fun hv => hm (kase_voters.2 ⟨x, hv, hxm⟩)
    have hr := h.recipient _ (kase_isCase g) x hx hxv
    have hxa := kase_agents hS hx
    have hx3 : g.1.val x = Tm.leaf m.1 := by rw [← hxm]; exact hxa.2.2.1
    have hnu : ∀ T, ¬ g.1.Undertakes W (sig 𝒢) m.1 T := by
      intro T hT
      have : AddsAt W 𝒢 g.1 m.1 (undertakeAtom T) := by rw [AddsAt, up_undertake]; exact hT
      obtain ⟨l, hl, h1, h2, h3⟩ := (kase_adds (V := V) hS).1 this
      have := kase_agent_eq (V := V) hS (kase_lit_agent (.inl hl)) hx (h2.trans hxm.symm)
      exact (hr.head l hl this).2.1 (congrArg Atom.pred h3)
    have hnc : m.1 ∉ g.1.created W := by
      rintro ⟨z, hz, hzm⟩
      obtain ⟨z', hz', he⟩ := (g.2.1.creates _).2 ⟨z, hz, rfl⟩
      have hz'' : z' ∈ (kase V g).agents := by
        obtain ⟨y, hy, he⟩ := Imp.merge_agents (C := g.1.imp) (val := g.1.val) (S := sig 𝒢) hz'.2.1
        exact ⟨y, hy, he⟩
      obtain rfl := kase_agent_eq (V := V) hS hz'' hx (by rw [he, hzm, hxm])
      exact hr.created hz'
    have hbody : ∀ {n : Bool} {s : PatAtom Ag}, (⟨n, m.1, s⟩ : PLit Ag) ∈ g.1.body W →
        ∃ b : BAtom, (⟨n, x, b⟩ : BLit) ∈ (kase V g).imp.body ∧ bsub g.1.val b = s := by
      intro n s hs
      rw [← hxm] at hs; exact kase_body (V := V) hS hx hs
    have hvot : ∀ y ∈ (kase V g).voters, ∃ q : P, W.agentOf (g.1.val y) = q.1 ∧ q ∈ votersOf V g := by
      intro y hy
      have := (kase_agents hS (voters_agents hy)).2.2.2
      exact ⟨⟨_, g.2.2.1.1 this⟩, rfl, kase_voters.2 ⟨y, hy, rfl⟩⟩
    have hforb : ∀ s, Forbids W 𝒢 g.1 m.1 s → (⟨true, m.1, s⟩ : PLit Ag) ∈ g.1.body W := by
      rintro s ⟨-, ⟨-, hb⟩ | ⟨hc, -⟩ | ⟨-, hc | ⟨⟨K, -, hK⟩, -⟩⟩⟩
      · exact hb
      · exact absurd hc hnc
      · exact absurd hc hnc
      · exact absurd hK (hnu _)
    refine ⟨⟨?_, ?_, hnc, hnu⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨n, a, s⟩ hl rfl
      obtain ⟨b, hb, rfl⟩ := hbody hl
      exact hr.primitive _ hb rfl
    · intro u hu
      obtain ⟨b, hb, rfl⟩ := hbody (hforb u hu)
      obtain ⟨h1, h2⟩ := hr.plain _ hb rfl rfl
      refine ⟨fun e => h1 (congrArg Atom.pred e), ?_⟩
      rintro c (⟨h3, h4⟩ | ⟨-, h3, -⟩) hi
      · have hpc : b.pred = c.pred := hi.1
        refine h2 (by rw [hpc]; exact h3) _ g.1.val (kase_dist g) ?_
        obtain ⟨cp, ca⟩ := c
        simp only at h4 hpc
        rw [hx3, hpc, ← h4]; exact hi
      · exact h1 (hi.1.trans h3)
    · intro b hb
      obtain ⟨l, hl, h1, h2, -⟩ := (kase_removes (V := V) hS).1 hb
      have := kase_agent_eq (V := V) hS (kase_lit_agent (.inl hl)) hx (h2.trans hxm.symm)
      rw [(hr.head l hl this).1] at h1; cases h1
    · intro b hb
      obtain ⟨l, hl, h1, h2, h3⟩ := (kase_adds (V := V) hS).1 hb
      have := kase_agent_eq (V := V) hS (kase_lit_agent (.inl hl)) hx (h2.trans hxm.symm)
      obtain ⟨-, -, h4, h5⟩ := hr.head l hl this
      have hpd : l.atom.pred = b.pred := congrArg Atom.pred h3
      rw [hpd] at h4 h5
      exact ⟨⟨hpd ▸ g.2.1.wf.w1.1 l hl, h4, h5⟩, g, hm, hb⟩
    · intro s hs
      obtain ⟨b, hb, rfl⟩ : ∃ b : BAtom, ((⟨false, x, b⟩ : BLit) ∈ (kase V g).imp.body ∨
          b = undertakeAtom g.1.contract.text) ∧ bsub g.1.val b = s := by
        rcases hs.2 with ⟨-, hb⟩ | ⟨T, rfl, -, rfl | ⟨K, -, hK, -⟩⟩ | ⟨-, ⟨K, -, hK⟩, -⟩
        · obtain ⟨b, hb', rfl⟩ := hbody hb; exact ⟨b, .inl hb', rfl⟩
        · exact ⟨_, .inr rfl, bsub_undertake _ _⟩
        · exact absurd hK (hnu _)
        · exact absurd hK (hnu _)
      obtain ⟨u, hu, y, hy, v, hv, hrest⟩ := hr.requires b hb
      obtain ⟨q, hq, hqv⟩ := hvot y hy
      refine ⟨vsub g.1.val u, isInstance_sub _ hu, q, hqv, vsub g.1.val v, ?_, hrest.rests hS hq hxm⟩
      have hqp : q.1 ∈ g.1.participants W := hq ▸ (kase_agents hS (voters_agents hy)).2.2.2
      refine ⟨hqp, ?_⟩
      rcases hv with ⟨h1, h2⟩ | ⟨rfl, h2⟩
      · have := body_kase h2
        rw [hq, bsub_up] at this
        exact .inl ⟨h1, this⟩
      · rw [vsub_undertake, up_undertake]
        refine .inr (.inl ⟨_, rfl, fun hT => ?_, .inl rfl⟩)
        have : AddsAt W 𝒢 g.1 q.1 (undertakeAtom g.1.contract.text) := by
          rw [AddsAt, up_undertake]; exact hT
        obtain ⟨l, hl, -, h4, h5⟩ := (kase_adds (V := V) hS).1 this
        exact h2 l hl (kase_agent_eq (V := V) hS (kase_lit_agent (.inl hl)) (voters_agents hy) (h4.trans hq.symm))
          (congrArg Atom.pred h5)
    · intro s hs
      obtain ⟨b, hb, rfl⟩ := hbody (hforb s hs)
      obtain ⟨u, rfl, y, hy, f, v, hfp, hf, hi, hrest⟩ := hr.forbids b hb
      obtain ⟨q, hq, hqv⟩ := hvot y hy
      have hqp : q.1 ∈ g.1.participants W := hq ▸ (kase_agents hS (voters_agents hy)).2.2.2
      have := body_kase hf
      rw [hq] at this
      exact ⟨vsub g.1.val u, bsub_up _ _, q, hqv, vsub g.1.val v, bsub g.1.val f,
        ⟨hqp, .inl ⟨hfp, this⟩⟩, isInstance_sub _ hi, hrest.rests hS hxm hq⟩

omit hS in
/-- "The voters pass the check, with no deliveries, if each agent of each implication is a voter of it": this
holds of the check on the implications too. -/
theorem sCheck_all (h : impAgents 𝒢 ⊆ V) : SCheck 𝒢 V := by
  have hall : ∀ K, IsCase 𝒢 V K → K.agents ⊆ K.voters ∧ ∀ l ∈ K.imp.head, l.agent ∈ K.voters := by
    rintro K ⟨G, C, Z, val, hG, hC, -, -, rfl⟩
    have h1 : (caseOf 𝒢 V G C val).agents ⊆ (caseOf 𝒢 V G C val).voters := by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw, h ⟨hG, hC, hw⟩⟩, rfl⟩
    refine ⟨h1, fun l hl => h1 ?_⟩
    obtain ⟨y, hy, he⟩ := Imp.merge_agents (C := C) (val := val) (S := sig 𝒢) (.inl ⟨l, hl, rfl⟩)
    exact ⟨y, hy, he⟩
  refine ⟨fun K _ x _ => ⟨?_, ?_, ?_⟩, fun K hK x hx hv => absurd ((hall K hK).1 hx) hv⟩
  · exact fun K' hK' d hd _ hn => absurd ((hall K' hK').2 d hd) hn
  · exact fun K' hK' d hd _ hn => absurd ((hall K' hK').2 d hd) hn
  · exact fun K' hK' d hd _ hn => absurd ((hall K' hK').2 d hd) hn

end

end Grassroots.IVMAT
