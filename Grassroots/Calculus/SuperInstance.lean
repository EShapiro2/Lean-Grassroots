/-
Grassroots Contracts Calculus, what C1 gives: an implication of `G` that changes facts of its supercontracts
augments an instance of one implication of theirs.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit c7c4ab46, main.tex and
sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Semantics

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} (W : World TS Ag)

/-- "each two variables over agents with the same value are possibly one" -/
def Act.OnePossibly (a : Act TS Ag) : Prop :=
  ∀ x ∈ a.imp.vars, ∀ y ∈ a.imp.vars, TS.overAgents (a.imp.ty x) → TS.overAgents (a.imp.ty y) → x ≠ y →
    a.val x = a.val y → (x, y) ∈ a.imp.one ∨ (y, x) ∈ a.imp.one

/-- A variable of the implication, in the instance. -/
theorem Imp.vars_inst {C C' : Imp TS} {σ : Var → Tm Var} {ρ : Var → Var} {ty : Var → TS.Ty}
    (hF : C.Form) (hT : C.Terms C' σ ρ) (hA : C'.Augments (C.inst σ ρ ty)) {x : Var} (hx : x ∈ C.vars)
    (tx : TS.overAgents (C.ty x)) : ρ x ∈ C'.vars := by
  have key : ∀ l : BLit, (l.agent = x ∨ ∃ t ∈ l.atom.args, t.Occurs (some x)) →
      (Lit.inst σ ρ l).agent = ρ x ∨ ∃ t ∈ (Lit.inst σ ρ l).atom.args, t.Occurs (some (ρ x)) := by
    rintro l (h | ⟨t, ht, ho⟩)
    · exact Or.inl (congrArg ρ h)
    · refine Or.inr ⟨_, List.mem_map_of_mem ht, Tm.occurs_bind.2 ⟨some x, ho, ?_⟩⟩
      simp [bodyVal, (hT.over x hx tx).1, Tm.map]
  have head : x ∈ C.headVars → ρ x ∈ C'.vars := by
    rintro ⟨l, hl, h⟩
    exact Or.inl (Or.inl ⟨_, hA.1 _ (List.mem_map_of_mem hl), key l h⟩)
  have body : x ∈ C.bodyVars → ρ x ∈ C'.vars := by
    rintro ⟨l, hl, h⟩
    exact Or.inl (Or.inr ⟨_, hA.2.1 _ (List.mem_map_of_mem hl), key l h⟩)
  rcases hx with (h | h) | h
  · exact head h
  · exact body h
  · rcases hF.guards x h with ⟨l, hl, e⟩ | ⟨l, hl, e⟩
    · exact head ⟨l, hl, Or.inl e⟩
    · exact body ⟨l, hl, Or.inl e⟩

/-- A literal of an instance of an implication, with the values `g`, is the literal with the values of the
terms. -/
theorem Act.bodyLit_inst (K G : Contract TS) {C C' : Imp TS} {σ : Var → Tm Var} {ρ : Var → Var}
    (g : Var → Tm Ag) {l : BLit} (h : σ l.agent = Tm.leaf (ρ l.agent)) :
    (⟨K, C, fun v => Tm.bind g (σ v)⟩ : Act TS Ag).bodyLit W l =
      (⟨G, C', g⟩ : Act TS Ag).bodyLit W (Lit.inst σ ρ l) := by
  simp only [Act.bodyLit, Lit.inst, h, Tm.bind_leaf, List.map_map, Lit.mk.injEq, Atom.mk.injEq, true_and]
  refine List.map_congr_left (fun t _ => ?_)
  simp only [Function.comp, Tm.bind_bind]
  congr 1
  funext o
  cases o with
  | none => simp [bodyVal]
  | some v => simp only [bodyVal, Tm.map, Tm.bind_bind, Tm.bind_leaf]

/-- An implication of `G` that changes facts of its supercontracts augments an instance of one implication of
theirs.  Here it is of the values `g` of an act of `G` with a head literal of a predicate that `G` does not
declare, other than `undertake`.  An implication of a supercontract has values `g'`, by which each two variables
over agents with the same value are possibly one, such that the act has its head, its body and its guards, and
each such literal of the act is in its head.  The values `g'` need not be an act: after two agents are merged, the
implication of the supercontract may violate W3.  By decision 191. -/
theorem Contract.WellFormed.superInstance {𝒢 : Set (Contract TS)} (h𝒢 : ∀ K ∈ 𝒢, K.WellFormed 𝒢) (S : Sig TS)
    {G : Contract TS} (hG : G ∈ 𝒢) {n : NamedImp TS} (hn : n ∈ G.imps) (g : Var → Tm Ag)
    (hone : (⟨G, n.imp, g⟩ : Act TS Ag).OnePossibly)
    (hl : ∃ l ∈ n.imp.head, ¬ G.Declares l.atom.pred ∧ l.atom.pred ≠ Pred.undertake) :
    ∃ K, G.IsSuper 𝒢 K ∧ ∃ m ∈ K.imps, ∃ g' : Var → Tm Ag,
      (⟨K, m.imp, g'⟩ : Act TS Ag).OnePossibly ∧
      (∀ l ∈ (⟨K, m.imp, g'⟩ : Act TS Ag).head W S, l ∈ (⟨G, n.imp, g⟩ : Act TS Ag).head W S) ∧
      (∀ l ∈ (⟨K, m.imp, g'⟩ : Act TS Ag).body W, l ∈ (⟨G, n.imp, g⟩ : Act TS Ag).body W) ∧
      (∀ p ∈ (⟨K, m.imp, g'⟩ : Act TS Ag).guards W, p ∈ (⟨G, n.imp, g⟩ : Act TS Ag).guards W) ∧
      ∀ l ∈ (⟨G, n.imp, g⟩ : Act TS Ag).head W S, ¬ G.Declares l.atom.pred →
        l.atom.pred ≠ Pred.undertake → l ∈ (⟨K, m.imp, g'⟩ : Act TS Ag).head W S := by
  rcases (h𝒢 G hG).c1.2.2 n hn with h | ⟨K, hK, m, hm, σ, ρ, hT, hA, hH⟩
  · obtain ⟨l, hl, h1, h2⟩ := hl
    exact absurd (h l hl) (by tauto)
  have hF : m.imp.Form := ((h𝒢 K hK.1).imps m hm).form
  have inV : ∀ x ∈ m.imp.agents, x ∈ m.imp.vars := by
    rintro x (⟨l, hl, e⟩ | ⟨l, hl, e⟩)
    · exact Or.inl (Or.inl ⟨l, hl, Or.inl e⟩)
    · exact Or.inl (Or.inr ⟨l, hl, Or.inl e⟩)
  have ag : ∀ x ∈ m.imp.agents, σ x = Tm.leaf (ρ x) := fun x hx =>
    (hT.over x (inV x hx) (hF.agents x hx)).1
  have lit : ∀ l, l ∈ m.imp.head ∨ l ∈ m.imp.body →
      (⟨K, m.imp, fun v => Tm.bind g (σ v)⟩ : Act TS Ag).bodyLit W l =
        (⟨G, n.imp, g⟩ : Act TS Ag).bodyLit W (Lit.inst σ ρ l) := fun l hl =>
    Act.bodyLit_inst W K G g (ag _ (hl.imp (fun h => ⟨l, h, rfl⟩) (fun h => ⟨l, h, rfl⟩)))
  refine ⟨K, hK, m, hm, fun v => Tm.bind g (σ v), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy tx ty hxy e
    obtain ⟨ex, ox⟩ := hT.over x hx tx
    obtain ⟨ey, oy⟩ := hT.over y hy ty
    have e' : g (ρ x) = g (ρ y) := by
      simpa only [ex, ey, Tm.bind_leaf] using e
    refine hT.one x hx y hy tx ty hxy ?_
    by_cases hr : ρ x = ρ y
    · exact Or.inl hr
    · exact Or.inr (hone _ (Imp.vars_inst hF hT hA hx tx) _ (Imp.vars_inst hF hT hA hy ty) ox oy hr e')
  · intro l hl
    obtain ⟨hl, hr⟩ := List.mem_filter.1 hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hA.1 _ (List.mem_map_of_mem hl₀), ?_⟩, hr⟩
    exact (lit l₀ (Or.inl hl₀)).symm
  · intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    exact List.mem_map.2 ⟨_, hA.2.1 _ (List.mem_map_of_mem hl₀), (lit l₀ (Or.inr hl₀)).symm⟩
  · rintro p ⟨x, hx, e⟩
    refine ⟨ρ x, hA.2.2.1 _ (List.mem_map_of_mem hx), ?_⟩
    simpa only [ag x (hF.guards x hx), Tm.bind_leaf] using e
  · intro l hl h1 h2
    obtain ⟨hl, hr⟩ := List.mem_filter.1 hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    rcases hH l₀ hl₀ with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.1 h
      exact List.mem_filter.2 ⟨List.mem_map.2 ⟨l₁, hl₁, lit l₁ (Or.inl hl₁)⟩, hr⟩

end Grassroots.Calculus
