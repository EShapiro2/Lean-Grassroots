/-
Grassroots Contracts Calculus, Section 3.2, Observation (Persons).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit edf61ff5, sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Observations

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- "The agent of an atom `t₀:ψ(t₁, …, tₙ)` of `ψ` is its argument 0."  The agent `q` is
argument `j` of the atom `A` at the agent `p`.
Difference: representation.  Decision 50. -/
def ArgIs (p : Ag) (A : GAtom Ag) : ℕ → Ag → Prop
  | 0, q => q = p
  | j + 1, q => A.args[j]? = some (Tm.leaf q)

/-- The variable `y` is argument `j` of the head literal `l`. -/
def HeadArgIs (l : HLit) : ℕ → Var → Prop
  | 0, y => l.agent = y
  | j + 1, y => l.atom.args[j]? = some (Tm.leaf y)

/-- "Let each implication of a contract of `𝒢` with a head atom `t₀:ψ(t₁, …, tₙ)` have an agent
`y` as `t_j` and `y:person` in its body."  The implications are those of the contract in `𝒢`.
Difference: reading.  Decision 50. -/
def PersonAt (𝒢 : Set (Contract TS)) (ψ : Pred) (j : ℕ) : Prop :=
  ∀ G ∈ 𝒢, ∀ C : Imp TS, G.ImpIn C → ∀ l ∈ C.head, l.neg = false → l.atom.pred = ψ →
    ∃ y, HeadArgIs l j y ∧ y ∈ C.agents ∧ Imp.personLit y ∈ C.body

section
variable (hS : ContractSet.WellFormed 𝒢)
include hS

/-- "No head of its implications has an atom of `person`" (C4): an act adds no atom of
`person`. -/
theorem Act.head_not_person {a : Act TS Ag} (ha : a.IsAct W 𝒢) {l : GLit Ag} (hl : l ∈ a.head W)
    (hneg : l.neg = false) : l.atom.pred ≠ Pred.person := by
  obtain ⟨h, hh, rfl⟩ := Act.mem_head.1 hl
  rcases ha.impIn.head_cases hh with ⟨n, hn, -, hin⟩ | ⟨x, T, rfl⟩
  · exact ((hS.wf _ ha.mem).c4 n hn h hin hneg).1
  · simp [Act.headLit, Contract.undLit, undertakeAtom]

/-- "By C4, `person` is true at a person only." -/
theorem TrueAt.person {c : Config Ag} (hc : ∀ p, ∀ A ∈ c p, A.pred ≠ Pred.person) {q : Ag}
    (h : TrueAt W (sig 𝒢) c q ⟨Pred.person, []⟩) : W.person q := by
  rcases h with ⟨-, a, ha, hp, hargs⟩ | ⟨⟨G, hG, d, hd, hp, hcomp⟩, -⟩
  · simp only at hp hargs
    have hnil : a.args = [] := List.forall₂_nil_left_iff.1 hargs
    rcases ha with h1 | ⟨-, h2⟩ | ⟨h3, -, -⟩
    · exact absurd hp.symm (hc q a h1)
    · rw [hnil] at h2
      cases h2
    · exact h3
  · have := ((hS.wf G hG).c2.1 d hd hp).1
    rw [this] at hcomp
    cases hcomp

/-- Observation (Persons).  "In each configuration of a run of `𝒢`, each agent that is argument
`j` of an atom of `ψ` in a local state is a person."
Difference: widening, reading.  Decisions 15, 50.
Implies: A run of the paper is a run of Lean, by decisions 14 and 15.  `PersonAt 𝒢 ψ j` is the
condition on the implications, by decision 50.  `(r.state n).conf` is a configuration of the run,
`A` an atom of `ψ` in the local state of `p`, and `ArgIs p A j q` is that `q` is argument `j` of
`A`. -/
theorem persons (r : Run W 𝒢 P) {ψ : Pred} {j : ℕ} (hψ : PersonAt 𝒢 ψ j) (n : ℕ) {p : Ag}
    {A : GAtom Ag} (hA : A ∈ (r.state n).conf p) (hpred : A.pred = ψ) {q : Ag}
    (hq : ArgIs p A j q) : W.person q := by
  have hstepInv : ∀ (s s' : State Ag) (l : Label TS Ag), Step W 𝒢 P s l s' →
      ((∀ p, ∀ A ∈ s.conf p, A.pred ≠ Pred.person) ∧
        (∀ p, ∀ A ∈ s.conf p, A.pred = ψ → ∀ q, ArgIs p A j q → W.person q)) →
      ((∀ p, ∀ A ∈ s'.conf p, A.pred ≠ Pred.person) ∧
        (∀ p, ∀ A ∈ s'.conf p, A.pred = ψ → ∀ q, ArgIs p A j q → W.person q)) := by
    intro s s' l hstep ih
    cases hstep with
      | will => exact ih
      | unwill => exact ih
      | @act s a hm =>
        refine ⟨?_, ?_⟩
        · intro p A hA
          rcases hA with ⟨h1, -⟩ | h1
          · exact ih.1 p A h1
          · exact Act.head_not_person hS hm.isAct h1 rfl
        · intro p A hA hpred q hq
          rcases hA with ⟨h1, -⟩ | h1
          · exact ih.2 p A h1 hpred q hq
          · obtain ⟨l, hl, hlit⟩ := Act.mem_head.1 h1
            simp only [Act.headLit, Lit.mk.injEq] at hlit
            obtain ⟨hneg, hag, hat⟩ := hlit
            subst hat
            obtain ⟨y, hy, hyag, hyb⟩ := hψ _ hm.isAct.mem _ hm.isAct.impIn l hl hneg hpred
            have hform := hm.isAct.impIn.form hS hm.isAct.mem
            have hb : a.bodyLit W (Imp.personLit y) ∈ a.body W := Act.mem_body.2 ⟨_, hyb, rfl⟩
            have htrue : TrueAt W (sig 𝒢) s.conf (W.agentOf (a.val y)) ⟨Pred.person, []⟩ :=
              (hm.ready.body _ hb).1 rfl
            have hpers : W.person (W.agentOf (a.val y)) := TrueAt.person hS ih.1 htrue
            cases j with
            | zero =>
              have h1 : l.agent = y := hy
              have h2 : q = p := hq
              rw [h2, ← hag, h1]
              exact hpers
            | succ j =>
              have h1 : l.atom.args[j]? = some (Tm.leaf y) := hy
              have h2 : (l.atom.args.map (Tm.bind a.val))[j]? = some (Tm.leaf q) := hq
              rw [List.getElem?_map, h1] at h2
              simp only [Option.map_some, Tm.bind_leaf, Option.some.injEq] at h2
              rw [h2] at hpers
              exact hpers
  have key : ∀ n, (∀ p, ∀ A ∈ (r.state n).conf p, A.pred ≠ Pred.person) ∧
      (∀ p, ∀ A ∈ (r.state n).conf p, A.pred = ψ → ∀ q, ArgIs p A j q → W.person q) := by
    refine r.induction (Inv := fun s => (∀ p, ∀ A ∈ s.conf p, A.pred ≠ Pred.person) ∧
      (∀ p, ∀ A ∈ s.conf p, A.pred = ψ → ∀ q, ArgIs p A j q → W.person q)) ?_ ?_
    · exact ⟨fun p A hA => absurd hA (by simp [State.initial]),
        fun p A hA => absurd hA (by simp [State.initial])⟩
    · intro n l hl ih
      exact hstepInv _ _ l (r.step n l hl) ih
  exact (key n).2 p A hA hpred q hq

end

end Grassroots.Calculus
