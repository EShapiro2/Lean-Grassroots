/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): Theorem (Compilation) and Corollary (Cascade), of the contracts of the Calculus.
Source: EShapiro2/IVMAT, commit 48e5add, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.FinitelyMany
import Grassroots.IVMAT.PutUp
import Grassroots.IVMAT.OwnActs
import Grassroots.IVMAT.Assumptions
import Grassroots.IVMAT.Rest

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- A guard of an act is not an agent that an act with the same volition creates.  The Calculus has it
for an act in which no guard has the value of another variable: by C4 a head atom of `undertake` is not
at a guard, and an agent that an act creates undertakes its contract by it. -/
def GuardsApart (Ch : Choice W 𝒢 P) : Prop :=
  ∀ g g' : ActOver W 𝒢 P, ∀ x ∈ (sysOf W 𝒢 P Ch.rules).guards g,
    (sysOf W 𝒢 P Ch.rules).vol g' = (sysOf W 𝒢 P Ch.rules).vol g →
    x ∉ (sysOf W 𝒢 P Ch.rules).created g'

/-- W7 of the Calculus gives what `Sys.Finitary` has, where `𝒢` is finite. -/
theorem contracts_finitary (hS : Setting W 𝒢) (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P) :
    (sysOf W 𝒢 P Ch.rules).Finitary := by
  intro x s I hs hI
  refine (acts_finite hS Ch h𝒢 x hs hI).subset ?_
  rintro g ⟨h1, h2, h3⟩
  exact ⟨h1, h2, fun h => h3 fun h' => h (guards_empty hS Ch h')⟩

/-- Theorem (Compilation), of the contracts of the Calculus.  Item 1: "If `r` creates new agents, then
`τ(r)` is a run of `𝒢^P` over `P`."  Item 2: "If also `r` is correct, each approval question of an
attempt in `r` is answered or decided, and the machines find each act in `r`, then `τ(r)` is a correct
run of `𝒢^P` over `P`."
Before the theorem: "Let the voters have deliveries".  Item 1 does not need it.
Difference: representation.  Decisions 166, 168, 169, 219. -/
theorem compilation_contracts [Finite P] [LinearOrder P] (hS : Setting W 𝒢)
    (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P) (hg : GuardsApart Ch) {D : Dispatch (sysOf W 𝒢 P Ch.rules)} (r : CRun D)
    (σ : Order r) (hn : r.CreatesNew) :
    ∃ R : PRun (sysOf W 𝒢 P Ch.rules),
      (∀ k s, once (fun n => tau D (r.state n)) k = some s → R.state k = s) ∧
      ((∃ Δ : P → Set (GAtom Ag), Deliveries Ch.voters Δ) → σ.Rules → σ.Answered → r.FindsEach → R.CorrectWith ∅) :=
  ⟨r.induces (contracts_wf hS Ch) (contracts_names hS Ch) hn, r.induces_once _ _ hn, fun ⟨Δ, hD⟩ hc' hA hf => by
    have hc := hc'.correct (contracts_wf hS Ch) (contracts_finitary hS h𝒢 Ch)
    exact compilation_correct _ (hD.has hS Ch.rules) (contracts_heads hS Ch fun m d hd => (hD.atoms m d hd).2.1) _ (contracts_firsts hS Ch) (contracts_acts hS Ch).created_parts hg r hn hc.correct
      (hc.answered hA) hf⟩

/-- Corollary (Cascade), of the contracts of the Calculus: "Let the voters have deliveries".  "Let the voters also suffice."
"If `r` creates new agents, then `σ(τ(r))` is a run of `𝒢` over `P`.  If also `r` is correct, each
approval question of an attempt in `r` is answered or decided, and the machines find each act in `r`,
then `σ(τ(r))` is a correct run of `𝒢` over `P`."
Difference: representation.  Decisions 166, 168, 169. -/
theorem cascade_contracts [Finite P] [LinearOrder P] (hS : Setting W 𝒢)
    (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P) (hg : GuardsApart Ch) {Δ : P → Set (GAtom Ag)} (hD : Deliveries Ch.voters Δ)
    (hs : (sysOf W 𝒢 P Ch.rules).Suffice) {D : Dispatch (sysOf W 𝒢 P Ch.rules)} (r : CRun D)
    (σ : Order r) (hn : r.CreatesNew) :
    ∃ R : PRun (sysOf W 𝒢 P Ch.rules),
      (∀ k s, once (fun n => tau D (r.state n)) k = some s → R.state k = s) ∧
      (sysOf W 𝒢 P Ch.rules).IsRun (induced R) (inducedLab R) ∧
      (σ.Rules → σ.Answered → r.FindsEach →
        (sysOf W 𝒢 P Ch.rules).CorrectFor (induced R) (inducedLab R) Set.univ) :=
  ⟨r.induces (contracts_wf hS Ch) (contracts_names hS Ch) hn, r.induces_once _ _ hn,
    cascade_isRun _ _ (hD.has hS Ch.rules) hs r hn, fun hc' hA hf => by
      have hc := hc'.correct (contracts_wf hS Ch) (contracts_finitary hS h𝒢 Ch)
      exact cascade_correct _ (contracts_heads hS Ch fun m d hd => (hD.atoms m d hd).2.1) (hD.has hS Ch.rules)
        ⟨contracts_acts hS Ch, ⟨contracts_tests hS Ch hD⟩, ⟨contracts_inits hS Ch hD⟩, hs⟩ _ (contracts_firsts hS Ch) hg r hn
        hc.correct (hc.answered hA) hf⟩

/-- Proposition (Rest), of the contracts of the Calculus: "A correct run of `𝒢^P` over `P` with finitely many
transitions by Will and by Decide with the commit is finite."
Difference: reading.  Decision 219. -/
theorem rest_contracts [Finite P] [LinearOrder P] (hS : Setting W 𝒢) (h𝒢 : 𝒢.Finite) (Ch : Choice W 𝒢 P)
    {Δ : P → Set (GAtom Ag)} (hD : Deliveries Ch.voters Δ) (r : PRun (sysOf W 𝒢 P Ch.rules)) (hr : r.CorrectWith ∅)
    (hw : Ev fun n => ∀ x v, r.label n ≠ some (.will x v))
    (hc : Ev fun n => ∀ x r₁ g, r.label n ≠ some (.loc x (.commit r₁ g))) : ∃ n, r.label n = none :=
  rest (M := contracts_names hS Ch) (Δ := fun m => Δ m)
    ⟨contracts_wf hS Ch, hD.has hS Ch.rules, contracts_heads hS Ch fun m d hd => (hD.atoms m d hd).2.1, hr.near⟩
    (contracts_finitary hS h𝒢 Ch) hw hc

end Grassroots.IVMAT
