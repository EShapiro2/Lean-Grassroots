/-
Grassroots Contracts Calculus, Section 5, Observation (Participants are persons).
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 465894fd, sections/01d-grassroots.tex.
-/
import Grassroots.Calculus.Activity

namespace Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- Not in the paper since a5251bff.  "Let no implication of a contract of `𝒢` create an agent."
Difference: reading.  Decision 52. -/
def NoCreation (𝒢 : Set (Contract TS)) : Prop :=
  ∀ G ∈ 𝒢, ∀ n ∈ G.imps, ∀ x, ¬ n.imp.Creates x

/-- Not in the paper since a5251bff.  "No act of a contract of `𝒢` creates an agent." -/
theorem NoCreation.created (h : NoCreation 𝒢) {a : Act TS Ag} (ha : a.IsAct W 𝒢) :
    a.created W = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx, -⟩
  rcases ha.impIn with himp | ⟨n, hn, himp⟩
  · rw [himp] at hx
    exact Contract.impliedUndertaking_not_creates hx
  · rw [himp] at hx
    exact h _ ha.mem n hn x (Contract.withUndertakings_creates.1 hx)

open Classical in
/-- Observation (Participants are persons), not in the paper since a5251bff.
"Each participant of an activity under a contract of
`𝒢` is a person."
Difference: widening, reading.  Decisions 15, 52.
Implies: `NoCreation 𝒢` is the condition, by decision 52.  `IsActivity W 𝒢 G P s` is that `s` is
an activity under `G` over `P`, and `Participant W G s p` that `p` is a participant of it.  `hS`
is that `𝒢` is a well-formed set of contracts. -/
theorem participants_persons (hnc : NoCreation 𝒢) {G : Contract TS} {s : ℕ → Option (Act TS Ag)}
    (hs : IsActivity W 𝒢 G P s) {p : Ag} (hp : Participant W G s p) : W.person p := by
  obtain ⟨r, -, hs⟩ := hs
  obtain ⟨k, a, hk, -, hpa⟩ := hp
  rw [hs, projection_speechActs] at hk
  obtain ⟨m, b, hb, hsel, -⟩ := subseq_eq_some.1 hk
  obtain ⟨rfl, -⟩ := actSel_eq_some hsel
  by_contra hnp
  have hex : ∃ m, ∃ b, r.Takes m b ∧ p ∈ b.participants W := ⟨m, a, hb, hpa⟩
  obtain ⟨b, hb', hpb⟩ := Nat.find_spec hex
  have hfirst : ∀ m', m' < Nat.find hex → ∀ c, r.Takes m' c → p ∉ c.participants W :=
    fun m' hm' c hc hpc => Nat.find_min hex hm' ⟨c, hc, hpc⟩
  have hcr := (first_act r hb' hpb hfirst).2 hnp
  rw [hnc.created (r.mayBeTaken hb').isAct] at hcr
  exact hcr

end Grassroots.Calculus
