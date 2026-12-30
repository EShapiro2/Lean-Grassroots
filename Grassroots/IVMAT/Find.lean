/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 6 (A Check of the Contracts),
"Finding the voters".
Source: EShapiro2/IVMAT, commit 310b447, sections/check.tex.
-/
import Grassroots.IVMAT.FinitelyMany

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

open Grassroots.Calculus

variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- Voters of the implications: an implication of a contract, with one of its agents. -/
abbrev ImpVoters (TS : TypeSystem) := Set ((Contract TS × Imp TS) × Var)

/-- The implication of an act, taken with its contract. -/
def impOf (g : ActOver W 𝒢 P) : Contract TS × Imp TS := (g.1.contract, g.1.imp)

/-- The voters of an act: the values of the voters of its implication. -/
def votersOf (V : ImpVoters TS) (g : ActOver W 𝒢 P) : Set P :=
  {x | ∃ v ∈ g.1.imp.agents, (impOf g, v) ∈ V ∧ W.agentOf (g.1.val v) = x.1}

/-- "The deliveries are the atoms, of predicates that are neither functional nor counted, that acts add at
their recipients." -/
def deliveriesOf (V : ImpVoters TS) (m : P) : Set (GAtom Ag) :=
  {b | ((sig 𝒢).primitive b.pred ∧ ¬ (sig 𝒢).functional b.pred ∧ ¬ (sig 𝒢).counted b.pred) ∧
    ∃ g : ActOver W 𝒢 P, m ∉ votersOf V g ∧ AddsAt W 𝒢 g.1 m b}

/-- "to make a participant of an act a voter is to make a voter of each agent of its implication that has
this participant as its value" -/
def makeVoter (V : ImpVoters TS) (g : ActOver W 𝒢 P) (m : P) : ImpVoters TS :=
  V ∪ {k | k.1 = impOf g ∧ k.2 ∈ g.1.imp.agents ∧ W.agentOf (g.1.val k.2) = m.1}

/-- "we make each participant of the act a voter" -/
def makeAll (V : ImpVoters TS) (g : ActOver W 𝒢 P) : ImpVoters TS :=
  V ∪ {k | k.1 = impOf g ∧ k.2 ∈ g.1.imp.agents}

/-- The act `g` fails at its voter `m` by the delivery `d`. -/
def FailsBy (g : ActOver W 𝒢 P) (m : P) (d : GAtom Ag) : Prop :=
  AddsAt W 𝒢 g.1 m d ∨ RemovesAt W 𝒢 g.1 m d ∨ (∃ u, Forbids W 𝒢 g.1 m u ∧ Atom.IsInstance u d) ∨
    DerivesFrom W 𝒢 g.1 m d.pred

variable (W 𝒢 P) in
/-- A change of the voters by steps 1 and 3.
"We make a voter of each participant that is a voter of another act with the same volition"
"If an act fails at one of its recipients, then we make each participant of the act a voter.  If an act
fails at one of its voters by a delivery there, then we do the same to each act that adds that delivery at
a recipient."
A change is of one act, and the changes are taken in any order.
Difference: representation.  Decision 170. -/
inductive Change (V : ImpVoters TS) : ImpVoters TS → Prop
  | same (g g' : ActOver W 𝒢 P) (m : P) : g.1.volition W (sig 𝒢) = g'.1.volition W (sig 𝒢) →
      m ∈ votersOf V g' → m ∉ votersOf V g → Change V (makeVoter V g m)
  | recipient (g : ActOver W 𝒢 P) (m : P) : m.1 ∈ g.1.participants W → m ∉ votersOf V g →
      ¬ PassesRecipient (votersOf V) (deliveriesOf (W := W) (𝒢 := 𝒢) V) g m → Change V (makeAll V g)
  | voter (g g' : ActOver W 𝒢 P) (m : P) (d : GAtom Ag) : m ∈ votersOf V g →
      d ∈ deliveriesOf (W := W) (𝒢 := 𝒢) V m → FailsBy g m d →
      m ∉ votersOf V g' → AddsAt W 𝒢 g'.1 m d → Change V (makeAll V g')

/-- The agents of the implications of the contracts. -/
def impAgents (𝒢 : Set (Contract TS)) : ImpVoters TS :=
  {k | k.1.1 ∈ 𝒢 ∧ k.1.1.ImpIn k.1.2 ∧ k.2 ∈ k.1.2.agents}

theorem impAgents_finite (h𝒢 : 𝒢.Finite) : (impAgents 𝒢).Finite := by
  have hC : ∀ G : Contract TS, {C | G.ImpIn C}.Finite := by
    intro G
    refine ((Set.finite_singleton G.impliedUndertaking).union
      ((List.finite_toSet G.imps).image fun n => G.withUndertakings n.imp)).subset ?_
    rintro C (h | ⟨n, hn, h⟩)
    · exact .inl h
    · exact .inr ⟨n, hn, h.symm⟩
  refine (h𝒢.biUnion fun G _ => (hC G).biUnion fun C _ =>
    (C.agents_finite.image fun v => ((G, C), v))).subset ?_
  rintro ⟨⟨G, C⟩, v⟩ ⟨h1, h2, h3⟩
  exact Set.mem_biUnion h1 (Set.mem_biUnion h2 ⟨v, h3, rfl⟩)

/-- A change makes a voter of another agent of an implication. -/
theorem Change.ssubset {V V' : ImpVoters TS} (h : Change W 𝒢 P V V') : V ⊂ V' := by
  have key : ∀ (g : ActOver W 𝒢 P) (m : P) (V' : ImpVoters TS), m.1 ∈ g.1.participants W →
      m ∉ votersOf V g → V ⊆ V' → (∀ v ∈ g.1.imp.agents, W.agentOf (g.1.val v) = m.1 → (impOf g, v) ∈ V') →
      V ⊂ V' := by
    rintro g m V' ⟨v, hv, hvm⟩ hn hs h
    exact ⟨hs, fun h' => hn ⟨v, hv, h' (h v hv hvm), hvm⟩⟩
  cases h with
  | same g g' m hv h1 h2 =>
    obtain ⟨v, hv1, -, hv2⟩ := h1
    have : m.1 ∈ g.1.participants W := by
      have := congrArg Volition.parts hv
      rw [show g.1.participants W = g'.1.participants W from this]
      exact ⟨v, hv1, hv2⟩
    exact key g m _ this h2 Set.subset_union_left fun v h h' => .inr ⟨rfl, h, h'⟩
  | recipient g m h1 h2 _ => exact key g m _ h1 h2 Set.subset_union_left fun v h _ => .inr ⟨rfl, h⟩
  | voter g g' m d _ _ _ h1 h2 =>
    exact key g' m _ (Act.head_agent_mem h2) h1 Set.subset_union_left fun v h _ => .inr ⟨rfl, h⟩

theorem Change.agents {V V' : ImpVoters TS} (h : Change W 𝒢 P V V') (hV : V ⊆ impAgents 𝒢) :
    V' ⊆ impAgents 𝒢 := by
  have key : ∀ (g : ActOver W 𝒢 P) v, v ∈ g.1.imp.agents → (impOf g, v) ∈ impAgents 𝒢 :=
    fun g v hv => ⟨g.2.1.mem, g.2.1.impIn, hv⟩
  cases h with
  | same g =>
    rintro ⟨k, v⟩ (h | ⟨h, h', -⟩)
    · exact hV h
    · obtain rfl : k = impOf g := h
      exact key g v h'
  | recipient g =>
    rintro ⟨k, v⟩ (h | ⟨h, h'⟩)
    · exact hV h
    · obtain rfl : k = impOf g := h
      exact key g v h'
  | voter _ g =>
    rintro ⟨k, v⟩ (h | ⟨h, h'⟩)
    · exact hV h
    · obtain rfl : k = impOf g := h
      exact key g v h'

/-- "The implications are finitely many, and each change makes a voter of another of their agents, so the
changes are finitely many." -/
theorem changes_finite (h𝒢 : 𝒢.Finite) :
    ¬ ∃ f : ℕ → ImpVoters TS, f 0 ⊆ impAgents 𝒢 ∧ ∀ n, Change W 𝒢 P (f n) (f (n + 1)) := by
  rintro ⟨f, h0, h⟩
  have h1 : ∀ n, f n ⊆ impAgents 𝒢 := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact (h n).agents ih
  have h2 : StrictMono f := strictMono_nat_of_lt_succ fun n => (h n).ssubset
  exact Set.infinite_range_of_injective h2.injective
    ((impAgents_finite h𝒢).finite_subsets.subset (by rintro _ ⟨n, rfl⟩; exact h1 n))

/-- "The voters that we reach pass the check." -/
theorem reached_pass {V : ImpVoters TS} (h : ∀ V', ¬ Change W 𝒢 P V V') :
    PassCheck (votersOf (W := W) (𝒢 := 𝒢) (P := P) V) (deliveriesOf (W := W) (𝒢 := 𝒢) V) ∧
      ∀ g g' : ActOver W 𝒢 P, g.1.volition W (sig 𝒢) = g'.1.volition W (sig 𝒢) →
        votersOf V g = votersOf V g' := by
  have hsub : ∀ g g' : ActOver W 𝒢 P, g.1.volition W (sig 𝒢) = g'.1.volition W (sig 𝒢) →
      votersOf V g' ⊆ votersOf V g := fun g g' hv m hm => by
    by_contra hn; exact h _ (.same g g' m hv hm hn)
  have hf : ∀ (g : ActOver W 𝒢 P) (m : P), m ∈ votersOf V g →
      ∀ d ∈ deliveriesOf (W := W) (𝒢 := 𝒢) V m, ¬ FailsBy g m d := by
    intro g m hm d hd hb
    obtain ⟨-, g', h1, h2⟩ := id hd
    exact h _ (.voter g g' m d hm hd hb h1 h2)
  refine ⟨⟨fun m d hd => hd.1, fun g m hm => ⟨?_, ?_, ?_⟩, fun g m h1 h2 => ?_⟩,
    fun g g' hv => (hsub g' g hv.symm).antisymm (hsub g g' hv)⟩
  · exact fun d hd => ⟨fun h' => hf g m hm d hd (.inl h'), fun h' => hf g m hm d hd (.inr (.inl h'))⟩
  · exact fun d hd u hu hi => hf g m hm d hd (.inr (.inr (.inl ⟨u, hu, hi⟩)))
  · exact fun d hd h' => hf g m hm d hd (.inr (.inr (.inr h')))
  · by_contra hn; exact h _ (.recipient g m h1 h2 hn)

/-- From any voters, the changes reach voters that pass the check. -/
theorem find_voters (h𝒢 : 𝒢.Finite) {V₀ : ImpVoters TS} (h0 : V₀ ⊆ impAgents 𝒢) :
    ∃ V, Relation.ReflTransGen (Change W 𝒢 P) V₀ V ∧ V₀ ⊆ V ∧
      PassCheck (votersOf (W := W) (𝒢 := 𝒢) (P := P) V) (deliveriesOf (W := W) (𝒢 := 𝒢) V) ∧
      ∀ g g' : ActOver W 𝒢 P, g.1.volition W (sig 𝒢) = g'.1.volition W (sig 𝒢) →
        votersOf V g = votersOf V g' := by
  classical
  by_contra hno
  have hsub : ∀ V, Relation.ReflTransGen (Change W 𝒢 P) V₀ V → V₀ ⊆ V := fun V h => by
    induction h with
    | refl => exact subset_rfl
    | tail _ h ih => exact ih.trans h.ssubset.subset
  have hnext : ∀ V : {V // Relation.ReflTransGen (Change W 𝒢 P) V₀ V},
      ∃ V' : {V // Relation.ReflTransGen (Change W 𝒢 P) V₀ V}, Change W 𝒢 P V.1 V'.1 := by
    rintro ⟨V, hV⟩
    by_contra h
    push Not at h
    exact hno ⟨V, hV, hsub V hV, reached_pass fun V' h' => h ⟨V', hV.tail h'⟩ h'⟩
  choose nx hnx using hnext
  exact changes_finite (W := W) (P := P) h𝒢 ⟨fun n => (nx^[n] ⟨V₀, .refl⟩).1, h0, fun n => by
    simp only [Function.iterate_succ_apply']; exact hnx _⟩

end Grassroots.IVMAT
