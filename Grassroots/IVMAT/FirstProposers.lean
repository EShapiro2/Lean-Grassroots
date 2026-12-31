/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4, the first proposer: by W7 each
implication with a guard has one, so the mapping has its choices.
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Assumptions
namespace Grassroots.IVMAT
open Grassroots.Calculus
variable {TS : TypeSystem} {Ag : Type} {W : World TS Ag} {𝒢 : Set (Contract TS)} {P : Set Ag}

/-- A guard `y` of `C` that is an initiator of `C`, and each other agent `z` of `C` or of
its head that `C` does not create. -/
theorem first_proposer_cases {C : Imp TS} {S : Sig TS} {y z : Var} (hg : y ∈ C.guards)
    (hy : C.Initiator S y) (hz : z ∈ C.agents ∨ z ∈ C.headVars) (ho : TS.overAgents (C.ty z))
    (hne : z ≠ y) (hc : ¬ C.Creates z) :
    C.InPrimBodyAtomOf S y z ∨
      (z ∈ C.guards ∧ Imp.personLit y ∈ C.body ∧ Imp.personLit z ∈ C.body) := by
  have hv : z ∈ C.vars := hz.elim (fun h => Imp.agents_subset_vars h) (fun h => Or.inl (Or.inl h))
  cases hy.2 z hv hne with
  | body hl ht ho => exact Or.inl ⟨_, hl, _, ht, ho⟩
  | head _ _ h =>
    rcases h with h | h | ⟨I, ⟨p, q, -, hag, hp, hq, hb, -⟩, h2, h3, h4⟩
    · exact absurd (TS.over_includes _ ho) h
    · exact absurd h hc
    · have k : ∀ u ∈ I.agents, u ∈ C.guards ∧ Imp.personLit u ∈ C.body := by
        intro u hu
        rcases (hag u).1 hu with rfl | rfl
        · exact ⟨h2.2.2.1 _ hp, h2.2.1 _ ((hb _).2 (Or.inl rfl))⟩
        · exact ⟨h2.2.2.1 _ hq, h2.2.1 _ ((hb _).2 (Or.inr rfl))⟩
      exact Or.inr ⟨(k z h4).1, (k y h3).2, (k z h4).2⟩
  | comp _ _ _ _ _ _ hi _ hoc => exact absurd (TS.over_includes _ ho) (hi z hoc)

/-- For voters as Definition (Voters, Recipient) has them and for literals of the
bodies by which each initiator has the variables that the volition does not have, the mapping has its
choices, with no hypothesis on first proposers. -/
theorem exists_choice_gives (hS : ContractSet.WellFormed 𝒢) (V : ActOver W 𝒢 P → Set P)
    (h1 : ∀ g, ∀ x : P, x.1 ∈ g.1.guards W → x ∈ V g)
    (h2 : ∀ g, ∀ x ∈ V g, x.1 ∈ g.1.participants W)
    (h3 : ∀ g, g.1.created W ≠ ∅ → ∀ x : P, x.1 ∈ g.1.participants W → x ∈ V g)
    (h7 : ∀ g, g.1.guards W = ∅ → (∃ x ∈ V g, InitiatorAt W 𝒢 g.1 x.1) ∧ ∃ x ∈ V g, g.1.W5At W 𝒢 x.1)
    (h8 : ∀ g, ∀ l ∈ g.1.head W (sig 𝒢),
      l.neg = true ∨ (sig 𝒢).functional l.atom.pred ∨ (sig 𝒢).counted l.atom.pred →
        ∀ x : P, l.agent = x.1 → x ∈ V g)
    (h4 : ∀ g g', g.1.volition W (sig 𝒢) = g'.1.volition W (sig 𝒢) → V g = V g')
    (B : ActOver W 𝒢 P → P → BLit → Prop) (h5 : ∀ g x l, B g x l → l ∈ (g.1.merged (sig 𝒢)).body)
    (h9 : ∀ g (x : P) l, B g x l → l.neg = false ∧ (g.1.bodyLit W l).agent = x.1 ∧
      ((sig 𝒢).primitive l.atom.pred ∨ (sig 𝒢).computable l.atom.pred))
    (h6 : ∀ g (x : P) v₀, (g.1.merged (sig 𝒢)).Initiator (sig 𝒢) v₀ → W.agentOf (g.1.val v₀) = x.1 →
      ∀ v ∈ (g.1.merged (sig 𝒢)).vars, GivenVia (sig 𝒢) (g.1.merged (sig 𝒢)) v₀ (B g x) v) :
    ∃ Ch : Choice W 𝒢 P, Ch.voters = V ∧ Ch.gives = B := by
  have hi : ∀ g : ActOver W 𝒢 P, ∃ x : P, InitiatorAt W 𝒢 g.1 x.1 := fun g => by
    obtain ⟨v, hv, -⟩ := g.2.1.wf.w7
    exact ⟨⟨_, g.2.2.1.1 (initiator_part ⟨v, hv, rfl⟩)⟩, v, hv, rfl⟩
  have hf : ∀ g : ActOver W 𝒢 P, ∃ x : P, g.1.guards W ≠ ∅ → FirstProposer W 𝒢 g.1 x.1 := fun g => by
    by_cases h : g.1.guards W = ∅
    · exact ⟨(hi g).choose, fun h' => absurd h h'⟩
    · have hne : (g.1.merged (sig 𝒢)).guards ≠ [] := by
        intro e
        refine h (Set.eq_empty_of_forall_notMem ?_)
        rintro _ ⟨y, hy, -⟩
        have : g.1.imp.rep g.1.val y ∈ (g.1.merged (sig 𝒢)).guards :=
          Imp.mem_merge_guards.2 ⟨y, hy, rfl⟩
        rw [e] at this
        simp at this
      obtain ⟨v, hv, hvg⟩ := g.2.1.wf.w7
      exact ⟨⟨_, g.2.2.1.1 (initiator_part ⟨v, hv, rfl⟩)⟩, fun _ => firstProposer_of hS g.2.1 (hvg hne) hv⟩
  choose st hst using hf
  have hp : ∀ g : ActOver W 𝒢 P, ∃ x : P, g.1.guards W = ∅ → x ∈ V g ∧ InitiatorAt W 𝒢 g.1 x.1 := fun g => by
    by_cases h : g.1.guards W = ∅
    · obtain ⟨x, hx⟩ := (h7 g h).1; exact ⟨x, fun _ => hx⟩
    · exact ⟨(hi g).choose, fun h' => absurd h' h⟩
  choose pr hpr using hp
  exact ⟨⟨V, st, pr, h1, h2, h3, fun g h => (h7 g h).2, h8, h4, hst, fun g h => (hpr g h).2,
    fun g h => (hpr g h).1, B, h5, h9, h6, fun _ _ _ => True, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩, rfl, rfl⟩

/-- For voters as Definition (Voters, Recipient) has them the mapping has its choices: by W7 an initiator has
each variable by the literals of the body. -/
theorem exists_choice (hS : ContractSet.WellFormed 𝒢) (V : ActOver W 𝒢 P → Set P)
    (h1 : ∀ g, ∀ x : P, x.1 ∈ g.1.guards W → x ∈ V g)
    (h2 : ∀ g, ∀ x ∈ V g, x.1 ∈ g.1.participants W)
    (h3 : ∀ g, g.1.created W ≠ ∅ → ∀ x : P, x.1 ∈ g.1.participants W → x ∈ V g)
    (h7 : ∀ g, g.1.guards W = ∅ → (∃ x ∈ V g, InitiatorAt W 𝒢 g.1 x.1) ∧ ∃ x ∈ V g, g.1.W5At W 𝒢 x.1)
    (h8 : ∀ g, ∀ l ∈ g.1.head W (sig 𝒢),
      l.neg = true ∨ (sig 𝒢).functional l.atom.pred ∨ (sig 𝒢).counted l.atom.pred →
        ∀ x : P, l.agent = x.1 → x ∈ V g)
    (h4 : ∀ g g', g.1.volition W (sig 𝒢) = g'.1.volition W (sig 𝒢) → V g = V g') :
    ∃ Ch : Choice W 𝒢 P, Ch.voters = V := by
  obtain ⟨Ch, h, -⟩ := exists_choice_gives hS V h1 h2 h3 h7 h8 h4
    (fun g x l => l ∈ (g.1.merged (sig 𝒢)).body ∧ l.neg = false ∧ (g.1.bodyLit W l).agent = x.1 ∧
      ((sig 𝒢).primitive l.atom.pred ∨ (sig 𝒢).computable l.atom.pred)) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)
    fun g x v₀ hv hvx v hv' => by
      by_cases e : v = v₀
      · exact e ▸ .self
      · exact (hv.2 v hv' e).via.mono fun l h => ⟨h.1, h.2.1, by rw [← hvx, ← h.2.2.1]; rfl, h.2.2.2⟩
  exact ⟨Ch, h⟩

/-- An act with a guard whose variables the volition has needs no literal in the body of Propose, as in
`x:done ← x:ready guarded by x`. -/
theorem given_by_volition {S : Sig TS} {C : Imp TS} (hg : C.guards ≠ [])
    (h : ∀ v ∈ C.vars, v ∈ C.headVars ∨ v ∈ C.agents) (x v : Var) (hv : v ∈ C.vars) :
    GivenVia S C x (fun _ => False) v := .volition hg (h v hv)

end Grassroots.IVMAT
