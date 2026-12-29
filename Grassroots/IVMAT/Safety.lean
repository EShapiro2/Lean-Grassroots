/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the
function `σ`, items 3 and 4 of Lemma (Invariants), and Proposition (Safety).
Source: EShapiro2/IVMAT, commit f1a2b1f, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Invariants

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-! ## The function `σ` -/

section Sigma
variable (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A)

/-- "A transaction is due at `x` if it is in the record of `x`, or an agent has it to send to
`x`."
Difference: none. -/
def Due (x : Ag) (r : Att Ag) (g : A) : Prop :=
  .recd (.commit r g) ∈ c x ∨ ∃ y, .send (.commit r g) x ∈ c y

/-- "The agent `x` is bound to a volition `i` if `x` agreed to an attempt in its record, of an act
that `x` guards and that has the volition `i`."
Difference: none. -/
def Bound (x : Ag) (i : Vol) : Prop :=
  ∃ r g, .busy r ∈ c x ∧ .recd (.att r g) ∈ c x ∧ x ∈ S.guards g ∧ S.vol g = i

/-- "`c′_x` is the local state of `x` followed by the transactions due at `x`, each of which
removes and then adds the literals of its `H_x`".  Here the atoms that the transactions remove are
removed, and then those that they add are added; `sigmaConf_eq_of_order` has that each order of
the transactions produces this set.
Difference: reading.  Decision 120. -/
def sigmaConf (x : Ag) : Set Atom :=
  ((c x).app \ {a | ∃ r g, Due c x r g ∧ a ∈ S.del g x}) ∪ {a | ∃ r g, Due c x r g ∧ a ∈ S.add g x}

/-- "`W′` has the pair `(x, i)` if and only if `x` is willing `i` or bound to `i`, and no
transaction with the volition `i` is due at `x`."
Difference: none. -/
def sigmaWills : Set (Ag × Vol) :=
  {z | (.willing z.2 ∈ c z.1 ∨ Bound S c z.1 z.2) ∧ ∀ r g, Due c z.1 r g → S.vol g ≠ z.2}

/-- The function `σ`. -/
def sigma (s : PState Ag Atom Vol A) : SState Ag Atom Vol := ⟨sigmaConf S s.conf, sigmaWills S s.conf⟩

end Sigma

variable {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A} {Δ : Ag → Set Atom}

theorem Inv.due (h : Inv S c H) {x : Ag} {r : Att Ag} {g : A} (hd : Due c x r g) :
    (r, g) ∈ H.atts ∧ r ∈ H.com ∧ x ∈ S.parts g ∧ x ≠ r.by_ ∧ (x ∈ S.voters g → .busy r ∈ c x) := by
  rcases hd with hd | ⟨y, hd⟩
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.commit_rec _ _ _ hd; exact ⟨h1, h2, h3, h4, h5⟩
  · exact (h.commit_send _ _ _ _ hd).2

/-- "At most one transaction of the first kind is due at `x`: that of the attempt that `x` agreed
to." -/
theorem Inv.due_voter (h : Inv S c H) {x : Ag} {r r' : Att Ag} {g : A} (hd : Due c x r g)
    (hx : x ∈ S.voters g) (hb : .busy r' ∈ c x) : r = r' :=
  h.busy_unique _ _ _ ((h.due hd).2.2.2.2 hx) hb

/-- A transaction that is due adds at a recipient deliveries, and removes nothing there. -/
theorem due_recipient (hΔ : S.HasDeliveries Δ) (h : Inv S c H) {x : Ag} {r : Att Ag} {g : A}
    (hd : Due c x r g) (hx : x ∉ S.voters g) : S.del g x = ∅ ∧ S.add g x ⊆ Δ x :=
  ⟨hΔ.recipient_del g x (h.due hd).2.2.1 hx, hΔ.recipient_add g x (h.due hd).2.2.1 hx⟩

/-- If no transaction of an act that `x` is a voter of is due at `x`, then `c′_x` is the local
state of `x` with deliveries. -/
theorem sigmaConf_free (hΔ : S.HasDeliveries Δ) (h : Inv S c H) {x : Ag}
    (hv : ∀ r g, Due c x r g → x ∉ S.voters g) :
    ∃ D, D ⊆ Δ x ∧ sigmaConf S c x = (c x).app ∪ D := by
  refine ⟨{a | ∃ r g, Due c x r g ∧ a ∈ S.add g x}, ?_, ?_⟩
  · rintro a ⟨r, g, hd, ha⟩
    exact (due_recipient hΔ h hd (hv r g hd)).2 ha
  · unfold sigmaConf
    congr 1
    ext a
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_exists, not_and, and_iff_left_iff_imp]
    intro _ r g hd ha
    rw [(due_recipient hΔ h hd (hv r g hd)).1] at ha
    exact ha

/-- Lemma (Invariants), item 4: "If `x` agreed to `r` and the transaction of `r` is not due at `x`,
then the act of `r` is ready at `x` in `c′_x`." -/
def Holds4 (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) : Prop :=
  ∀ x r g, .busy r ∈ c x → .recd (.att r g) ∈ c x → ¬ Due c x r g → S.cond g x (sigmaConf S c x)

/-- `x` agreed to the attempt `r`, which is in its record as an attempt of `g`. -/
def Agreed (c : PConf Ag Atom Vol A) (x : Ag) (r : Att Ag) (g : A) : Prop :=
  .busy r ∈ c x ∧ .recd (.att r g) ∈ c x

theorem bound_iff {x : Ag} {i : Vol} :
    Bound S c x i ↔ ∃ r g, Agreed c x r g ∧ x ∈ S.guards g ∧ S.vol g = i := by
  simp [Bound, Agreed, and_assoc]

theorem Inv.agreed_due (h : Inv S c H) {x : Ag} {r r' : Att Ag} {g g' : A} (ha : Agreed c x r g)
    (hd : Due c x r' g') (hx : x ∈ S.voters g') : r' = r ∧ g' = g := by
  have hr := h.due_voter hd hx ha.1
  subst hr
  exact ⟨rfl, h.atts_fun _ _ _ (h.due hd).1 (h.rec_att _ _ _ ha.2).1⟩

/-- An agent is willing only a volition of an act that it guards, and a volition of `𝒢^P` is willed
only for a person or an operated agent. -/
structure Inv2 (S : Sys Ag Atom Vol A) (s : PState Ag Atom Vol A) : Prop where
  willing_guard : ∀ x i, .willing i ∈ s.conf x → ∃ g, x ∈ S.guards g ∧ S.vol g = i
  wills_ok : ∀ z ∈ s.wills, S.person z.1 ∨ S.operated z.1

/-! ## Changes of the value of `σ` -/

section Changes
variable {c' : PConf Ag Atom Vol A}

theorem sigmaConf_congr {x : Ag} (ha : ∀ a, .app a ∈ c' x ↔ .app a ∈ c x)
    (hd : ∀ r g, Due c' x r g ↔ Due c x r g) : sigmaConf S c' x = sigmaConf S c x := by
  have : (c' x).app = (c x).app := Set.ext ha
  simp only [sigmaConf, this, hd]

/-- The label that a transition of `𝒢^P` gives to a change of the value of `σ` (Definition
Implementation, Correct, Complete). -/
inductive InducedLabel (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) :
    PLabel Ag Vol A → SLabel Ag Vol A → Prop
  | willing {x i} : InducedLabel S c (.loc x (.willing i)) (.will x i)
  | create {g} : InducedLabel S c (.create g) (.will (S.starter g) (S.vol g))
  | commit {x r g} : InducedLabel S c (.loc x (.commit r g)) (.act g)
  | withdraw {x i} : InducedLabel S c (.loc x (.withdraw i)) (.unwill x i)
  | abort {x r g} : InducedLabel S c (.loc x (.abort r g)) (.unwill x (S.vol g))
  | close {x r g} : .recd (.att r g) ∈ c x →
      InducedLabel S c (.loc x (.closeAbort r)) (.unwill x (S.vol g))

/-- A transition keeps the value of `σ`, or changes it by a transition of `𝒢` with its label. -/
def Matches (S : Sys Ag Atom Vol A) (s : PState Ag Atom Vol A) (l : PLabel Ag Vol A)
    (s' : PState Ag Atom Vol A) : Prop :=
  sigma S s' = sigma S s ∨ ∃ l', InducedLabel S s.conf l l' ∧ S.Step (sigma S s) l' (sigma S s')

/-- What the value of `σ` depends on is kept. -/
theorem quiet {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h4 : Holds4 S s.conf)
    (ha : ∀ y a, .app a ∈ s'.conf y ↔ .app a ∈ s.conf y)
    (hw : ∀ y i, .willing i ∈ s'.conf y ↔ .willing i ∈ s.conf y)
    (hd : ∀ y r g, Due s'.conf y r g ↔ Due s.conf y r g)
    (hg : ∀ y r g, Agreed s'.conf y r g ↔ Agreed s.conf y r g) :
    Holds4 S s'.conf ∧ Matches S s l s' := by
  have hc : ∀ y, sigmaConf S s'.conf y = sigmaConf S s.conf y :=
    fun y => sigmaConf_congr (ha y) (hd y)
  constructor
  · intro y r g h1 h2 h3
    have := (hg y r g).1 ⟨h1, h2⟩
    rw [hc]
    exact h4 y r g this.1 this.2 (fun h => h3 ((hd _ _ _).2 h))
  · left
    ext1
    · exact funext hc
    · ext z
      simp only [sigma, sigmaWills, Set.mem_ofPred_eq, bound_iff, hw, hd, hg]

/-- The pair of one agent and one volition may leave the wills. -/
theorem fewer {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} {x : Ag} {i : Vol}
    (hl : InducedLabel S s.conf l (.unwill x i))
    (hc : ∀ y, sigmaConf S s'.conf y = sigmaConf S s.conf y)
    (hw : ∀ z ∈ sigmaWills S s'.conf, z ∈ sigmaWills S s.conf)
    (hw' : ∀ z ∈ sigmaWills S s.conf, z ≠ (x, i) → z ∈ sigmaWills S s'.conf) :
    Matches S s l s' := by
  have hc' : sigmaConf S s'.conf = sigmaConf S s.conf := funext hc
  by_cases hz : (x, i) ∈ sigmaWills S s.conf ∧ (x, i) ∉ sigmaWills S s'.conf
  · right
    refine ⟨_, hl, ?_⟩
    have : sigma S s' = ⟨sigmaConf S s.conf, sigmaWills S s.conf \ {(x, i)}⟩ := by
      ext1
      · exact hc'
      · ext z
        by_cases h : z = (x, i)
        · subst h; simp [sigma, hz.2]
        · simp only [sigma, Set.mem_sdiff, Set.mem_singleton_iff, h, not_false_eq_true, and_true]
          exact ⟨hw z, fun h' => hw' z h' h⟩
    rw [this]
    exact .unwill hz.1
  · left
    ext1
    · exact hc'
    · ext z
      refine ⟨hw z, fun h => ?_⟩
      by_cases h' : z = (x, i)
      · subst h'; by_contra h''; exact hz ⟨h, h''⟩
      · exact hw' z h h'

/-- The pair of one agent and one volition may come to the wills. -/
theorem more {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} {x : Ag} {g : A}
    (hl : InducedLabel S s.conf l (.will x (S.vol g))) (hx : x ∈ S.guards g)
    (hp : S.person x ∨ S.operated x ∧ (sigmaConf S s.conf x).Nonempty)
    (hc : ∀ y, sigmaConf S s'.conf y = sigmaConf S s.conf y)
    (hw : ∀ z ∈ sigmaWills S s.conf, z ∈ sigmaWills S s'.conf)
    (hw' : ∀ z ∈ sigmaWills S s'.conf, z ≠ (x, S.vol g) → z ∈ sigmaWills S s.conf) :
    Matches S s l s' := by
  have hc' : sigmaConf S s'.conf = sigmaConf S s.conf := funext hc
  by_cases hz : (x, S.vol g) ∈ sigmaWills S s'.conf ∧ (x, S.vol g) ∉ sigmaWills S s.conf
  · right
    refine ⟨_, hl, ?_⟩
    have : sigma S s' = ⟨sigmaConf S s.conf, insert (x, S.vol g) (sigmaWills S s.conf)⟩ := by
      ext1
      · exact hc'
      · ext z
        by_cases h : z = (x, S.vol g)
        · subst h; simp [sigma, hz.1]
        · simp only [sigma, Set.mem_insert_iff, h, false_or]
          exact ⟨fun h' => hw' z h' h, hw z⟩
    rw [this]
    exact .will hx hp hz.2
  · left
    ext1
    · exact hc'
    · ext z
      refine ⟨fun h => ?_, hw z⟩
      by_cases h' : z = (x, S.vol g)
      · subst h'; by_contra h''; exact hz ⟨h, h''⟩
      · exact hw' z h h'

end Changes

/-- An agent that is present has an undertaking in `c′_x`, or is a person. -/
theorem present_sigma (wf : S.WF) {x : Ag} (hp : Present S x (c x))
    (ho : S.person x ∨ S.operated x) : S.person x ∨ S.operated x ∧ (sigmaConf S c x).Nonempty := by
  rcases hp with hp | ⟨a, ha, hm⟩
  · exact .inl hp
  · refine ho.imp_right fun ho => ⟨ho, a, .inl ⟨hm, ?_⟩⟩
    rintro ⟨r, g, -, hd⟩
    exact wf.permanent _ _ _ hd ha

/-! ## The transitions -/

section Steps
variable [LinearOrder Ag] {w : Set (Ag × PVol Ag Vol A)} {w' : Set (Ag × PVol Ag Vol A)}

/-- The facts of a transition by an implication of one agent on which `σ` depends. -/
theorem due_upd {x y : Ag} {D N : PLoc Ag Atom Vol A} {r : Att Ag} {g : A}
    (hD : ∀ r g y, .send (.commit r g) y ∉ D) :
    Due (Function.update c x ((c x \ D) ∪ N)) y r g ↔
      (.recd (.commit r g) ∈ c y ∧ ¬ (y = x ∧ .recd (.commit r g) ∈ D)) ∨
      (y = x ∧ .recd (.commit r g) ∈ N) ∨ (∃ z, .send (.commit r g) y ∈ c z) ∨
      .send (.commit r g) y ∈ N := by
  simp only [Due, mem_upd]
  constructor
  · rintro (⟨rfl, ⟨h1, h2⟩ | h⟩ | ⟨h, h'⟩ | ⟨z, ⟨rfl, ⟨h1, h2⟩ | h⟩ | ⟨h, h'⟩⟩) <;> grind
  · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩ | ⟨z, h⟩ | h)
    · by_cases hy : y = x
      · subst hy; exact .inl (.inl ⟨rfl, .inl ⟨h1, fun h => h2 ⟨rfl, h⟩⟩⟩)
      · exact .inl (.inr ⟨hy, h1⟩)
    · exact .inl (.inl ⟨rfl, .inr h⟩)
    · by_cases hz : z = x
      · subst hz; exact .inr ⟨z, .inl ⟨rfl, .inl ⟨h, hD _ _ _⟩⟩⟩
      · exact .inr ⟨z, .inr ⟨hz, h⟩⟩
    · exact .inr ⟨x, .inl ⟨rfl, .inr h⟩⟩

end Steps

end Grassroots.IVMAT
