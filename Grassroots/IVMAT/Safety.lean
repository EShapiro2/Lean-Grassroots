/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the
function `σ`, items 3 and 4 of Lemma (Invariants), and Proposition (Safety).
Source: EShapiro2/IVMAT, commit 48e5add, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Invariants
import Grassroots.IVMAT.Exchange

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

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

/-- "`c′_x` is the set that the transactions due at `x` produce from the local state of `x`: first
each removes, and then each adds, the literals of its `H_x`".
Difference: none. -/
def sigmaConf (x : Ag) : Set Atom :=
  ((c x).app \ {a | ∃ r g, Due c x r g ∧ a ∈ S.del g x (c x).app}) ∪
    {a | ∃ r g, Due c x r g ∧ a ∈ S.add g x (c x).app}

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

/-- "If the transaction of an attempt `e` is due at a voter `x` of its act, then `x` agreed to `e`." -/
theorem Inv.due_rec (h : Inv S c H) {x : Ag} {r : Att Ag} {g : A} (hd : Due c x r g)
    (hx : x ∈ S.voters g) : .busy r ∈ c x ∧ .recd (.att r g) ∈ c x := by
  have hb := (h.due hd).2.2.2.2 hx
  obtain ⟨g', h1, -⟩ := h.busy_rec _ _ hb
  exact ⟨hb, h.atts_fun _ _ _ (h.rec_att _ _ _ h1).1 (h.due hd).1 ▸ h1⟩

/-- A transaction that is due adds at a recipient deliveries, and removes nothing there. -/
theorem due_recipient (hΔ : S.HasDeliveries Δ) (h : Inv S c H) {x : Ag} {r : Att Ag} {g : A}
    (hd : Due c x r g) (hx : x ∉ S.voters g) : (∀ s, S.del g x s = ∅) ∧ ∀ s, S.add g x s ⊆ Δ x :=
  ⟨fun s => hΔ.recipient_del g x s (h.due hd).2.2.1 hx,
    fun s => hΔ.recipient_add g x s (h.due hd).2.2.1 hx⟩

theorem mem_app {s : PLoc Ag Atom Vol A} {a : Atom} : a ∈ s.app ↔ .app a ∈ s := Iff.rfl

/-- What an act that is due adds at a recipient does not depend on the local state. -/
theorem due_same (hΔ : S.HasDeliveries Δ) (h : Inv S c H) {x : Ag} {r : Att Ag} {g : A}
    (hd : Due c x r g) (hx : x ∉ S.voters g) (s s' : Set Atom) : S.add g x s = S.add g x s' :=
  hΔ.recipient_same g x s s' (h.due hd).2.2.1 hx

/-- `c′_x` is a set `s` with deliveries, where the transactions that are due at `x`, and that `x` is a voter of,
change each atom in which `s` and the local state of `x` differ. -/
theorem sigma_voters (hΔ : S.HasDeliveries Δ) (h : Inv S c H) (x : Ag) :
    ∃ s D, sigmaConf S c x = s ∪ D ∧ D ⊆ Δ x ∧ (∀ a, ¬ (a ∈ (c x).app ↔ a ∈ s) →
      ∃ r g', Due c x r g' ∧ x ∈ S.voters g' ∧ a ∈ S.changes g' x (c x).app) ∧
      ∀ a ∈ Δ x, a ∈ (c x).app → a ∈ s := by
  refine ⟨((c x).app \ {a | ∃ r g', Due c x r g' ∧ x ∈ S.voters g' ∧ a ∈ S.del g' x (c x).app}) ∪
    {a | ∃ r g', Due c x r g' ∧ x ∈ S.voters g' ∧ a ∈ S.add g' x (c x).app},
    {a | ∃ r g', Due c x r g' ∧ x ∉ S.voters g' ∧ a ∈ S.add g' x (c x).app}, ?_, ?_, ?_, ?_⟩
  · ext a
    have k : ∀ r g', Due c x r g' → x ∉ S.voters g' → a ∉ S.del g' x (c x).app := fun r g' hd hn => by
      rw [(due_recipient hΔ h hd hn).1]; exact id
    simp only [sigmaConf, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    grind
  · rintro a ⟨r, g', hd, hn, ha⟩
    exact (due_recipient hΔ h hd hn).2 _ ha
  · intro a ha
    by_contra h1
    refine ha ?_
    simp only [Sys.changes, Set.mem_union, not_exists, not_and, not_or] at h1
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    grind
  · rintro a ha h1
    refine .inl ⟨h1, ?_⟩
    rintro ⟨r, g', -, hv', hd⟩
    exact hΔ.voter_del g' x hv' _ a hd ha

/-- If the acts of the transactions that are due at `x`, and that `x` is a voter of, do not conflict with `g` at
`x`, then acts that do not conflict with `g` at `x` change there each atom in which that set `s` and the local
state of `x` differ. -/
theorem sigma_split (hΔ : S.HasDeliveries Δ) (h : Inv S c H) {x : Ag} {g : A}
    (hv : ∀ r g', Due c x r g' → x ∈ S.voters g' → ¬ S.conflict g' g x) :
    ∃ s D, sigmaConf S c x = s ∪ D ∧ D ⊆ Δ x ∧ S.Indiff g x (c x).app s ∧ ∀ a ∈ Δ x, a ∈ (c x).app → a ∈ s := by
  obtain ⟨s, D, h1, h2, h3, h4⟩ := sigma_voters hΔ h x
  refine ⟨s, D, h1, h2, fun a ha => ?_, h4⟩
  obtain ⟨r, g', h5, h6, h7⟩ := h3 a ha
  exact ⟨g', _, h6, hv r g' h5 h6, h7⟩

/-- So `g` is ready at `x` in `c′_x` if it is in the local state of `x`, and changes the same there. -/
theorem sigma_indiff (wf : S.WF) (hΔ : S.HasDeliveries Δ) (h : Inv S c H) {x : Ag} {g : A} (hx : x ∈ S.voters g)
    (hv : ∀ r g', Due c x r g' → x ∈ S.voters g' → ¬ S.conflict g' g x) :
    (S.isLocal (sigmaConf S c x) → S.cond g x (c x).app → S.cond g x (sigmaConf S c x)) ∧
      S.add g x (sigmaConf S c x) = S.add g x (c x).app ∧ S.del g x (sigmaConf S c x) = S.del g x (c x).app := by
  obtain ⟨s, D, he, hD, hi, -⟩ := sigma_split hΔ h hv
  obtain ⟨h1, -, h2, h3⟩ := wf.indiff g x hx _ _ hi
  obtain ⟨h4, h5⟩ := hΔ.voter_same g x hx s D hD
  rw [he, h4, h5]
  exact ⟨fun hl hc => hΔ.keeps_union wf hx hl hD (h1.1 hc), h2.symm, h3.symm⟩

/-- Lemma (Invariants), item 4: "If `x` agreed to `e`, then the act of `e` is ready at `x` in
the local state of `x`.  If also the transaction of `e` is not due at `x`, then the act is ready at `x` in
`c′_x`."  This is the second; the theorems are `agreed_ready` and `agreed_ready_sigma`. -/
def Holds4 (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) : Prop :=
  ∀ x r g, .busy r ∈ c x → .recd (.att r g) ∈ c x → ¬ Due c x r g → S.cond g x (sigmaConf S c x)

/-- `x` agreed to the attempt `r`, which is in its record as an attempt of `g`. -/
def Agreed (c : PConf Ag Atom Vol A) (x : Ag) (r : Att Ag) (g : A) : Prop :=
  .busy r ∈ c x ∧ .recd (.att r g) ∈ c x

theorem bound_iff {x : Ag} {i : Vol} :
    Bound S c x i ↔ ∃ r g, Agreed c x r g ∧ x ∈ S.guards g ∧ S.vol g = i := by
  simp [Bound, Agreed, and_assoc]

theorem Inv.agreed_apart (h : Inv S c H) {x : Ag} {r r' : Att Ag} {g g' : A} (ha : Agreed c x r g)
    (hd : Due c x r' g') (hx : x ∈ S.voters g') : r' = r ∧ g' = g ∨ ¬ S.conflict g' g x := by
  obtain ⟨h1, h2⟩ := h.due_rec hd hx
  by_cases hr : r' = r
  · subst hr
    exact .inl ⟨rfl, h.atts_fun _ _ _ (h.due hd).1 (h.rec_att _ _ _ ha.2).1⟩
  · exact .inr (h.busy_apart _ _ _ _ _ h1 h2 ha.1 ha.2 hr)

/-- Of two attempts that `x` agreed to, with acts of one volition, one is the other. -/
theorem Inv.agreed_vol (wf : S.WF) (h : Inv S c H) {x : Ag} {r r' : Att Ag} {g g' : A} (ha : Agreed c x r g)
    (ha' : Agreed c x r' g') (hv : S.vol g = S.vol g') : r = r' := by
  by_contra hn
  exact h.busy_apart _ _ _ _ _ ha.1 ha.2 ha'.1 ha'.2 hn (wf.conflict_vol _ _ _ (h.rec_att _ _ _ ha.2).2.1 hv)

/-- What `g` and the act `g'` of a transaction that is due at `x` have to do with each other, if they do not
conflict there: they change different atoms, and `g'` changes the same before and after `g`. -/
theorem due_apart (wf : S.WF) (hΔ : S.HasDeliveries Δ) (h : Inv S c H) {x : Ag} {r' : Att Ag} {g g' : A}
    (hx : x ∈ S.voters g) (hd : Due c x r' g') (hn : x ∈ S.voters g' → ¬ S.conflict g' g x) (s : Set Atom) :
    (∀ a, (a ∈ S.add g' x s ∨ a ∈ S.del g' x s) → a ∉ S.del g x s) ∧
      (∀ a ∈ S.del g' x s, a ∉ S.add g x s) ∧
      S.add g' x ((s \ S.del g x s) ∪ S.add g x s) = S.add g' x s ∧
      S.del g' x ((s \ S.del g x s) ∪ S.add g x s) = S.del g' x s := by
  by_cases hv : x ∈ S.voters g'
  · have ap := wf.apart g g' x hx hv (hn hv) s s
    have hi : S.Indiff g' x s ((s \ S.del g x s) ∪ S.add g x s) := by
      intro a ha
      refine ⟨g, s, hx, fun hc => hn hv (wf.conflict_symm _ _ _ hc), ?_⟩
      simp only [Sys.changes, Set.mem_union, Set.mem_sdiff] at ha ⊢
      grind
    obtain ⟨-, -, h2, h3⟩ := wf.indiff g' x hv _ _ hi
    simp only [Sys.changes, Set.mem_union, not_or] at ap
    exact ⟨fun a ha => (ap a ha).2, fun a ha => (ap a (.inr ha)).1, h2.symm, h3.symm⟩
  · obtain ⟨h1, h2⟩ := due_recipient hΔ h hd hv
    refine ⟨fun a ha hd' => ?_, fun a ha => ?_, due_same hΔ h hd hv _ _, by rw [h1, h1]⟩
    · rw [h1] at ha
      exact hΔ.voter_del g x hx s a hd' (h2 _ (ha.resolve_right id))
    · rw [h1] at ha; exact absurd ha id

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
    exact wf.permanent _ _ _ _ hd ha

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
  · rintro ((⟨rfl, ⟨h1, h2⟩ | h⟩ | ⟨h, h'⟩) | ⟨z, ⟨rfl, ⟨h1, h2⟩ | h⟩ | ⟨h, h'⟩⟩) <;> grind
  · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩ | ⟨z, h⟩ | h)
    · by_cases hy : y = x
      · subst hy; exact .inl (.inl ⟨rfl, .inl ⟨h1, fun h => h2 ⟨rfl, h⟩⟩⟩)
      · exact .inl (.inr ⟨hy, h1⟩)
    · exact .inl (.inl ⟨rfl, .inr h⟩)
    · by_cases hz : z = x
      · subst hz; exact .inr ⟨z, .inl ⟨rfl, .inl ⟨h, hD _ _ _⟩⟩⟩
      · exact .inr ⟨z, .inr ⟨hz, h⟩⟩
    · exact .inr ⟨x, .inl ⟨rfl, .inr h⟩⟩

set_option maxHeartbeats 1000000 in
/-- The transitions by the rules on which `σ` does not depend. -/
theorem loc_quiet (wf : S.WF) (_h : Inv S c H) (h4 : Holds4 S c) {x : Ag} {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A}
    (hf : Fires S x (c x) l D N)
    (hl : match l with
      | .propose _ | .voteNo _ | .voteUnwilling _ | .wound _ | .drop _ | .dropGiveUp _ _ | .retract _ | .clear _ => True
      | _ => False) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x l) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  have key : (∀ a, .app a ∉ D ∧ .app a ∉ N) ∧ (∀ i, .willing i ∉ D ∧ .willing i ∉ N) ∧
      (∀ r g, .recd (.commit r g) ∉ D ∧ .recd (.commit r g) ∉ N) ∧
      (∀ r g y, .send (.commit r g) y ∉ D ∧ .send (.commit r g) y ∉ N) ∧
      (∀ r, .busy r ∉ D ∧ .busy r ∉ N) ∧
      (∀ r g, .recd (.att r g) ∉ N ∧ (.recd (.att r g) ∈ D → .busy r ∉ c x)) := by
    have w1 := wf.guards_voters; have w5 := fun g x => wf.conflict_refl (g := g) (x := x)
    cases hf <;> simp at hl <;> simp <;> (try simp only [Free] at *) <;> grind
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
  refine quiet (s := ⟨c, w⟩) (s' := ⟨Function.update c x ((c x \ D) ∪ N), w'⟩) h4 ?_ ?_ ?_ ?_
  · intro y a; dsimp only; simp only [mem_upd]; have := k1 a; by_cases y = x <;> grind
  · intro y a; dsimp only; simp only [mem_upd]; have := k2 a; by_cases y = x <;> grind
  · intro y r g; dsimp only; rw [due_upd fun r g y => (k4 r g y).1]
    simp [Due, k3 r g, k4 r g y]
  · intro y r g; dsimp only; simp only [Agreed, mem_upd]
    have := k5 r; have := k6 r g; by_cases y = x <;> grind

/-- Willing, by each of its implications, and the Willing that creates agents. -/
theorem willing_matches (wf : S.WF) (h4 : Holds4 S c) {l : PLabel Ag Vol A} {x : Ag} {g : A}
    {c' : PConf Ag Atom Vol A} (hl : InducedLabel S c l (.will x (S.vol g))) (hx : x ∈ S.guards g)
    (hp : Present S x (c x)) (ho : S.person x ∨ S.operated x)
    (ha : ∀ y a, .app a ∈ c' y ↔ .app a ∈ c y) (hd : ∀ y r g, Due c' y r g ↔ Due c y r g)
    (hg : ∀ y r g, Agreed c' y r g ↔ Agreed c y r g)
    (hw : ∀ y i, .willing i ∈ c' y ↔ .willing i ∈ c y ∨ y = x ∧ i = S.vol g) :
    Holds4 S c' ∧ Matches S ⟨c, w⟩ l ⟨c', w'⟩ := by
  have hc : ∀ y, sigmaConf S c' y = sigmaConf S c y := fun y => sigmaConf_congr (ha y) (hd y)
  constructor
  · intro y r g h1 h2 h3
    have := (hg y r g).1 ⟨h1, h2⟩
    rw [hc]
    exact h4 y r g this.1 this.2 (fun h => h3 ((hd _ _ _).2 h))
  · refine more (s := ⟨c, w⟩) (s' := ⟨c', w'⟩) hl hx (present_sigma wf hp ho) hc ?_ ?_
    · rintro z ⟨h1, h2⟩
      simp only [sigmaWills, Set.mem_ofPred_eq, bound_iff, hg, hd, hw] at h1 h2 ⊢
      exact ⟨h1.imp_left .inl, h2⟩
    · rintro z ⟨h1, h2⟩ hz
      simp only [sigmaWills, Set.mem_ofPred_eq, bound_iff, hg, hd, hw] at h1 h2 ⊢
      refine ⟨h1.imp_left fun h => h.resolve_right ?_, h2⟩
      rintro ⟨h3, h4⟩
      exact hz (Prod.ext h3 h4)

theorem loc_willing (wf : S.WF) (h4 : Holds4 S c) {x : Ag} {i : Vol} {D N : PLoc Ag Atom Vol A}
    (ho : S.person x ∨ S.operated x) (hf : Fires S x (c x) (.willing i) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x (.willing i)) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  have key : ∃ g, x ∈ S.guards g ∧ S.vol g = i ∧ Present S x (c x) ∧ D = ∅ ∧ N = {.willing i} := by
    cases hf <;> exact ⟨_, ‹_›, rfl, ‹_›, rfl, rfl⟩
  obtain ⟨g, hx, rfl, hp, rfl, rfl⟩ := key
  refine willing_matches wf h4 .willing hx hp ho ?_ ?_ ?_ ?_
  · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
  · intro y r g; simp only [due_upd (D := ∅) (by simp)]; simp [Due]
  · intro y r g; simp only [Agreed, mem_upd]; by_cases y = x <;> simp [*]
  · intro y j; simp only [mem_upd]; by_cases y = x <;> simp [*]

theorem loc_withdraw (h4 : Holds4 S c) {x : Ag} {i : Vol} {D N : PLoc Ag Atom Vol A}
    (hf : Fires S x (c x) (.withdraw i) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x (.withdraw i)) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  cases hf with
  | @withdraw g hx hw =>
  have ha : ∀ y a, .app a ∈ Function.update c x ((c x \ {.willing (S.vol g)}) ∪ ∅) y ↔
      .app a ∈ c y := by
    intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
  have hd : ∀ y r g', Due (Function.update c x ((c x \ {.willing (S.vol g)}) ∪ ∅)) y r g' ↔
      Due c y r g' := by
    intro y r g'; simp only [due_upd (D := {PAtom.willing (S.vol g)}) (by simp)]; simp [Due]
  have hg : ∀ y r g', Agreed (Function.update c x ((c x \ {.willing (S.vol g)}) ∪ ∅)) y r g' ↔
      Agreed c y r g' := by
    intro y r g'; simp only [Agreed, mem_upd]; by_cases y = x <;> simp [*]
  have hw : ∀ y j, .willing j ∈ Function.update c x ((c x \ {.willing (S.vol g)}) ∪ ∅) y ↔
      .willing j ∈ c y ∧ ¬ (y = x ∧ j = S.vol g) := by
    intro y r; simp only [mem_upd]; by_cases y = x <;> simp [*]
  have hc := fun y => sigmaConf_congr (S := S) (ha y) (hd y)
  constructor
  · intro y r g h1 h2 h3
    have := (hg y r g).1 ⟨h1, h2⟩
    rw [hc]
    exact h4 y r g this.1 this.2 (fun h => h3 ((hd _ _ _).2 h))
  · refine fewer (s := ⟨c, w⟩) (s' := ⟨_, w'⟩) .withdraw hc ?_ ?_
    · rintro z ⟨h1, h2⟩
      simp only [sigmaWills, Set.mem_ofPred_eq, bound_iff, hg, hd, hw] at h1 h2 ⊢
      exact ⟨h1.imp_left (·.1), h2⟩
    · rintro z ⟨h1, h2⟩ hz
      simp only [sigmaWills, Set.mem_ofPred_eq, bound_iff, hg, hd, hw] at h1 h2 ⊢
      exact ⟨h1.imp_left fun h => ⟨h, fun h' => hz (Prod.ext h'.1 h'.2)⟩, h2⟩

/-- Attempt, and Vote with the vote yes: `x` agrees to an attempt of `g`. -/
theorem agree_matches (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hl : ∀ y, S.isLocal (sigmaConf S c y))
    (h : Inv S c H) (h4 : Holds4 S c)
    {l : PLabel Ag Vol A} {x : Ag} {g : A} {r : Att Ag} {c' : PConf Ag Atom Vol A}
    (hx : x ∈ S.voters g) (hfr : Free S g x (c x)) (hcond : S.cond g x (c x).app)
    (hwi : x ∈ S.guards g → .willing (S.vol g) ∈ c x)
    (ha : ∀ y a, .app a ∈ c' y ↔ .app a ∈ c y) (hd : ∀ y r g, Due c' y r g ↔ Due c y r g)
    (hg : ∀ y r' g', Agreed c' y r' g' → Agreed c y r' g' ∨ y = x ∧ r' = r ∧ g' = g)
    (hg' : ∀ y r' g', Agreed c y r' g' → Agreed c' y r' g')
    (hw : ∀ y i, .willing i ∈ c' y ↔ .willing i ∈ c y) :
    Holds4 S c' ∧ Matches S ⟨c, w⟩ l ⟨c', w'⟩ := by
  have hc : ∀ y, sigmaConf S c' y = sigmaConf S c y := fun y => sigmaConf_congr (ha y) (hd y)
  constructor
  · intro y r g h1 h2 h3
    rw [hc]
    rcases hg y r g ⟨h1, h2⟩ with this | ⟨rfl, rfl, rfl⟩
    · exact h4 y r g this.1 this.2 (fun h => h3 ((hd _ _ _).2 h))
    · exact (sigma_indiff wf hΔ h hx fun r' g' hd hv =>
        hfr r' g' (h.due_rec hd hv).1 (h.due_rec hd hv).2).1 (hl y) hcond
  · left
    ext1
    · exact funext hc
    · ext z
      simp only [sigma, sigmaWills, Set.mem_ofPred_eq, bound_iff, hw, hd]
      refine and_congr_left fun _ => ⟨?_, ?_⟩
      · rintro (h1 | ⟨r', g', h1, h2, h3⟩)
        · exact .inl h1
        · rcases hg _ _ _ h1 with h1 | ⟨h5, rfl, rfl⟩
          · exact .inr ⟨r', g', h1, h2, h3⟩
          · rw [h5] at h2 ⊢; rw [← h3]; exact .inl (hwi h2)
      · rintro (h1 | ⟨r', g', h1, h2, h3⟩)
        · exact .inl h1
        · exact .inr ⟨r', g', hg' _ _ _ h1, h2, h3⟩

theorem loc_attempt (wf : S.WF) (hΔ : S.HasDeliveries Δ)
    (hl : ∀ y, S.isLocal (sigmaConf S c y)) (h : Inv S c H) (h4 : Holds4 S c) {x : Ag}
    {k : ℕ} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.attempt k) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x (.attempt k)) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  cases hf with
  | attempt hp hw hcond hfr hfi =>
  rename_i g a
  refine agree_matches wf hΔ hl h h4 (r := ⟨x, k, a + 1⟩) (h.prop_voter _ _ _ _ hp) hfr hcond hw
    ?_ ?_ ?_ ?_ ?_
  · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
  · intro y r g; simp only [due_upd (D := {PAtom.prop k a _}) (by simp)]; simp [Due]
  · intro y r g; simp only [Agreed, mem_upd]
    have new : .recd (.att ⟨x, k, a + 1⟩ g) ∉ c x := fun hh => by
      have := (h.atts_prop _ _ _ _ (h.rec_att _ _ _ hh).1 hp).1
      simp only at this
      omega
    by_cases hy : y = x
    · subst hy
      have k := h.busy_rec y ⟨y, k, a + 1⟩
      grind
    · simp [hy]
  · intro y r g; simp only [Agreed, mem_upd]; by_cases y = x <;> simp +contextual [*]
  · intro y j; simp only [mem_upd]; by_cases y = x <;> simp [*]

theorem loc_voteYes (wf : S.WF) (hΔ : S.HasDeliveries Δ)
    (hl : ∀ y, S.isLocal (sigmaConf S c y)) (h : Inv S c H) (h4 : Holds4 S c) {x : Ag}
    {r : Att Ag} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteYes r) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x (.voteYes r)) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  cases hf with
  | voteYes hx hne hatt hw hcond hfr hfi =>
  rename_i g
  refine agree_matches wf hΔ hl h h4 (r := r) hx hfr hcond hw ?_ ?_ ?_ ?_ ?_
  · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
  · intro y r g; simp only [due_upd (D := ∅) (by simp)]; simp [Due]
  · intro y r' g'; simp only [Agreed, mem_upd]
    have h2 := fun h' => h.atts_fun r g g' (h.rec_att _ _ _ hatt).1 h'
    have h3 := h.rec_att y r' g'
    by_cases y = x <;> simp [*] <;> grind
  · intro y r g; simp only [Agreed, mem_upd]; by_cases y = x <;> simp +contextual [*]
  · intro y j; simp only [mem_upd]; by_cases y = x <;> simp [*]

/-- Decide, the commit: the change of the value of `σ` is by Act, which takes the act. -/
theorem commit_matches (wf : S.WF) (hΔ : S.HasDeliveries Δ) (h : Inv S c H)
    (h2 : ∀ x i, .willing i ∈ c x → ∃ g, x ∈ S.guards g ∧ S.vol g = i) (h4 : Holds4 S c)
    (hso : ∀ y, S.Sound (sigmaConf S c y)) {x : Ag} {r : Att Ag} {g : A} {c' : PConf Ag Atom Vol A}
    (hx : r.by_ = x) (hatt : .recd (.att r g) ∈ c x) (hb : .busy r ∈ c x)
    (hyes : ∀ y ∈ S.voters g, y ≠ x → .recd (.yes r g y) ∈ c x)
    (ha : ∀ y a, .app a ∈ c' y ↔ .app a ∈ c y ∧ ¬ (y = x ∧ a ∈ S.del g x (c x).app) ∨
      y = x ∧ a ∈ S.add g x (c x).app)
    (hd : ∀ y r' g', Due c' y r' g' ↔ Due c y r' g' ∨ r' = r ∧ g' = g ∧ y ∈ S.parts g ∧ y ≠ x)
    (hg : ∀ y r' g', Agreed c' y r' g' ↔ Agreed c y r' g' ∧ ¬ (y = x ∧ r' = r))
    (hw : ∀ y i, .willing i ∈ c' y ↔ .willing i ∈ c y ∧ ¬ (y = x ∧ i = S.vol g)) :
    Holds4 S c' ∧ (∀ y, S.Sound (sigmaConf S c' y)) ∧ (S.Suffice → S.Reach (sigma S ⟨c, w⟩) →
      S.Step (sigma S ⟨c, w⟩) (.act g) (sigma S ⟨c', w'⟩)) := by
  obtain ⟨hats, hxv, hund⟩ := h.rec_att _ _ _ hatt
  obtain ⟨hnc, hna⟩ := hund hx.symm
  have nodue : ∀ y g', ¬ Due c y r g' := fun y g' hd' => hnc (h.due hd').2.1
  -- each voter agreed to `r`
  have hagr : ∀ y ∈ S.voters g, Agreed c y r g := by
    intro y hy
    by_cases hyx : y = x
    · rw [hyx]; exact ⟨hb, hatt⟩
    · obtain ⟨-, -, -, -, -, h7⟩ := h.yes_rec _ _ _ _ (hyes y hy hyx)
      have hby : .busy r ∈ c y := (h7.resolve_left hnc).resolve_left hna
      obtain ⟨g', hg', -⟩ := h.busy_rec _ _ hby
      rw [h.atts_fun _ _ _ hats (h.rec_att _ _ _ hg').1]
      exact ⟨hby, h.atts_fun _ _ _ hats (h.rec_att _ _ _ hg').1 ▸ hg'⟩
  -- the act of a transaction that is due at a voter of `g` does not conflict with `g` there
  have hrec : ∀ y ∈ S.voters g, ∀ r' g', Due c y r' g' → y ∈ S.voters g' → ¬ S.conflict g' g y := by
    intro y hy r' g' hd' hv
    refine (h.agreed_apart (hagr y hy) hd' hv).resolve_left ?_
    rintro ⟨rfl, rfl⟩
    exact nodue _ _ hd'
  have hwilled : ∀ q ∈ S.guards g, (q, S.vol g) ∈ sigmaWills S c := by
    intro q hq
    have hqv := wf.guards_voters g hq
    refine ⟨.inr (bound_iff.2 ⟨r, g, hagr q hqv, hq, rfl⟩), fun r' g' hd' hv => ?_⟩
    have hq' : q ∈ S.voters g' := wf.vol_voters _ _ hv ▸ hqv
    exact hrec q hqv r' g' hd' hq' (wf.conflict_vol _ _ _ hq' hv)
  have hat : ∀ m ∈ S.voters g, S.cond g m (sigmaConf S c m) := fun m hm =>
    h4 m r g (hagr m hm).1 (hagr m hm).2 (nodue _ _)
  have happ : ∀ y, sigmaConf S c' y = S.produce (sigmaConf S c) g y := by
    intro y
    have e0 : y ≠ x → (c' y).app = (c y).app := fun hyx => Set.ext fun a => by
      simp only [mem_app, ha]; simp [hyx]
    have e3 : y ∈ S.voters g → S.add g y (sigmaConf S c y) = S.add g y (c y).app ∧
        S.del g y (sigmaConf S c y) = S.del g y (c y).app :=
      fun hyv => (sigma_indiff wf hΔ h hyv (hrec y hyv)).2
    ext a
    unfold Sys.produce
    simp only [sigmaConf, mem_app, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, ha,
      hd]
    by_cases hyv : y ∈ S.voters g
    · obtain ⟨e1, e2⟩ := e3 hyv
      simp only [sigmaConf] at e1 e2
      rw [e1, e2]
      have k := fun r' g' (hd' : Due c y r' g') => due_apart wf hΔ h hyv hd' (hrec y hyv r' g' hd') (c y).app
      have k4 := wf.voters_parts g hyv
      clear e1 e2 e3
      by_cases hyx : y = x
      · have e4 : (c' y).app = ((c y).app \ S.del g y (c y).app) ∪ S.add g y (c y).app := Set.ext fun b => by
          subst hyx; simp [mem_app, ha]
        have k5 : ∀ r' g', Due c y r' g' → S.add g' y (c' y).app = S.add g' y (c y).app ∧
            S.del g' y (c' y).app = S.del g' y (c y).app := fun r' g' hd' => by
          rw [e4]; exact (k r' g' hd').2.2
        have k6 := fun r' g' hd' => (k r' g' hd').1 a
        have k7 := fun r' g' hd' => (k r' g' hd').2.1 a
        subst hyx; clear e0 e4 k; grind
      · have k6 := fun r' g' hd' => (k r' g' hd').1 a
        rw [e0 hyx]; clear k; grind
    · have hyx : y ≠ x := fun e => hyv (e ▸ hxv)
      by_cases hyp : y ∈ S.parts g
      · have k1 : ∀ s, a ∉ S.del g y s := fun s => by
          rw [hΔ.recipient_del g y s hyp hyv]; exact id
        have k5 := fun s => hΔ.recipient_same g y s (c y).app hyp hyv
        rw [k5 (_ ∪ _), e0 hyx]
        clear e3 k5
        grind
      · have k1 : ∀ s, a ∉ S.del g y s := fun s => by rw [wf.del_parts g y s hyp]; exact id
        have k2 : ∀ s, a ∉ S.add g y s := fun s => by rw [wf.add_parts g y s hyp]; exact id
        rw [e0 hyx]
        clear e3
        grind
  -- what the act produces at an agent that is no voter
  have hout : ∀ y ∉ S.voters g, S.produce (sigmaConf S c) g y = sigmaConf S c y ∪ S.add g y (sigmaConf S c y) ∧
      S.add g y (sigmaConf S c y) ⊆ Δ y := by
    intro y hyv
    by_cases hyp : y ∈ S.parts g
    · exact ⟨by simp [Sys.produce, hΔ.recipient_del g y _ hyp hyv], hΔ.recipient_add g y _ hyp hyv⟩
    · exact ⟨by simp [Sys.produce, wf.del_parts g y _ hyp], by rw [wf.add_parts g y _ hyp]; exact Set.empty_subset _⟩
  have hso' : ∀ y, S.Sound (S.produce (sigmaConf S c) g y) := by
    intro y
    by_cases hyv : y ∈ S.voters g
    · exact (hso y).put wf hyv (hat y hyv)
    · rw [(hout y hyv).1]
      exact (hso y).union hΔ wf (wf.add_finite _ _ _ (wf.local_finite _ (hso y).1)) (hout y hyv).2
  refine ⟨?_, fun y => by rw [happ]; exact hso' y, fun hsuf hr => ?_⟩
  · intro y r' g' h5 h6 h7
    obtain ⟨h8, h9⟩ := (hg _ _ _).1 ⟨h5, h6⟩
    have hy' : y ∈ S.voters g' := (h.rec_att _ _ _ h8.2).2.1
    have hnd : ¬ Due c y r' g' := fun hh => h7 ((hd _ _ _).2 (.inl hh))
    have hold := h4 y r' g' h8.1 h8.2 hnd
    rw [happ]
    by_cases hyv : y ∈ S.voters g
    · have hne : r ≠ r' := by
        rintro rfl
        have e2 := h.atts_fun _ _ _ (h.rec_att _ _ _ h8.2).1 hats
        subst e2
        exact h7 ((hd _ _ _).2 (.inr ⟨rfl, rfl, wf.voters_parts _ hyv, fun e => h9 ⟨e, rfl⟩⟩))
      have hnc := h.busy_apart _ _ _ _ _ (hagr y hyv).1 (hagr y hyv).2 h8.1 h8.2 hne
      refine (wf.indiff g' y hy' _ _ fun a ha' => ⟨g, sigmaConf S c y, hyv, hnc, ?_⟩).1.1 hold
      simp only [Sys.produce, Sys.changes, Set.mem_union, Set.mem_sdiff] at ha' ⊢
      grind
    have hl := (hso' y).1
    rw [(hout y hyv).1] at hl ⊢
    exact hΔ.keeps_union wf hy' hl (hout y hyv).2 hold
  · have : sigma S ⟨c', w'⟩ = ⟨S.produce (sigma S ⟨c, w⟩).conf g,
        {z ∈ (sigma S ⟨c, w⟩).wills | z.2 ≠ S.vol g}⟩ := by
      ext1
      · exact funext happ
      · ext ⟨y, j⟩
        simp only [sigma, sigmaWills, Set.mem_ofPred_eq, bound_iff, hw, hd, hg]
        constructor
        · rintro ⟨h5, h6⟩
          have hj : j ≠ S.vol g := by
            rintro rfl
            have hguard : ∃ g', y ∈ S.guards g' ∧ S.vol g' = S.vol g := by
              rcases h5 with ⟨h5, -⟩ | ⟨r', g', -, h7, h8⟩
              · exact h2 _ _ h5
              · exact ⟨g', h7, h8⟩
            obtain ⟨g', h7, h8⟩ := hguard
            have hyv := wf.guard_voter h8 h7
            by_cases hyx : y = x
            · subst hyx
              rcases h5 with ⟨-, h5⟩ | ⟨r', g'', ⟨h9, h10⟩, -, _⟩
              · exact h5 ⟨rfl, rfl⟩
              · exact h10 ⟨rfl, h.agreed_vol wf h9 ⟨hb, hatt⟩ ‹_›⟩
            · exact h6 r g (.inr ⟨rfl, rfl, wf.voters_parts _ hyv, hyx⟩) rfl
          refine ⟨⟨?_, fun r' g' hd' => h6 r' g' (.inl hd')⟩, hj⟩
          rcases h5 with ⟨h5, -⟩ | ⟨r', g', ⟨h5, -⟩, h7, h8⟩
          · exact .inl h5
          · exact .inr ⟨r', g', h5, h7, h8⟩
        · rintro ⟨⟨h5, h6⟩, hj⟩
          constructor
          · rcases h5 with h5 | ⟨r', g', h5, h7, h8⟩
            · exact .inl ⟨h5, fun e => hj e.2⟩
            · refine .inr ⟨r', g', ⟨h5, ?_⟩, h7, h8⟩
              rintro ⟨rfl, rfl⟩
              have e2 := h.atts_fun _ _ _ (h.rec_att _ _ _ h5.2).1 hats
              subst e2
              exact hj h8.symm
          · rintro r' g' (hd' | ⟨rfl, rfl, -⟩)
            · exact h6 _ _ hd'
            · exact fun e => hj e.symm
    rw [this]
    exact .act ⟨hsuf _ hr g hwilled hat, hwilled⟩

theorem loc_commit (wf : S.WF) (hΔ : S.HasDeliveries Δ) (h : Inv S c H)
    (h2 : ∀ x i, .willing i ∈ c x → ∃ g, x ∈ S.guards g ∧ S.vol g = i) (h4 : Holds4 S c)
    (hso : ∀ y, S.Sound (sigmaConf S c y)) {x : Ag} {r : Att Ag} {g : A} {D N : PLoc Ag Atom Vol A}
    (hf : Fires S x (c x) (.commit r g) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      (∀ y, S.Sound (sigmaConf S (Function.update c x ((c x \ D) ∪ N)) y)) ∧ (S.Suffice → S.Reach (sigma S ⟨c, w⟩) →
        S.Step (sigma S ⟨c, w⟩) (.act g) (sigma S ⟨Function.update c x ((c x \ D) ∪ N), w'⟩)) := by
  cases hf with
  | commit hx hatt hb hp hwi hyes hch =>
  refine commit_matches wf hΔ h h2 h4 hso hx hatt hb hyes ?_ ?_ ?_ ?_
  · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
  · intro y r' g'; rw [due_upd (by simp)]; simp [Due]; grind
  · intro y r' g'; simp only [Agreed, mem_upd]; by_cases y = x <;> simp [*]; grind
  · intro y i; simp only [mem_upd]; by_cases y = x <;> simp [*]

/-- Decide and Close, each with an abort: `x` ceases to agree to `r`. -/
theorem abort_matches (h4 : Holds4 S c) (h : Inv S c H) {l : PLabel Ag Vol A} {x : Ag} {r : Att Ag}
    {g : A} {c' : PConf Ag Atom Vol A} (hatt : .recd (.att r g) ∈ c x)
    (hl : InducedLabel S c l (.unwill x (S.vol g)) ∨ x ∉ S.guards g)
    (ha : ∀ y a, .app a ∈ c' y ↔ .app a ∈ c y) (hd : ∀ y r g, Due c' y r g ↔ Due c y r g)
    (hg : ∀ y r' g', Agreed c' y r' g' ↔ Agreed c y r' g' ∧ ¬ (y = x ∧ r' = r))
    (hw : ∀ y i, .willing i ∈ c' y ↔ .willing i ∈ c y) :
    Holds4 S c' ∧ Matches S ⟨c, w⟩ l ⟨c', w'⟩ := by
  have hc : ∀ y, sigmaConf S c' y = sigmaConf S c y := fun y => sigmaConf_congr (ha y) (hd y)
  constructor
  · intro y r g h1 h2 h3
    have := ((hg y r g).1 ⟨h1, h2⟩).1
    rw [hc]
    exact h4 y r g this.1 this.2 (fun h => h3 ((hd _ _ _).2 h))
  · rcases hl with hl | hng
    swap
    · left
      ext1
      · exact funext hc
      · ext ⟨y, j⟩
        simp only [sigma, sigmaWills, Set.mem_ofPred_eq, bound_iff, hg, hd, hw]
        refine and_congr_left fun _ => or_congr_right ⟨?_, ?_⟩
        · rintro ⟨r', g', ⟨h3, -⟩, h5⟩
          exact ⟨r', g', h3, h5⟩
        · rintro ⟨r', g', h3, h5, h6⟩
          refine ⟨r', g', ⟨h3, ?_⟩, h5, h6⟩
          rintro ⟨rfl, rfl⟩
          exact hng (h.atts_fun _ _ _ (h.rec_att _ _ _ h3.2).1 (h.rec_att _ _ _ hatt).1 ▸ h5)
    refine fewer (s := ⟨c, w⟩) (s' := ⟨c', w'⟩) hl hc ?_ ?_
    · rintro z ⟨h1, h2⟩
      simp only [sigmaWills, Set.mem_ofPred_eq, bound_iff, hg, hd, hw] at h1 h2 ⊢
      refine ⟨h1.imp_right ?_, h2⟩
      rintro ⟨r', g', ⟨h3, -⟩, h4⟩
      exact ⟨r', g', h3, h4⟩
    · rintro z ⟨h1, h2⟩ hz
      simp only [sigmaWills, Set.mem_ofPred_eq, bound_iff, hg, hd, hw] at h1 h2 ⊢
      refine ⟨h1.imp_right ?_, h2⟩
      rintro ⟨r', g', h3, h4, h5⟩
      refine ⟨r', g', ⟨h3, ?_⟩, h4, h5⟩
      rintro ⟨h6, rfl⟩
      have := h.atts_fun _ _ _ (h.rec_att _ _ _ h3.2).1 (h.rec_att _ _ _ hatt).1
      subst this
      exact hz (Prod.ext h6 h5.symm)

theorem loc_abort (h : Inv S c H) (h4 : Holds4 S c) {x : Ag} {r : Att Ag} {g : A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.abort r g) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x (.abort r g)) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  have key : (∀ a, .app a ∉ D ∧ .app a ∉ N) ∧ (∀ i, .willing i ∉ D ∧ .willing i ∉ N) ∧
      (∀ r g, .recd (.commit r g) ∉ D ∧ .recd (.commit r g) ∉ N) ∧
      (∀ r g y, .send (.commit r g) y ∉ D ∧ .send (.commit r g) y ∉ N) ∧
      (∀ r', (.busy r' ∈ D ↔ r' = r) ∧ .busy r' ∉ N) ∧
      (∀ r' g', .recd (.att r' g') ∉ N ∧ (.recd (.att r' g') ∈ D → r' = r)) ∧
      .recd (.att r g) ∈ c x := by
    cases hf <;> simp <;> grind
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key
  refine abort_matches h4 h k7 (.inl .abort) ?_ ?_ ?_ ?_
  · intro y a; simp only [mem_upd]; have := k1 a; by_cases y = x <;> grind
  · intro y r g; rw [due_upd fun r g y => (k4 r g y).1]; simp [Due, k3 r g, k4 r g y]
  · intro y r' g'; simp only [Agreed, mem_upd]
    have := k5 r'; have := k6 r' g'; by_cases y = x <;> grind
  · intro y a; simp only [mem_upd]; have := k2 a; by_cases y = x <;> grind

theorem loc_giveUp (h : Inv S c H) (h4 : Holds4 S c) {x : Ag} {r : Att Ag} {g : A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.giveUp r g) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x (.giveUp r g)) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  cases hf with
  | giveUp hx hg hatt hb hp hz hzx hy =>
  refine abort_matches h4 h hatt (.inr (by simp [hg])) ?_ ?_ ?_ ?_
  · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
  · intro y r' g'; rw [due_upd (by simp)]; simp [Due]
  · intro y r' g'; simp only [Agreed, mem_upd]; by_cases y = x <;> simp [*]; grind
  · intro y i; simp only [mem_upd]; by_cases y = x <;> simp [*]

theorem loc_closeAbort (h : Inv S c H) (h4 : Holds4 S c) {x : Ag} {r : Att Ag}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeAbort r) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x (.closeAbort r)) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  cases hf with
  | closeAbort hx hne hab hatt hyes hb =>
    refine abort_matches h4 h hatt (.inl (.close hatt)) ?_ ?_ ?_ ?_
    · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
    · intro y r' g'; rw [due_upd (by simp)]; simp [Due]
    · intro y r' g'; simp only [Agreed, mem_upd]; by_cases y = x <;> simp [*]; grind
    · intro y i; simp only [mem_upd]; by_cases y = x <;> simp [*]
  | closeAbortFree hne hab hatt hb =>
    refine quiet (s := ⟨c, w⟩) (s' := ⟨Function.update c x _, w'⟩) h4 ?_ ?_ ?_ ?_ <;> dsimp only
    · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
    · intro y i; simp only [mem_upd]; by_cases y = x <;> simp [*]
    · intro y r' g'; rw [due_upd (by simp)]; simp [Due]
    · intro y r' g'; simp only [Agreed, mem_upd]; by_cases y = x <;> simp [*]; grind
  | closeAbortVoted hne hab hv =>
    refine quiet (s := ⟨c, w⟩) (s' := ⟨Function.update c x _, w'⟩) h4 ?_ ?_ ?_ ?_ <;> dsimp only
    · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
    · intro y i; simp only [mem_upd]; by_cases y = x <;> simp [*]
    · intro y r' g'; rw [due_upd (by simp)]; simp [Due]
    · intro y r' g'; simp only [Agreed, mem_upd]; by_cases y = x <;> simp [*]

/-- Close, the commit: the literals of `H_x` move from the transactions due at `x` to its local
state. -/
theorem close_matches (wf : S.WF) (hΔ : S.HasDeliveries Δ) (h : Inv S c H)
    (h4 : Holds4 S c) {l : PLabel Ag Vol A} {x : Ag} {r : Att Ag} {g : A} {c' : PConf Ag Atom Vol A}
    (hdue : Due c x r g)
    (ha : ∀ y a, .app a ∈ c' y ↔ .app a ∈ c y ∧ ¬ (y = x ∧ a ∈ S.del g x (c x).app) ∨
      y = x ∧ a ∈ S.add g x (c x).app)
    (hd : ∀ y r' g', Due c' y r' g' ↔ Due c y r' g' ∧ ¬ (y = x ∧ r' = r ∧ g' = g))
    (hg : ∀ y r' g', Agreed c' y r' g' ↔ Agreed c y r' g' ∧ ¬ (y = x ∧ r' = r))
    (hw : ∀ y i, .willing i ∈ c' y ↔ .willing i ∈ c y ∧ ¬ (y = x ∧ i = S.vol g)) :
    Holds4 S c' ∧ Matches S ⟨c, w⟩ l ⟨c', w'⟩ := by
  obtain ⟨hats, hcom, hxp, hne, hbv⟩ := h.due hdue
  -- the acts of two transactions that are due at `x` do not conflict there, if `x` is a voter of both
  have huniq : ∀ r' g', Due c x r' g' → ¬ (r' = r ∧ g' = g) → x ∈ S.voters g → x ∈ S.voters g' →
      ¬ S.conflict g' g x := fun r' g' hd' hn hv hv' =>
    (h.agreed_apart (h.due_rec hdue hv) hd' hv').resolve_left hn
  have hc : ∀ y, sigmaConf S c' y = sigmaConf S c y := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      ext a
      simp only [sigmaConf, mem_app, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, ha, hd]
      by_cases hyv : y ∈ S.voters g
      · have k := fun r' g' (hd' : Due c y r' g') hn =>
          due_apart wf hΔ h hyv hd' (huniq r' g' hd' hn hyv) (c y).app
        have e4 : (c' y).app = ((c y).app \ S.del g y (c y).app) ∪ S.add g y (c y).app := Set.ext fun b => by
          simp [mem_app, ha]
        have k5 : ∀ r' g', Due c y r' g' → ¬ (r' = r ∧ g' = g) → S.add g' y (c' y).app = S.add g' y (c y).app ∧
            S.del g' y (c' y).app = S.del g' y (c y).app := fun r' g' hd' hn => by
          rw [e4]; exact (k r' g' hd' hn).2.2
        have k7 := fun r' g' hd' hn => (k r' g' hd' hn).2.1 a
        clear e4 k huniq
        grind
      · have k1 : ∀ s, a ∉ S.del g y s := fun s => by
          rw [hΔ.recipient_del g y s hxp hyv]; exact id
        have k2 : ∀ s, a ∈ S.add g y s → a ∈ Δ y := fun s h => hΔ.recipient_add g y s hxp hyv h
        have k3 : ∀ r' g' s, Due c y r' g' → a ∈ S.del g' y s → a ∉ Δ y := fun r' g' s hd' ha' => by
          by_cases hv : y ∈ S.voters g'
          · exact hΔ.voter_del g' y hv s a ha'
          · rw [(due_recipient hΔ h hd' hv).1] at ha'; exact absurd ha' id
        have e4 : (c' y).app = (c y).app ∪ S.add g y (c y).app := Set.ext fun b => by
          simp only [mem_app, ha, Set.mem_union]
          have : b ∉ S.del g y (c y).app := by
            rw [hΔ.recipient_del g y _ hxp hyv]; exact id
          simp [this, mem_app]
        have k5 : ∀ r' g', Due c y r' g' → S.add g' y (c' y).app = S.add g' y (c y).app ∧
            S.del g' y (c' y).app = S.del g' y (c y).app := fun r' g' hd' => by
          by_cases hv : y ∈ S.voters g'
          · rw [e4]; exact hΔ.voter_same g' y hv _ _ (hΔ.recipient_add g y _ hxp hyv)
          · exact ⟨due_same hΔ h hd' hv _ _, by
              rw [(due_recipient hΔ h hd' hv).1, (due_recipient hΔ h hd' hv).1]⟩
        clear e4
        grind
    · exact sigmaConf_congr (fun a => by simp [ha, hyx]) (fun r' g' => by simp [hd, hyx])
  constructor
  · intro y r' g' h5 h6 h7
    obtain ⟨h8, h9⟩ := (hg _ _ _).1 ⟨h5, h6⟩
    rw [hc]
    refine h4 y r' g' h8.1 h8.2 fun hd' => ?_
    have h10 := mt (hd _ _ _).2 h7
    simp only [hd', true_and, not_not] at h10
    exact h9 ⟨h10.1, h10.2.1⟩
  · left
    ext1
    · exact funext hc
    · ext ⟨y, j⟩
      simp only [sigma, sigmaWills, Set.mem_ofPred_eq, bound_iff, hw, hd, hg]
      constructor
      · rintro ⟨h5, h6⟩
        have h7 : ¬ (y = x ∧ S.vol g = j) := by
          rintro ⟨rfl, rfl⟩
          rcases h5 with ⟨-, h5⟩ | ⟨r', g', ⟨h7, h8⟩, h9, h10⟩
          · exact h5 ⟨rfl, rfl⟩
          · exact h8 ⟨rfl, h.agreed_vol wf h7 (h.due_rec hdue (wf.guard_voter h10 h9)) h10⟩
        refine ⟨h5.imp (·.1) fun ⟨r', g', h7, h8⟩ => ⟨r', g', h7.1, h8⟩, fun r' g' hd' hj => ?_⟩
        by_cases h8 : y = x ∧ r' = r ∧ g' = g
        · exact h7 ⟨h8.1, h8.2.2 ▸ hj⟩
        · exact h6 r' g' ⟨hd', h8⟩ hj
      · rintro ⟨h5, h6⟩
        refine ⟨?_, fun r' g' hd' => h6 r' g' hd'.1⟩
        rcases h5 with h5 | ⟨r', g', h7, h8, h9⟩
        · refine .inl ⟨h5, ?_⟩
          rintro ⟨rfl, rfl⟩
          exact h6 _ _ hdue rfl
        · refine .inr ⟨r', g', ⟨h7, ?_⟩, h8, h9⟩
          rintro ⟨rfl, rfl⟩
          have e := h.atts_fun _ _ _ (h.rec_att _ _ _ h7.2).1 hats
          subst e
          exact h6 _ _ hdue h9

theorem loc_closeCommit (wf : S.WF) (hΔ : S.HasDeliveries Δ) (h : Inv S c H)
    (h2 : ∀ x i, .willing i ∈ c x → ∃ g, x ∈ S.guards g ∧ S.vol g = i) (h4 : Holds4 S c) {x : Ag}
    {r : Att Ag} {g : A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeCommit r g) D N) :
    Holds4 S (Function.update c x ((c x \ D) ∪ N)) ∧
      Matches S ⟨c, w⟩ (.loc x (.closeCommit r g)) ⟨Function.update c x ((c x \ D) ∪ N), w'⟩ := by
  cases hf with
  | closeVoter hx hne hcm hatt hyes hb hch =>
    have hns := (h.commit_rec _ _ _ hcm).2.2.2.2.2
    refine close_matches wf hΔ h h4 (.inl hcm) ?_ ?_ ?_ ?_
    · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
    · intro y r' g'; rw [due_upd (by simp)]; simp [Due]; grind
    · intro y r' g'; simp only [Agreed, mem_upd]; by_cases y = x <;> simp [*]; grind
    · intro y i; simp only [mem_upd]; by_cases y = x <;> simp [*]
  | closeRecipient hx hnv hcm =>
    obtain ⟨hats, -, -, -, -, hns⟩ := h.commit_rec _ _ _ hcm
    have k1 : ∀ g', ¬ Agreed c x r g' := fun g' ha' => by
      have h5 := h.rec_att _ _ _ ha'.2
      exact hnv (h.atts_fun _ _ _ hats h5.1 ▸ h5.2.1)
    have k2 : .willing (S.vol g) ∉ c x := fun hh => by
      obtain ⟨g', h5, h6⟩ := h2 _ _ hh
      exact hnv (wf.guard_voter h6 h5)
    refine close_matches wf hΔ h h4 (.inl hcm) ?_ ?_ ?_ ?_
    · intro y a; simp only [mem_upd]; by_cases y = x <;> simp [*]
    · intro y r' g'; rw [due_upd (by simp)]; simp [Due]; grind
    · intro y r' g'
      have : y = x → r' = r → ¬ Agreed c y r' g' := by rintro rfl rfl; exact k1 _
      simp only [Agreed, mem_upd] at this ⊢; by_cases y = x <;> simp [*]; grind
    · intro y i
      have : y = x → i = S.vol g → .willing i ∉ c y := by rintro rfl rfl; exact k2
      simp only [mem_upd]; by_cases y = x <;> simp [*]; grind

/-- Communicate keeps a transaction due at its recipient. -/
theorem communicate_quiet (h4 : Holds4 S c) {x y : Ag} (hxy : x ≠ y) {μ : Msg Ag A}
    (hs : .send μ y ∈ c x) (hr : ∀ r g, .recd (.att r g) = (.recd μ : PAtom Ag Atom Vol A) →
      .busy r ∈ c y → .recd (.att r g) ∈ c y) :
    Holds4 S (Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y))) ∧
      Matches S ⟨c, w⟩ (.communicate x μ y)
        ⟨Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)), w'⟩ := by
  refine quiet (s := ⟨c, w⟩) (s' := ⟨Function.update _ _ _, w'⟩) h4 ?_ ?_ ?_ ?_ <;> dsimp only
  · intro z a; rw [mem_comm hxy]; grind
  · intro z a; rw [mem_comm hxy]; grind
  · intro z r g; simp only [Due, mem_comm hxy]
    constructor
    · rintro (h | ⟨z', h⟩) <;> grind
    · rintro (h | ⟨z', h⟩)
      · by_cases z = y <;> by_cases z = x <;> grind
      · by_cases h5 : (.send (.commit r g) z : PAtom Ag Atom Vol A) = .send μ y
        · simp only [PAtom.send.injEq] at h5; obtain ⟨rfl, rfl⟩ := h5
          left; simp
        · right; refine ⟨z', ?_⟩
          by_cases z' = y <;> by_cases z' = x <;> grind
  · intro z r g; simp only [Agreed, mem_comm hxy]
    have := hr r g
    by_cases z = y <;> by_cases z = x <;> grind

end Steps

/-! ## Proposition (Safety) -/

section Safety
variable [LinearOrder Ag]

theorem Inv2.step {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h : Inv2 S s)
    (hs : PStep S s l s') : Inv2 S s' := by
  obtain ⟨h1, h2⟩ := h
  have sub : ∀ (w : Set (Ag × PVol Ag Vol A)) (q : Ag × PVol Ag Vol A → Prop),
      (∀ z ∈ w, S.person z.1 ∨ S.operated z.1) → ∀ z ∈ {z ∈ w | q z}, S.person z.1 ∨ S.operated z.1 :=
    fun w q h z hz => h z hz.1
  cases hs with
  | will _ hp _ =>
    refine ⟨h1, ?_⟩
    rintro z (rfl | hz)
    · exact hp.imp_right (·.1)
    · exact h2 z hz
  | unwill _ => exact ⟨h1, fun z hz => h2 z hz.1⟩
  | join _ _ =>
    refine ⟨fun y i hi => h1 y i ?_, sub _ _ h2⟩
    simp only [Function.update_apply] at hi; split at hi <;> simp_all
  | meet =>
    refine ⟨fun y i hi => h1 y i ?_, sub _ _ h2⟩
    simp only [Function.update_apply] at hi; split at hi <;> simp_all
  | create _ hx =>
    refine ⟨fun y i hi => ?_, sub _ _ h2⟩
    simp at hi
    rcases hi with hi | ⟨rfl, rfl⟩
    · exact h1 y i hi
    · exact ⟨_, hx, rfl⟩
  | communicate hxy =>
    refine ⟨fun y i hi => h1 y i ?_, h2⟩
    simp only [mem_comm hxy] at hi; grind
  | @loc c w x l D N _ hf =>
    refine ⟨fun y i hi => ?_, sub _ _ h2⟩
    simp only [mem_upd] at hi
    rcases hi with ⟨rfl, ⟨hi, -⟩ | hi⟩ | ⟨-, hi⟩
    · exact h1 y i hi
    · cases hf <;> simp at hi <;> subst hi <;> exact ⟨_, ‹_›, rfl⟩
    · exact h1 y i hi

/-- What holds in each state of a run of `𝒢^P`. -/
structure Good (S : Sys Ag Atom Vol A) (s : PState Ag Atom Vol A) : Prop where
  inv : ∃ H, Inv S s.conf H
  inv2 : Inv2 S s
  holds4 : Holds4 S s.conf
  sound : ∀ y, S.Sound (sigmaConf S s.conf y)

/-- "each transition keeps the value of `σ` or changes it by a transition of `𝒢` over `P`, with
its label."  A transition by Decide with the commit is a transition by Act, if the voters suffice. -/
theorem Good.step (wf : S.WF) (hΔ : S.HasDeliveries Δ)
    {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h : Good S s) (hs : PStep S s l s') :
    Good S s' ∧ (S.Suffice → S.Reach (sigma S s) → Matches S s l s' ∧
      ∀ x r g, l = .loc x (.commit r g) → S.Step (sigma S s) (.act g) (sigma S s')) := by
  obtain ⟨⟨H, hi⟩, hi2, h4, hr⟩ := h
  suffices hh : Holds4 S s'.conf ∧ (∀ y, S.Sound (sigmaConf S s'.conf y)) ∧
      (S.Suffice → S.Reach (sigma S s) → Matches S s l s' ∧
        ∀ x r g, l = .loc x (.commit r g) → S.Step (sigma S s) (.act g) (sigma S s')) from
    ⟨⟨hi.step wf hs, hi2.step hs, hh.1, hh.2.1⟩, hh.2.2⟩
  have other : ∀ {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A}, (∀ y, S.Sound (sigmaConf S s.conf y)) →
      (∀ x r g, l ≠ .loc x (.commit r g)) → Holds4 S s'.conf ∧ Matches S s l s' →
      Holds4 S s'.conf ∧ (∀ y, S.Sound (sigmaConf S s'.conf y)) ∧ (S.Suffice → S.Reach (sigma S s) → Matches S s l s' ∧
        ∀ x r g, l = .loc x (.commit r g) → S.Step (sigma S s) (.act g) (sigma S s')) := by
    intro s s' l hr hn h
    refine ⟨h.1, ?_, fun _ _ => ⟨h.2, fun x r g e => absurd e (hn x r g)⟩⟩
    have e : (sigma S s').conf = (sigma S s).conf := by
      rcases h.2 with e | ⟨l', h5, h6⟩
      · rw [e]
      · have k : ∀ {a b} {l' : SLabel Ag Vol A}, S.Step a l' b → (∀ g, l' ≠ .act g) → b.conf = a.conf := by
          intro a b l' h7 h8
          cases h7 with
          | act => exact absurd rfl (h8 _)
          | _ => rfl
        refine k h6 fun g e => ?_
        subst e
        cases h5
        exact hn _ _ _ rfl
    exact fun y => by have := congrFun e y; simp only [sigma] at this; rw [this]; exact hr y
  replace other := fun {s'} {l} => other (s := s) (s' := s') (l := l) hr
  cases hs with
  | will => exact other (by simp) ⟨h4, .inl rfl⟩
  | unwill => exact other (by simp) ⟨h4, .inl rfl⟩
  | @join c w x =>
    refine other (by simp) (quiet (s := ⟨c, w⟩) (s' := ⟨Function.update c x _, _⟩) h4 ?_ ?_ ?_ ?_) <;>
      dsimp only <;> intros <;> simp only [Due, Agreed, Function.update_apply] <;> grind
  | @meet c w x y =>
    refine other (by simp) (quiet (s := ⟨c, w⟩) (s' := ⟨Function.update c x _, _⟩) h4 ?_ ?_ ?_ ?_) <;>
      dsimp only <;> intros <;> simp only [Due, Agreed, Function.update_apply] <;> grind
  | @create c w g x hx hxg hne hk hp hj hnc hz hw =>
    subst hx
    refine other (by simp) (willing_matches wf h4 .create hxg hp (hi2.wills_ok _ hw) ?_ ?_ ?_ ?_)
    · intro y a; simp
    · intro y r g; simp [Due]
    · intro y r g; simp [Agreed]
    · intro y i; simp
  | @communicate c w x μ y hxy hj hj' hm =>
    refine other (by simp) (communicate_quiet h4 hxy hm ?_)
    rintro r g hμ hb
    simp only [PAtom.recd.injEq] at hμ
    subst hμ
    obtain ⟨g', h5, -⟩ := hi.busy_rec _ _ hb
    exact hi.atts_fun _ _ _ (hi.rec_att _ _ _ h5).1 (hi.send_att _ _ _ _ hm).1 ▸ h5
  | @loc c w x l D N hj hf hv =>
    cases l
    case willing i =>
      exact other (by simp) (loc_willing wf h4 (hi2.wills_ok (x, .willing x i) (hv _ rfl)) hf)
    case withdraw => exact other (by simp) (loc_withdraw h4 hf)
    case attempt => exact other (by simp) (loc_attempt wf hΔ (fun y => (hr y).1) hi h4 hf)
    case voteYes => exact other (by simp) (loc_voteYes wf hΔ (fun y => (hr y).1) hi h4 hf)
    case abort => exact other (by simp) (loc_abort hi h4 hf)
    case giveUp => exact other (by simp) (loc_giveUp hi h4 hf)
    case closeAbort => exact other (by simp) (loc_closeAbort hi h4 hf)
    case closeCommit => exact other (by simp) (loc_closeCommit wf hΔ hi hi2.willing_guard h4 hf)
    case commit r g =>
      obtain ⟨h5, h6, h7⟩ := loc_commit (w := w) (w' := _) wf hΔ hi hi2.willing_guard h4 hr hf
      refine ⟨h5, h6, fun h8 h9 => ⟨.inr ⟨_, .commit, h7 h8 h9⟩, ?_⟩⟩
      intro x' r' g' e
      simp only [PLabel.loc.injEq, Rule.commit.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      exact h7 h8 h9
    all_goals exact other (by simp) (loc_quiet wf hi h4 hf trivial)

theorem sigma_initial : sigma S (.initial : PState Ag Atom Vol A) = .initial := by
  ext1
  · funext x; ext a; simp [sigma, sigmaConf, PState.initial, SState.initial, PLoc.app, Due]
  · ext z; simp [sigma, sigmaWills, PState.initial, SState.initial, Bound]

theorem Good.initial (wf : S.WF) : Good S (.initial : PState Ag Atom Vol A) := by
  have e := sigma_initial (S := S)
  refine ⟨⟨_, Inv.initial⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [PState.initial]
  · simp [PState.initial]
  · intro x r g h; simp [PState.initial] at h
  · intro y
    have := congrFun (congrArg SState.conf e) y
    simp only [sigma, SState.initial] at this
    rw [this]
    exact ⟨wf.local_reach _ .init y, fun _ a h => absurd h id⟩

/-- The state of each run of `𝒢^P` has these.  Of the voters they assume no more than their deliveries. -/
theorem PReach.good (wf : S.WF) (hΔ : S.HasDeliveries Δ) {s : PState Ag Atom Vol A} (h : PReach S s) : Good S s := by
  induction h with
  | init => exact Good.initial wf
  | step _ hs ih => exact (ih.step wf hΔ hs).1

/-- The value of `σ` in each state of a run of `𝒢^P` is a state of a run of `𝒢`, if the voters suffice. -/
theorem PReach.sigma_reach (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hsuf : S.Suffice)
    {s : PState Ag Atom Vol A} (h : PReach S s) : S.Reach (sigma S s) := by
  induction h with
  | init => rw [sigma_initial]; exact .init
  | step h hs ih =>
    rcases (((h.good wf hΔ).step wf hΔ hs).2 hsuf ih).1 with e | ⟨l', -, h5⟩
    · rw [e]; exact ih
    · exact .step ih h5

/-- Proposition (Safety), of each transition: from each state of a run of `𝒢^P`, each transition
keeps the value of `σ` or changes it by a transition of `𝒢` over `P`, with its label. -/
theorem safety (wf : S.WF) (hΔ : S.HasDeliveries Δ) (hsuf : S.Suffice)
    {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h : PReach S s) (hs : PStep S s l s') :
    S.Reach (sigma S s) ∧ Matches S s l s' ∧
      ∀ x r g, l = .loc x (.commit r g) → S.Step (sigma S s) (.act g) (sigma S s') :=
  have hg := h.sigma_reach wf hΔ hsuf
  ⟨hg, ((h.good wf hΔ).step wf hΔ hs).2 hsuf hg⟩

/-- Lemma (Invariants), item 3, the first sentence: "The set `c′_x` is a local state."
Difference: none. -/
theorem sigma_local (wf : S.WF) (hΔ : S.HasDeliveries Δ) {s : PState Ag Atom Vol A} (h : PReach S s) (x : Ag) :
    S.isLocal (sigmaConf S s.conf x) :=
  ((h.good wf hΔ).sound x).1

/-- Lemma (Invariants), item 4, the second sentence: "If also the transaction of `e` is not due at `x`, then the act is
ready at `x` in `c′_x`."
Difference: none. -/
theorem agreed_ready_sigma (wf : S.WF) (hΔ : S.HasDeliveries Δ) {s : PState Ag Atom Vol A} (h : PReach S s) {x : Ag}
    {r : Att Ag} {g : A} (h1 : .busy r ∈ s.conf x) (h2 : .recd (.att r g) ∈ s.conf x) (h3 : ¬ Due s.conf x r g) :
    S.cond g x (sigmaConf S s.conf x) :=
  (h.good wf hΔ).holds4 x r g h1 h2 h3

section Due
variable {c : PConf Ag Atom Vol A} {H : Hist Ag A}

/-- What the transactions of a list, each due at `x`, produce there from the local state of `x`, one after the other. -/
theorem due_puts (wf : S.WF) (hΔ : S.HasDeliveries Δ) (h : Inv S c H) (x : Ag) {l : List (Att Ag × A)} (hn : l.Nodup)
    (hl : ∀ p ∈ l, Due c x p.1 p.2) : S.puts x (c x).app (l.map Prod.snd) =
      ((c x).app \ {a | ∃ p ∈ l, a ∈ S.del p.2 x (c x).app}) ∪ {a | ∃ p ∈ l, a ∈ S.add p.2 x (c x).app} := by
  induction l using List.reverseRecOn with
  | nil => ext a; simp
  | append_singleton l p ih =>
    have hn' := List.nodup_append.1 hn
    have hl' : ∀ q ∈ l, Due c x q.1 q.2 := fun q hq => hl q (List.mem_append_left _ hq)
    have hp := hl p (by simp)
    rw [List.map_append, List.map_singleton, Sys.puts_append, ih hn'.1 hl', Sys.puts_cons, Sys.puts_nil]
    -- the act of another transaction of the list, if `x` is a voter of both, does not conflict with that of `p`
    have ap : ∀ q ∈ l, x ∈ S.voters q.2 → x ∈ S.voters p.2 → ¬ S.conflict q.2 p.2 x := by
      intro q hq h1 h2
      obtain ⟨h3, h4⟩ := h.due_rec (hl' q hq) h1
      obtain ⟨h5, h6⟩ := h.due_rec hp h2
      refine h.busy_apart _ _ _ _ _ h3 h4 h5 h6 fun e => ?_
      exact hn'.2.2 q hq p (.head _) (Prod.ext e (h.atts_fun _ _ _ (h.due (hl' q hq)).1 (e ▸ (h.due hp).1)))
    set s := (c x).app
    have hq : ∀ q ∈ l, (∀ a ∈ S.add q.2 x s, a ∉ S.del p.2 x s) ∧ ∀ a ∈ S.del q.2 x s, a ∉ S.add p.2 x s := by
      intro q hq
      by_cases h1 : x ∈ S.voters q.2
      · by_cases h2 : x ∈ S.voters p.2
        · have := wf.apart p.2 q.2 x h2 h1 (ap q hq h1 h2) s s
          simp only [Sys.changes, Set.mem_union, not_or] at this
          exact ⟨fun a ha => (this a (.inl ha)).2, fun a ha => (this a (.inr ha)).1⟩
        · obtain ⟨h3, h4⟩ := due_recipient hΔ h hp h2
          exact ⟨fun a _ => by rw [h3]; exact id, fun a ha ha' => hΔ.voter_del _ x h1 s a ha (h4 s ha')⟩
      · obtain ⟨h3, h4⟩ := due_recipient hΔ h (hl' q hq) h1
        refine ⟨fun a ha hd => ?_, fun a ha => by rw [h3] at ha; exact absurd ha id⟩
        by_cases h2 : x ∈ S.voters p.2
        · exact hΔ.voter_del _ x h2 s a hd (h4 s ha)
        · rw [(due_recipient hΔ h hp h2).1] at hd; exact hd
    have same : S.add p.2 x ((s \ {a | ∃ q ∈ l, a ∈ S.del q.2 x s}) ∪ {a | ∃ q ∈ l, a ∈ S.add q.2 x s}) = S.add p.2 x s ∧
        S.del p.2 x ((s \ {a | ∃ q ∈ l, a ∈ S.del q.2 x s}) ∪ {a | ∃ q ∈ l, a ∈ S.add q.2 x s}) = S.del p.2 x s := by
      by_cases h2 : x ∈ S.voters p.2
      · -- with the deliveries of the transactions that `x` is a recipient of, and what the others change
        have e : (s \ {a | ∃ q ∈ l, a ∈ S.del q.2 x s}) ∪ {a | ∃ q ∈ l, a ∈ S.add q.2 x s} =
            ((s \ {a | ∃ q ∈ l, x ∈ S.voters q.2 ∧ a ∈ S.del q.2 x s}) ∪
              {a | ∃ q ∈ l, x ∈ S.voters q.2 ∧ a ∈ S.add q.2 x s}) ∪
              {a | ∃ q ∈ l, x ∉ S.voters q.2 ∧ a ∈ S.add q.2 x s} := by
          have k : ∀ q ∈ l, x ∉ S.voters q.2 → S.del q.2 x s = ∅ := fun q hq h1 =>
            (due_recipient hΔ h (hl' q hq) h1).1 s
          ext a
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨h1, h3⟩ | ⟨q, h1, h3⟩)
            · exact .inl (.inl ⟨h1, fun ⟨q, h4, _, h5⟩ => h3 ⟨q, h4, h5⟩⟩)
            · by_cases h4 : x ∈ S.voters q.2
              · exact .inl (.inr ⟨q, h1, h4, h3⟩)
              · exact .inr ⟨q, h1, h4, h3⟩
          · rintro ((⟨h1, h3⟩ | ⟨q, h1, h4, h3⟩) | ⟨q, h1, h4, h3⟩)
            · refine .inl ⟨h1, fun ⟨q, h4, h5⟩ => h3 ⟨q, h4, ?_, h5⟩⟩
              by_contra h6; rw [k q h4 h6] at h5; exact h5
            · exact .inr ⟨q, h1, h3⟩
            · exact .inr ⟨q, h1, h3⟩
        rw [e]
        obtain ⟨h3, h4⟩ := hΔ.voter_same p.2 x h2 ((s \ {a | ∃ q ∈ l, x ∈ S.voters q.2 ∧ a ∈ S.del q.2 x s}) ∪
          {a | ∃ q ∈ l, x ∈ S.voters q.2 ∧ a ∈ S.add q.2 x s}) {a | ∃ q ∈ l, x ∉ S.voters q.2 ∧ a ∈ S.add q.2 x s}
          (fun a ⟨q, h3, h4, h5⟩ => (due_recipient hΔ h (hl' q h3) h4).2 s h5)
        rw [h3, h4]
        obtain ⟨-, -, h5, h6⟩ := wf.indiff p.2 x h2 s ((s \ {a | ∃ q ∈ l, x ∈ S.voters q.2 ∧ a ∈ S.del q.2 x s}) ∪
          {a | ∃ q ∈ l, x ∈ S.voters q.2 ∧ a ∈ S.add q.2 x s}) fun a ha => by
            have : ∃ q ∈ l, x ∈ S.voters q.2 ∧ a ∈ S.changes q.2 x s := by
              by_contra hno
              refine ha ?_
              simp only [Sys.changes, Set.mem_union, not_exists, not_and, not_or] at hno
              simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
              constructor
              · exact fun h1 => .inl ⟨h1, fun ⟨q, h3, h4, h5⟩ => (hno q h3 h4).2 h5⟩
              · rintro (⟨h1, -⟩ | ⟨q, h3, h4, h5⟩)
                · exact h1
                · exact absurd h5 (hno q h3 h4).1
            obtain ⟨q, h3, h4, h5⟩ := this
            exact ⟨q.2, s, h4, ap q h3 h4 h2, h5⟩
        exact ⟨h5.symm, h6.symm⟩
      · obtain ⟨h3, -⟩ := due_recipient hΔ h hp h2
        exact ⟨due_same hΔ h hp h2 _ _, by rw [h3, h3]⟩
    ext a
    rw [Sys.put, same.1, same.2]
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨⟨h1, h2⟩ | ⟨q, h1, h2⟩, h3⟩ | h1)
      · refine .inl ⟨h1, ?_⟩
        rintro ⟨q, h4 | rfl, h5⟩
        · exact h2 ⟨q, h4, h5⟩
        · exact h3 h5
      · exact .inr ⟨q, .inl h1, h2⟩
      · exact .inr ⟨p, .inr rfl, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨q, h1 | rfl, h2⟩)
      · exact .inl ⟨.inl ⟨h1, fun ⟨q, h3, h4⟩ => h2 ⟨q, .inl h3, h4⟩⟩, fun h3 => h2 ⟨p, .inr rfl, h3⟩⟩
      · exact .inl ⟨.inr ⟨q, h1, h2⟩, (hq q h1).1 a h2⟩
      · exact .inr h2

end Due

/-- Lemma (Invariants), item 3, the second sentence: "The transactions due at `x` produce it from the local state of `x`
also one after the other, in each order."  The list `l` has them in any order; they are finitely many (`due_finite`).
Difference: none. -/
theorem sigma_puts (wf : S.WF) (hΔ : S.HasDeliveries Δ) {s : PState Ag Atom Vol A} (h : PReach S s) (x : Ag)
    {l : List (Att Ag × A)} (hn : l.Nodup) (hl : ∀ r g, (r, g) ∈ l ↔ Due s.conf x r g) :
    S.puts x (s.conf x).app (l.map Prod.snd) = sigmaConf S s.conf x := by
  obtain ⟨H, hi⟩ := (h.good wf hΔ).inv
  rw [due_puts wf hΔ hi x hn fun p hp => (hl _ _).1 hp]
  simp only [sigmaConf, Prod.exists, hl]

end Safety

end Grassroots.IVMAT
