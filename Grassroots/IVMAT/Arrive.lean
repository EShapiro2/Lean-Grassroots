/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): item 5
of Lemma (Invariants), and items (a) and (b) of the proof of Lemma (Termination).
Source: EShapiro2/IVMAT, commit 3547faa, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Runs

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- The agents that occur in the atoms of the contracts and in the volitions, with what W7 and W8 of
the Calculus have of them.
Difference: representation.  Decision 121. -/
structure Names (S : Sys Ag Atom Vol A) where
  occ : Atom → Set Ag
  names : Vol → Set Ag
  parts : ∀ g, S.parts g ⊆ names (S.vol g)
  add : ∀ g x s a, a ∈ S.add g x s → occ a ⊆ names (S.vol g)
  /-- "So an agent at which `B°_x` holds records each other agent of the act." -/
  other : ∀ g x s, x ∈ S.guards g → S.condOther g x s → ∀ z ∈ names (S.vol g), z ≠ x →
    z ∈ S.unnamed g x ∨ z ∈ S.created g ∨ ∃ a ∈ s, z ∈ occ a
  /-- "Its conditions name each other agent of `C`, by W7." -/
  init : ∀ g x s, S.guards g = ∅ → x ∈ S.initiators g → S.condInit g x s →
    ∀ z ∈ names (S.vol g), z ≠ x → ∃ a ∈ s, z ∈ occ a

variable {S : Sys Ag Atom Vol A}

/-- The agents that occur in a message, of those that the proof needs. -/
def Names.msg (M : Names S) : Msg Ag A → Set Ag
  | .att _ g => M.names (S.vol g)
  | .commit _ g => M.names (S.vol g)
  | .no _ g _ => M.names (S.vol g)
  | _ => ∅

/-- The agents that occur in an atom, of those that the proof needs. -/
def Names.agents (M : Names S) : PAtom Ag Atom Vol A → Set Ag
  | .app a => M.occ a
  | .willing i => M.names i
  | .met y => {y}
  | .started z => {z}
  | .prop _ _ g => M.names (S.vol g)
  | .heard _ g => M.names (S.vol g)
  | .recd μ => M.msg μ
  | .send μ y => M.msg μ ∪ {y}
  | _ => ∅

/-- Lemma (Invariants), item 5: "If `c_x` is not empty, then `x` has undertaken `𝒢^P`, and so has
each other agent that occurs in an atom of `c_x` or in a primitive atom that is true at `x`."  The
agents of a primitive atom that is true at `x` occur in an atom of `c_x`, by `Names.other` and
`Names.init`. -/
def AllJoined (M : Names S) (c : PConf Ag Atom Vol A) : Prop :=
  ∀ x b, b ∈ c x → .joined ∈ c x ∧ ∀ z ∈ M.agents b, .joined ∈ c z

section
variable [LinearOrder Ag] {M : Names S} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem fires_agents (wf : S.WF) (h : Inv S c H) (K : Msgs S c H) (J : AllJoined M c) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hx : .joined ∈ c x)
    (hf : Fires S x (c x) l D N) : .joined ∉ D ∧ ∀ b ∈ N, ∀ z ∈ M.agents b, .joined ∈ c z := by
  have pn : ∀ {g z}, z ∈ S.voters g → z ∈ M.names (S.vol g) := fun hz =>
    M.parts _ (wf.voters_parts _ hz)
  have attn : ∀ {r g}, .recd (.att r g) ∈ c x → ∀ z ∈ M.names (S.vol g), .joined ∈ c z :=
    fun hh z hz => (J _ _ hh).2 z hz
  have attb : ∀ {r g}, .recd (.att r g) ∈ c x → .joined ∈ c r.by_ :=
    fun hh => attn hh _ (pn (h.atts_voter _ _ (h.rec_att _ _ _ hh).1))
  have knows : ∀ {g}, x ∈ S.guards g → Knows S g x (c x) →
      (∀ z ∈ S.created g, .started z ∈ c x) → ∀ z ∈ M.names (S.vol g), .joined ∈ c z := by
    intro g hg hk hs z hz
    by_cases hzx : z = x
    · rw [hzx]; exact hx
    · rcases M.other g x _ hg hk.1 z hz hzx with h1 | h1 | ⟨a, h1, h2⟩
      · exact (J _ _ (hk.2 z h1)).2 z rfl
      · exact (J _ _ (hs z h1)).2 z rfl
      · exact (J _ _ h1).2 z h2
  cases hf with
  | willing h1 h2 h3 =>
    refine ⟨id, ?_⟩
    rintro b rfl z hz
    exact knows h1 h3 (by simp [h2]) z hz
  | willingAtt h1 h2 => refine ⟨id, ?_⟩; rintro b rfl z hz; exact attn h2 z hz
  | willingHeard h1 h2 => refine ⟨id, ?_⟩; rintro b rfl z hz; exact (J _ _ h2).2 z hz
  | willingAgain h1 h2 h3 h4 h5 => refine ⟨id, ?_⟩; rintro b rfl z hz; exact knows h1 h4 h5 z hz
  | withdraw => simp
  | @propose g k hp hc hw hi =>
    refine ⟨by simp, ?_⟩
    rintro b (rfl | rfl) z hz
    · by_cases hg : x ∈ S.guards g
      · rcases hw hg with h1 | ⟨r', g', -, h1, -, h2⟩
        · exact (J _ _ h1).2 z hz
        · exact attn h1 z (h2 ▸ hz)
      · have hp' := hp.resolve_left hg
        by_cases hzx : z = x
        · rw [hzx]; exact hx
        · rcases hi with hi | hi
          · obtain ⟨a, h1, h2⟩ := M.init g x _ hp'.1 hi.1 hi.2 z hz hzx
            exact (J _ _ h1).2 z h2
          · exact absurd (hp'.2 ▸ wf.proposer _ hp'.1) hi.1
    · exact absurd hz id
  | attempt hp =>
    refine ⟨by simp, ?_⟩
    have := (J _ _ hp).2
    rintro b ((rfl | rfl | rfl) | ⟨y, hy, -, rfl⟩) z hz
    · exact this z hz
    · exact absurd hz id
    · exact this z hz
    · rcases hz with hz | rfl
      · exact this z hz
      · exact this _ (pn hy)
  | voteYes _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b (rfl | rfl | rfl) z hz
    · exact absurd hz id
    · exact absurd hz id
    · rcases hz with hz | rfl
      · exact absurd hz id
      · exact attb h1
  | voteNo _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b (rfl | rfl | rfl | rfl) z hz
    · exact attn h1 z hz
    · exact absurd hz id
    · exact absurd hz id
    · rcases hz with hz | rfl
      · exact attn h1 z hz
      · exact attb h1
  | voteUnwilling _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b (rfl | rfl | rfl) z hz
    · exact absurd hz id
    · exact attn h1 z hz
    · rcases hz with hz | rfl
      · exact absurd hz id
      · exact attb h1
  | commit _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b (⟨a, ha, rfl⟩ | ⟨y, hy, -, rfl⟩) z hz
    · exact attn h1 z (M.add _ _ _ _ ha hz)
    · rcases hz with hz | rfl
      · exact attn h1 z hz
      · exact attn h1 _ (M.parts _ hy)
  | abortNo _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b (rfl | ⟨y, hy, -, rfl⟩) z hz
    · exact absurd hz id
    · rcases hz with hz | rfl
      · exact absurd hz id
      · exact attn h1 _ (pn hy)
  | abortUnwilling _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b (rfl | ⟨y, hy, -, rfl⟩) z hz
    · exact absurd hz id
    · rcases hz with hz | rfl
      · exact absurd hz id
      · exact attn h1 _ (pn hy)
  | abortWithdrawal _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b ⟨y, hy, -, rfl⟩ z hz
    rcases hz with hz | rfl
    · exact absurd hz id
    · exact attn h1 _ (pn hy)
  | abortWound _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b ⟨y, hy, -, rfl⟩ z hz
    rcases hz with hz | rfl
    · exact absurd hz id
    · exact attn h1 _ (pn hy)
  | giveUp _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b ⟨y, hy, -, rfl⟩ z hz
    rcases hz with hz | rfl
    · exact absurd hz id
    · exact attn h1 _ (pn hy)
  | dropGiveUp => simp
  | closeVoter _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b ⟨a, ha, rfl⟩ z hz
    exact (J _ _ h1).2 z (M.add _ _ _ _ ha hz)
  | closeRecipient _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b ⟨a, ha, rfl⟩ z hz
    exact (J _ _ h1).2 z (M.add _ _ _ _ ha hz)
  | closeAbort => simp
  | closeAbortFree => simp
  | closeAbortVoted => simp
  | wound h1 =>
    refine ⟨id, ?_⟩
    rintro b (rfl | ⟨-, rfl⟩) z hz
    · exact absurd hz id
    · rcases hz with hz | rfl
      · exact absurd hz id
      · obtain ⟨g, h2, -⟩ := h.busy_rec _ _ h1
        exact attb h2
  | dropUnwilling => simp
  | dropNo => refine ⟨by simp, ?_⟩; rintro b (rfl | rfl) z hz <;> exact absurd hz id
  | @retract g r _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b rfl z hz
    rcases hz with hz | rfl
    · exact absurd hz id
    · exact (J _ _ h1).2 _ (pn (h.atts_voter _ _ (K.no_rec _ _ _ _ h1).1))
  | retracted => simp
  | retractOwn => simp
  | retractDecline => simp
  | clear => simp

theorem AllJoined.step (wf : S.WF) {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A}
    (h : Inv S s.conf H) (K : Msgs S s.conf H) (J : AllJoined M s.conf) (hs : PStep S s l s') :
    AllJoined M s'.conf := by
  cases hs with
  | will => exact J
  | unwill => exact J
  | @join c w x =>
    have mono : ∀ z, .joined ∈ c z → .joined ∈ Function.update c x (insert .joined (c x)) z := by
      intro z hz; simp only [Function.update_apply]; split <;> simp_all
    intro y b hb
    simp only [Function.update_apply] at hb
    split at hb
    · subst_vars
      rcases hb with rfl | hb
      · exact ⟨by simp, fun z hz => absurd hz id⟩
      · exact ⟨by simp, fun z hz => mono _ ((J _ _ hb).2 z hz)⟩
    · exact ⟨mono _ (J _ _ hb).1, fun z hz => mono _ ((J _ _ hb).2 z hz)⟩
  | @meet c w x y _ _ _ hx hy =>
    have mono : ∀ z, .joined ∈ c z → .joined ∈ Function.update c x (insert (.met y) (c x)) z := by
      intro z hz; simp only [Function.update_apply]; split <;> simp_all
    intro z b hb
    simp only [Function.update_apply] at hb
    split at hb
    · subst_vars
      rcases hb with rfl | hb
      · exact ⟨mono _ hx, fun z hz => by rw [hz]; exact mono _ hy⟩
      · exact ⟨mono _ hx, fun z hz => mono _ ((J _ _ hb).2 z hz)⟩
    · exact ⟨mono _ (J _ _ hb).1, fun z hz => mono _ ((J _ _ hb).2 z hz)⟩
  | @create c w g x hx hxg hne hk hp hj hnc hz hw =>
    intro y b hb
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hb ⊢
    have all : ∀ z ∈ M.names (S.vol g), .joined ∈ c z ∨ z ∈ S.created g := by
      intro z hz
      by_cases hzx : z = x
      · rw [hzx]; exact .inl hj
      · rcases M.other g x _ hxg hk.1 z hz hzx with h1 | h1 | ⟨a, h1, h2⟩
        · exact .inl ((J _ _ (hk.2 z h1)).2 z rfl)
        · exact .inr h1
        · exact .inl ((J _ _ h1).2 z h2)
    rcases hb with (hb | ⟨rfl, rfl | ⟨z, hz', rfl⟩⟩) | ⟨h1, rfl | rfl⟩
    · exact ⟨.inl (.inl (J _ _ hb).1), fun z hz => .inl (.inl ((J _ _ hb).2 z hz))⟩
    · refine ⟨.inl (.inl hj), fun z hz => ?_⟩
      exact (all z hz).elim (fun h => .inl (.inl h)) fun h => .inr ⟨h, .inl trivial⟩
    · refine ⟨.inl (.inl hj), ?_⟩
      rintro z rfl
      exact .inr ⟨hz', .inl trivial⟩
    · exact ⟨.inr ⟨h1, .inl trivial⟩, fun z hz => absurd hz id⟩
    · exact ⟨.inr ⟨h1, .inl trivial⟩, fun z hz => absurd hz id⟩
  | @communicate c w x μ y hxy hx hy hm =>
    have mono : ∀ z, .joined ∈ c z → .joined ∈ Function.update (Function.update c x
        (c x \ {.send μ y})) y (insert (.recd μ) (c y)) z := by
      intro z hz; rw [mem_comm hxy]; grind
    intro z b hb
    rw [mem_comm hxy] at hb
    rcases hb with ⟨rfl, rfl | hb⟩ | ⟨rfl, hb, -⟩ | ⟨-, -, hb⟩
    · exact ⟨mono _ hy, fun z hz => mono _ ((J _ _ hm).2 z (.inl hz))⟩
    all_goals exact ⟨mono _ (J _ _ hb).1, fun z hz => mono _ ((J _ _ hb).2 z hz)⟩
  | @loc c w x l D N hx hf =>
    obtain ⟨h1, h2⟩ := fires_agents wf h K J hx hf
    have mono : ∀ z, .joined ∈ c z → .joined ∈ Function.update c x ((c x \ D) ∪ N) z := by
      intro z hz; rw [mem_upd]; grind
    intro z b hb
    rw [mem_upd] at hb
    rcases hb with ⟨rfl, ⟨hb, -⟩ | hb⟩ | ⟨-, hb⟩
    · exact ⟨mono _ hx, fun z hz => mono _ ((J _ _ hb).2 z hz)⟩
    · exact ⟨mono _ hx, fun z hz => mono _ (h2 b hb z hz)⟩
    · exact ⟨mono _ (J _ _ hb).1, fun z hz => mono _ ((J _ _ hb).2 z hz)⟩

theorem PRun.joined (wf : S.WF) (M : Names S) (r : PRun S) (n : ℕ) :
    AllJoined M (r.state n).conf := by
  induction n with
  | zero => rw [r.init]; intro x b hb; exact absurd hb id
  | succ n ih =>
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih
    | some l => exact ih.step wf (r.facts wf n).1 (r.facts wf n).2 (r.step n l hl)

/-! ## (a) Each message arrives -/

theorem send_not_removed {x : Ag} {l : Rule Ag Vol A} {s D N : PLoc Ag Atom Vol A}
    (hf : Fires S x s l D N) (μ : Msg Ag A) (y : Ag) : .send μ y ∉ D := by
  cases hf <;> simp

/-- An agent has no message to send to itself. -/
theorem PRun.send_ne (wf : S.WF) (r : PRun S) (n : ℕ) : ∀ x μ, .send μ x ∉ r.at n x := by
  induction n with
  | zero => intro x μ; rw [PRun.at, r.init]; exact id
  | succ n ih =>
    intro x μ hh
    rcases r.gained (ih x μ) hh id with ⟨_, _, _, h, _⟩ | ⟨l, D, N, -, hf, hN⟩
    · exact absurd h (by simp)
    · have K := (r.facts wf n).2
      cases hf <;> simp at hN <;> grind [K.no_rec]

/-- "(a) Each message that an agent that is not in `S` has to send to an agent that is not in `S`
arrives." -/
theorem PRun.NearCorrect.arrives (wf : S.WF) (M : Names S) {r : PRun S} {T : Set Ag}
    (hr : r.NearCorrect T) {n : ℕ} {x y : Ag} {μ : Msg Ag A} (h : .send μ y ∈ r.at n x)
    (hx : x ∉ T) (hy : y ∉ T) : ∃ m ≥ n, .recd μ ∈ r.at m y := by
  obtain ⟨m, hm, hP, l, hl, hc⟩ := hr.leads (.comm x μ y) (fun m => .send μ y ∈ r.at m x) h
    (by
      intro m hm hP hno
      by_contra hn
      rcases r.lost hP hn with ⟨μ', y', hl, he⟩ | ⟨l, D, N, -, hf, hD⟩
      · simp only [PAtom.send.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hno _ hl rfl
      · exact send_not_removed hf _ _ hD)
    (by
      intro m hm hP
      have hne : x ≠ y := by rintro rfl; exact r.send_ne wf m _ _ hP
      have J := r.joined wf M m _ _ hP
      refine ⟨.communicate x μ y, _, rfl, PStep.communicate (c := (r.state m).conf)
        (w := (r.state m).wills) hne J.1 (J.2 y (.inr rfl)) hP, ?_⟩
      · rintro z (rfl | rfl)
        · exact hx
        · exact hy)
  refine ⟨m + 1, by omega, ?_⟩
  cases l <;> simp [PLabel.cls] at hc
  case communicate =>
    obtain ⟨rfl, rfl, rfl⟩ := hc
    have hs := r.step m _ hl
    generalize r.state m = s at *
    generalize hs' : r.state (m + 1) = s' at *
    rw [PRun.at, hs']
    cases hs
    simp
  case loc x' l => cases l <;> simp [Rule.cls] at hc

/-! ## (b) An attempt that has its votes is decided, and then closed -/

/-- The literals of `B_x` that W2 and W3 require for `H_x` are of `B_x`, and hold with deliveries
added: the act changes no delivery at a voter.
Difference: representation.  Decision 121. -/
structure Heads (S : Sys Ag Atom Vol A) (Δ : Ag → Set Atom) : Prop where
  of_cond : ∀ g x s, S.cond g x s → S.condHead g x s
  keeps : ∀ g x, x ∈ S.voters g → ∀ s D, D ⊆ Δ x → S.condHead g x s → S.condHead g x (s ∪ D)

/-- What is there stays, or is removed by a transition. -/
theorem PRun.stays_or_lost (r : PRun S) {x : Ag} {b : PAtom Ag Atom Vol A} {m : ℕ}
    (h : b ∈ r.at m x) : ∀ m' ≥ m, b ∈ r.at m' x ∨
      ∃ j, m ≤ j ∧ j < m' ∧ b ∈ r.at j x ∧ b ∉ r.at (j + 1) x := by
  intro m' hm'
  induction m', hm' using Nat.le_induction with
  | base => exact .inl h
  | succ m' hm' ih =>
    rcases ih with ih | ⟨j, h1, h2, h3⟩
    · by_cases hb : b ∈ r.at (m' + 1) x
      · exact .inl hb
      · exact .inr ⟨m', hm', by omega, ih, hb⟩
    · exact .inr ⟨j, h1, by omega, h3⟩

theorem PRun.at_loc (r : PRun S) {n : ℕ} {x : Ag} {l : Rule Ag Vol A}
    (hl : r.label n = some (.loc x l)) : ∃ D N, Fires S x (r.at n x) l D N ∧
      (r.state (n + 1)).conf = Function.update (r.state n).conf x ((r.at n x \ D) ∪ N) ∧
      ∀ v, l.vol x = some v → (x, v) ∈ (r.state n).wills := by
  have hs := r.step n _ hl
  simp only [PRun.at]
  generalize r.state n = s at *
  generalize r.state (n + 1) = s' at *
  cases hs with
  | loc _ hf hv => exact ⟨_, _, hf, rfl, hv⟩

/-- An implication of one agent whose body holds may be taken. -/
theorem PRun.enabled_loc (r : PRun S) {T : Set Ag} {n : ℕ} {x : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hx : x ∉ T) (hj : .joined ∈ r.at n x)
    (hf : Fires S x (r.at n x) l D N) (hv : l.vol x = none) {κ : Cls Ag Vol A} (hκ : l.cls x = some κ := by rfl) :
    EnabledApart S T κ (r.state n) :=
  ⟨.loc x l, _, hκ, PStep.loc (c := (r.state n).conf) (w := (r.state n).wills) hj hf
    (by simp [hv]), by rintro z rfl; exact hx⟩

theorem PRun.heads (wf : S.WF) {Δ : Ag → Set Atom} (hΔ : S.HasDeliveries Δ) (hH : Heads S Δ)
    (r : PRun S) (n : ℕ) : ∀ x r₁ g, .busy r₁ ∈ r.at n x → .recd (.att r₁ g) ∈ r.at n x →
      S.condHead g x (r.at n x).app := by
  induction n with
  | zero => intro x r₁ g h; rw [PRun.at, r.init] at h; exact absurd h id
  | succ n ih =>
    intro x r₁ g hb hatt
    obtain ⟨h, K⟩ := r.facts wf n
    obtain ⟨h', K'⟩ := r.facts wf (n + 1)
    -- the attempt was in the record, unless this transition is its Attempt
    by_cases hb0 : .busy r₁ ∈ r.at n x
    · have hatt0 : .recd (.att r₁ g) ∈ r.at n x := by
        obtain ⟨g', h1, -⟩ := h.busy_rec _ _ hb0
        have e := h'.atts_fun _ _ _ ((r.hist_mono (Nat.le_succ n)).1 (h.rec_att _ _ _ h1).1)
          (h'.rec_att _ _ _ hatt).1
        exact e ▸ h1
      have h0 := ih x r₁ g hb0 hatt0
      by_cases happ : (r.at (n + 1) x).app = (r.at n x).app
      · rw [happ]; exact h0
      · -- a transaction that `x` is a recipient of is closed, or one of an act that does not conflict with `g`
        have : (∃ D, D ⊆ Δ x ∧ (r.at (n + 1) x).app = (r.at n x).app ∪ D) ∨ S.Indiff g x (r.at n x).app (r.at (n + 1) x).app := by
          have hex : ∃ a, ¬ (PAtom.app a ∈ r.at (n + 1) x ↔ PAtom.app a ∈ r.at n x) := by
            by_contra hno
            push Not at hno
            exact happ (Set.ext hno)
          have hloc : ∃ l D N, r.label n = some (.loc x l) ∧ Fires S x (r.at n x) l D N ∧
              ∃ a, PAtom.app a ∈ D ∨ PAtom.app a ∈ N := by
            obtain ⟨a, ha⟩ := hex
            by_cases h1 : PAtom.app a ∈ r.at n x
            · have h2 : PAtom.app a ∉ r.at (n + 1) x := fun h2 => ha ⟨fun _ => h1, fun _ => h2⟩
              rcases r.lost h1 h2 with ⟨_, _, _, h⟩ | ⟨l, D, N, h3, h4, h5⟩
              · exact absurd h (by simp)
              · exact ⟨l, D, N, h3, h4, a, .inl h5⟩
            · have h2 : PAtom.app a ∈ r.at (n + 1) x := by
                by_contra h2; exact ha ⟨fun h => absurd h h2, fun h => absurd h h1⟩
              rcases r.gained h1 h2 id with ⟨_, _, _, h, _⟩ | ⟨l, D, N, h3, h4, h5⟩
              · exact absurd h (by simp)
              · exact ⟨l, D, N, h3, h4, a, .inr h5⟩
          obtain ⟨l, -, -, h3, -, -⟩ := hloc
          obtain ⟨D, N, hf, he, -⟩ := r.at_loc h3
          have he' : r.at (n + 1) x = (r.at n x \ D) ∪ N := by simp [PRun.at, he]
          have hbD : PAtom.busy r₁ ∉ D ∨ PAtom.busy r₁ ∈ N := by
            rw [he'] at hb; rcases hb with hb | hb
            · exact .inl hb.2
            · exact .inr hb
          have uniq := fun r' g' => h.busy_apart x r' r₁ g' g
          have key : ((∀ a, PAtom.app a ∉ D) ∧ ∀ a, PAtom.app a ∉ N) ∨
              (∃ r' g', x ∈ S.parts g' ∧ x ∉ S.voters g' ∧ D = .app '' S.del g' x (r.at n x).app ∪
                {.recd (.commit r' g')} ∪ Set.range .unchanged ∧ N = .app '' S.add g' x (r.at n x).app) ∨
              ∃ g', x ∈ S.voters g' ∧ ¬ S.conflict g' g x ∧ (∀ a, PAtom.app a ∈ D ↔ a ∈ S.del g' x (r.at n x).app) ∧
                ∀ a, PAtom.app a ∈ N ↔ a ∈ S.add g' x (r.at n x).app := by
            cases hf
            case closeRecipient => exact .inr (.inl ⟨_, _, ‹_›, ‹_›, rfl, rfl⟩)
            case closeVoter h1 h2 h3 h4 h5 h6 h7 =>
              simp at hbD
              exact .inr (.inr ⟨_, h1, uniq _ _ h6 h4 hb0 hatt0 (Ne.symm hbD), by simp, by simp⟩)
            case commit a2 a3 a4 a5 a6 a7 =>
              simp at hbD
              exact .inr (.inr ⟨_, (h.rec_att _ _ _ a2).2.1, uniq _ _ a3 a2 hb0 hatt0 (Ne.symm hbD), by simp, by simp⟩)
            all_goals left; simp at hbD ⊢ <;> grind
          rcases key with ⟨k1, k2⟩ | ⟨r', g', k1, k2, rfl, rfl⟩ | ⟨g', k1, k2, k3, k4⟩
          · exfalso; apply happ
            ext a
            simp [PLoc.app, he', k1 a, k2 a]
          · refine .inl ⟨_, hΔ.recipient_add g' x (r.at n x).app k1 k2, ?_⟩
            ext a
            simp [mem_app, he', hΔ.recipient_del g' x _ k1 k2]
          · refine .inr fun a ha => ⟨g', (r.at n x).app, k1, k2, ?_⟩
            simp only [mem_app, he', Set.mem_union, Set.mem_sdiff, k3, k4, Sys.changes] at ha ⊢
            tauto
        rcases this with ⟨D, hD, he⟩ | hi
        swap
        · exact (wf.indiff g x (h.rec_att _ _ _ hatt0).2.1 _ _ hi).2.1.1 h0
        rw [he]
        exact hH.keeps g x (h.rec_att _ _ _ hatt0).2.1 _ _ hD h0
    · rcases r.gained hb0 hb id with ⟨_, _, _, e, _⟩ | ⟨l, D, N, h3, hf, h5⟩
      · exact absurd e (by simp)
      · obtain ⟨D, N', hf', he, -⟩ := r.at_loc h3
        have he' : r.at (n + 1) x = (r.at n x \ D) ∪ N' := by simp [PRun.at, he]
        have hN : PAtom.busy r₁ ∈ N' := by
          rw [he'] at hb; exact hb.resolve_left fun h => hb0 h.1
        have key : ∃ g', .recd (.att r₁ g') ∈ r.at (n + 1) x ∧ S.cond g' x (r.at n x).app ∧
            (r.at (n + 1) x).app = (r.at n x).app := by
          rw [he']
          cases hf' <;> simp at hN
          case attempt hc _ _ => subst hN; exact ⟨_, by simp, hc, by ext a; simp [PLoc.app]⟩
          case voteYes h1 _ hc _ _ =>
            subst hN; exact ⟨_, by simp; exact h1, hc, by ext a; simp [PLoc.app]⟩
        obtain ⟨g', h6, h7, h8⟩ := key
        have e := h'.atts_fun _ _ _ (h'.rec_att _ _ _ h6).1 (h'.rec_att _ _ _ hatt).1
        subst e
        rw [h8]
        exact hH.of_cond _ _ _ h7

end

end Grassroots.IVMAT
