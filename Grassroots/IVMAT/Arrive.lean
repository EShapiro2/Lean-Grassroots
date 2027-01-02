/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): item 5
of Lemma (Invariants), and item (a) of the proof of Lemma (Termination).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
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
  /-- The conditions of the act on an initiator name each other agent of the act, by W7. -/
  init : ∀ g x s, S.guards g = ∅ → x ∈ S.initiators g → S.cond g x s →
    ∀ z ∈ names (S.vol g), z ≠ x → ∃ a ∈ s, z ∈ occ a

variable {S : Sys Ag Atom Vol A}

/-- The agents that occur in a message, of those that the proof needs. -/
def Names.msg (M : Names S) : Msg Ag A → Set Ag
  | .req p _ g | .cancel p _ g => insert p (M.names (S.vol g))
  | .att e g | .commit e g => insert e.by_ (M.names (S.vol g))
  | .abort e | .retry e => {e.by_}
  | .ready e x | .yes e x | .no e x => {e.by_, x}

/-- The agents that occur in an atom, of those that the proof needs. -/
def Names.agents (M : Names S) : PAtom Ag Atom Vol A → Set Ag
  | .app a => M.occ a
  | .willing i => M.names i
  | .met y => {y}
  | .started z => {z}
  | .recd μ => M.msg μ
  | .send μ y => insert y (M.msg μ)
  | .asked _ _ g => M.names (S.vol g)
  | .sent e y | .waits e y => {e.by_, y}
  | .line e g _ | .voted e g | .again e g => insert e.by_ (M.names (S.vol g))
  | .busy e g b => insert e.by_ (M.names (S.vol g)) ∪ {z | ∃ i, b = some i ∧ z ∈ M.names i}
  | _ => ∅

/-- Lemma (Invariants), item 5: "If `c_x` is not empty, then `x` has undertaken `M(𝒢)`, and so has each other agent that
occurs in an atom of `c_x` or in a primitive atom that is true at `x`."  The agents of a primitive atom that is true at
`x` occur in an atom of `c_x`, by `Names.other` and `Names.init`. -/
def AllJoined (M : Names S) (c : PConf Ag Atom Vol A) : Prop :=
  ∀ x b, b ∈ c x → .joined ∈ c x ∧ ∀ z ∈ M.agents b, .joined ∈ c z

section
variable [LinearOrder Ag] {M : Names S} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem fires_agents (wf : S.WF) (J : AllJoined M c) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hx : .joined ∈ c x)
    (hf : Fires S x (c x) l D N) : .joined ∉ D ∧ ∀ b ∈ N, ∀ z ∈ M.agents b, .joined ∈ c z := by
  have pn : ∀ {g z}, z ∈ S.voters g → z ∈ M.names (S.vol g) := fun hz => M.parts _ (wf.voters_parts _ hz)
  have gn : ∀ {g z}, z ∈ S.guards g → z ∈ M.names (S.vol g) := fun hz => pn (wf.guards_voters _ hz)
  have knows : ∀ {g}, x ∈ S.guards g → Knows S g x (c x) →
      (∀ z ∈ S.created g, .started z ∈ c x) → ∀ z ∈ M.names (S.vol g), .joined ∈ c z := by
    intro g hg hk hs z hz
    by_cases hzx : z = x
    · rw [hzx]; exact hx
    · rcases M.other g x _ hg hk.1 z hz hzx with h1 | h1 | ⟨a, h1, h2⟩
      · exact (J _ _ (hk.2 z h1)).2 z rfl
      · exact (J _ _ (hs z h1)).2 z rfl
      · exact (J _ _ h1).2 z h2
  have ready : ∀ {g}, IsProposer S g x → IsReady S g x (c x) → ∀ z ∈ M.names (S.vol g), .joined ∈ c z := by
    intro g hg hr z hz
    rcases hg with hg | ⟨hg, hp⟩
    · rcases hr.2 hg.1 with h1 | ⟨e, g', h1⟩
      · exact (J _ _ h1).2 z hz
      · exact (J _ _ h1).2 z (.inr ⟨_, rfl, hz⟩)
    · by_cases hzx : z = x
      · rw [hzx]; exact hx
      · obtain ⟨a, h1, h2⟩ := M.init g x _ hg (hp ▸ wf.proposer _ hg) hr.1 z hz hzx
        exact (J _ _ h1).2 z h2
  have toG : ∀ {g} {μ : Msg Ag A}, (∀ z ∈ M.names (S.vol g), .joined ∈ c z) → (∀ z ∈ M.msg μ, .joined ∈ c z) →
      ∀ b ∈ (toGuards S g x μ : PLoc Ag Atom Vol A), ∀ z ∈ M.agents b, .joined ∈ c z := by
    rintro g μ h1 h2 b ⟨y, hy, -, rfl⟩ z (rfl | hz)
    · exact h1 _ (gn hy)
    · exact h2 _ hz
  have ab : ∀ {g k a y}, (∀ z ∈ M.names (S.vol g), .joined ∈ c z) →
      ∀ b ∈ (cancelHead S g x k a y : PLoc Ag Atom Vol A), ∀ z ∈ M.agents b, .joined ∈ c z := by
    rintro g k a y h1 b (hb | ⟨y', hy, -, -, rfl⟩) z hz
    · refine toG h1 ?_ b hb z hz
      rintro z (rfl | hz)
      exacts [hx, h1 _ hz]
    · rcases hz with rfl | rfl
      exacts [h1 _ (pn hy), hx]
  have att : ∀ {g k a y}, (∀ z ∈ M.names (S.vol g), .joined ∈ c z) → y ∈ S.voters g →
      ∀ z ∈ M.agents (sendTo x (.att ⟨x, k, a⟩ g) y : PAtom Ag Atom Vol A), .joined ∈ c z := by
    intro g k a y h1 hy z hz
    unfold sendTo at hz
    split at hz
    · rcases hz with rfl | hz
      exacts [hx, h1 _ hz]
    · rcases hz with rfl | rfl | hz
      exacts [h1 _ (pn hy), hx, h1 _ hz]
  have two : ∀ {a b z : Ag}, .joined ∈ c a → .joined ∈ c b → z ∈ ({a, b} : Set Ag) → .joined ∈ c z := by
    rintro a b z h1 h2 (rfl | rfl)
    exacts [h1, h2]
  cases hf with
  | willing h1 h2 h3 => refine ⟨id, ?_⟩; rintro b rfl z hz; exact knows h1 h3 (by simp [h2]) z hz
  | willingReq h1 h2 => refine ⟨id, ?_⟩; rintro b rfl z hz; exact (J _ _ h2).2 z (.inr hz)
  | willingAgain h1 h2 h3 h4 h5 => refine ⟨id, ?_⟩; rintro b rfl z hz; exact knows h1 h4 h5 z hz
  | withdraw => simp
  | ask hp _ _ hr =>
    refine ⟨by simp, ?_⟩
    have h1 := ready hp hr
    rintro b ((rfl | rfl) | hb) z hz
    · exact h1 z hz
    · exact absurd hz id
    · refine toG h1 ?_ b hb z hz
      rintro z (rfl | hz)
      exacts [hx, h1 _ hz]
  | consent _ _ h1 =>
    refine ⟨id, ?_⟩
    have h2 := (J _ _ h1).2 _ (.inl rfl)
    rintro b (rfl | rfl) z hz
    · exact two h2 hx hz
    · rcases hz with rfl | hz
      exacts [h2, two h2 hx hz]
  | consentAgain _ _ h1 =>
    refine ⟨by simp, ?_⟩
    have h2 := (J _ _ h1).2 _ (.inl rfl)
    rintro b rfl z hz
    rcases hz with rfl | hz
    exacts [h2, two h2 hx hz]
  | cancel h1 =>
    refine ⟨by simp [clears], toG (J _ _ h1).2 ?_⟩
    rintro z (rfl | hz)
    exacts [hx, (J _ _ h1).2 _ hz]
  | @cancelWaits g k a y h1 _ _ h2 =>
    refine ⟨by simp [clears], ?_⟩
    have h3 : ∀ z ∈ M.msg (.cancel x k g), .joined ∈ c z := by
      rintro z (rfl | hz)
      exacts [hx, (J _ _ h1).2 _ hz]
    rintro b (hb | rfl) z hz
    · exact toG (J _ _ h1).2 h3 b hb z hz
    · rcases hz with rfl | hz
      exacts [(J _ _ h1).2 _ (pn h2), h3 _ hz]
  | cancelAt h1 => exact ⟨by simp [clears], ab (J _ _ h1).2⟩
  | giveUp h1 => exact ⟨by simp [clears], ab (J _ _ h1).2⟩
  | attempt h1 _ _ h2 =>
    refine ⟨by simp, ?_⟩
    have h3 := (J _ _ h1).2
    rintro b (rfl | rfl | rfl) z hz
    · exact h3 z hz
    · exact two hx (h3 _ (pn h2.1)) hz
    · exact att h3 h2.1 z hz
  | attemptNext h1 _ _ _ _ h2 =>
    refine ⟨by simp, ?_⟩
    have h3 := (J _ _ h1).2
    rintro b (rfl | rfl | rfl) z hz
    · exact h3 z hz
    · exact two hx (h3 _ (pn h2.1)) hz
    · exact att h3 h2.1 z hz
  | attemptOn h1 _ _ _ _ h2 =>
    refine ⟨by simp, ?_⟩
    have h3 := (J _ _ h1).2
    rintro b (rfl | rfl) z hz
    · exact two hx (h3 _ (pn h2.1)) hz
    · exact att h3 h2.1 z hz
  | lineUp _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b (rfl | rfl) z hz
    · exact (J _ _ h1).2 z hz
    · exact absurd hz id
  | voteYes _ h1 =>
    refine ⟨by simp, ?_⟩
    have h2 := (J _ _ h1).2
    rintro b (rfl | rfl) z hz
    · rcases hz with hz | ⟨i, hi, hz⟩
      · exact h2 z hz
      · unfold bindOf at hi
        split at hi
        · cases hi; exact h2 z (.inr hz)
        · cases hi
    · unfold sendTo at hz
      split at hz
      · exact two (h2 _ (.inl rfl)) hx hz
      · rcases hz with rfl | hz
        exacts [h2 _ (.inl rfl), two (h2 _ (.inl rfl)) hx hz]
  | voteNo _ _ h1 =>
    refine ⟨by simp, ?_⟩
    have h2 := (J _ _ h1).2
    rintro b (rfl | rfl) z hz
    · exact h2 z hz
    · rcases hz with rfl | hz
      exacts [h2 _ (.inl rfl), two (h2 _ (.inl rfl)) hx hz]
  | commit h1 =>
    refine ⟨by simp [clears], ?_⟩
    have h2 := (J _ _ h1).2
    rintro b (⟨a, ha, rfl⟩ | ⟨y, hy, -, rfl⟩) z hz
    · exact h2 z (M.add _ _ _ _ ha hz)
    · rcases hz with rfl | rfl | hz
      exacts [h2 _ (M.parts _ hy), hx, h2 _ hz]
  | abort h1 h2 =>
    refine ⟨by simp [clears], ?_⟩
    have h3 := (J _ _ h1).2
    rintro b ((rfl | rfl) | ⟨y, hy, -, -, rfl⟩) z hz
    · exact two hx (h3 _ (pn h2)) hz
    · rcases hz with rfl | rfl
      exacts [h3 _ (pn h2), hx]
    · rcases hz with rfl | rfl
      exacts [h3 _ (pn hy), hx]
  | closeVoter _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b ⟨a, ha, rfl⟩ z hz
    exact (J _ _ h1).2 z (.inr (M.add _ _ _ _ ha hz))
  | closeRecipient _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b ⟨a, ha, rfl⟩ z hz
    exact (J _ _ h1).2 z (.inr (M.add _ _ _ _ ha hz))
  | closeAbort => simp
  | closeRetry _ _ _ h1 =>
    refine ⟨by simp, ?_⟩
    rintro b rfl z hz
    exact (J _ _ h1).2 z hz
  | closeCancel => simp
  | clearVote => simp
  | clearAnswer => simp

theorem AllJoined.step (wf : S.WF) {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A}
    (J : AllJoined M s.conf) (hs : PStep S s l s') :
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
    · exact ⟨mono _ hy, fun z hz => mono _ ((J _ _ hm).2 z (.inr hz))⟩
    all_goals exact ⟨mono _ (J _ _ hb).1, fun z hz => mono _ ((J _ _ hb).2 z hz)⟩
  | @loc c w x l D N hx hf =>
    obtain ⟨h1, h2⟩ := fires_agents wf J hx hf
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
    | some l => exact ih.step wf (r.step n l hl)

/-! ## (a) Each message arrives -/

theorem send_not_removed {x : Ag} {l : Rule Ag Vol A} {s D N : PLoc Ag Atom Vol A}
    (hf : Fires S x s l D N) (μ : Msg Ag A) (y : Ag) : .send μ y ∉ D := by
  cases hf <;> simp [clears]

/-- An agent has no message to send to itself. -/
theorem PRun.send_ne (wf : S.WF) (r : PRun S) (n : ℕ) : ∀ x μ, .send μ x ∉ r.at n x := by
  induction n with
  | zero => intro x μ; rw [PRun.at, r.init]; exact id
  | succ n ih =>
    intro x μ hh
    rcases r.gained (ih x μ) hh id with ⟨_, _, _, h, _⟩ | ⟨l, D, N, -, hf, hN⟩
    · exact absurd h (by simp)
    · cases hf <;> simp [toGuards, cancelHead, sendTo] at hN <;> grind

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
        exact hno _ hl ⟨rfl, fun g h => h⟩
      · exact send_not_removed hf _ _ hD)
    (by
      intro m hm hP
      have hne : x ≠ y := by rintro rfl; exact r.send_ne wf m _ _ hP
      have J := r.joined wf M m _ _ hP
      refine ⟨.communicate x μ y, _, ⟨rfl, fun g h => h⟩, PStep.communicate (c := (r.state m).conf)
        (w := (r.state m).wills) hne J.1 (J.2 y (.inl rfl)) hP, ?_⟩
      · rintro z (rfl | rfl)
        · exact hx
        · exact hy)
  refine ⟨m + 1, by omega, ?_⟩
  replace hc := hc.1
  cases l <;> simp [PLabel.cls] at hc
  case communicate =>
    obtain ⟨rfl, rfl, rfl⟩ := hc
    have hs := r.step m _ hl
    generalize r.state m = s at *
    generalize hs' : r.state (m + 1) = s' at *
    rw [PRun.at, hs']
    cases hs
    simp
  case loc x' l => cases l <;> simp only [Rule.cls] at hc <;> (try split at hc) <;> simp at hc

end

end Grassroots.IVMAT
