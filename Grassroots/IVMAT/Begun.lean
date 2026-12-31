/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): a step of the proof of Theorem (Compilation), item 2, that the paper does not state: a
guard of an attempt that is in its record is a person, or has undertaken a contract, or the
transaction of the act that created it is due at it.
Source: EShapiro2/IVMAT, commit 48e5add, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.Induces
import Grassroots.IVMAT.Phases

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A}

/-- The agent is a person, or has undertaken a contract of `𝒢`, or a transaction by which it does is
due at it. -/
def Begun (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) (z : Ag) : Prop :=
  Present S z (c z) ∨ ∃ e g, Due c z e g ∧ ∀ s, ∃ a ∈ S.add g z s, S.undertaking a

/-- The agents of the act of an atom, of those that the proof needs.  An agent may propose an act with no guard
before it has an undertaking, by its second implication, so a proposal is here of an act with a guard only. -/
def Names.ofAct (M : Names S) : PAtom Ag Atom Vol A → Set Ag
  | .app a => M.occ a
  | .willing i => M.names i
  | .met y => {y}
  | .prop _ _ g => {z ∈ M.names (S.vol g) | S.guards g ≠ ∅}
  | .heard _ g => M.names (S.vol g)
  | .recd (.att _ g) => M.names (S.vol g)
  | .send (.att _ g) _ => M.names (S.vol g)
  | .recd (.commit _ g) => M.names (S.vol g)
  | .send (.commit _ g) _ => M.names (S.vol g)
  | _ => ∅

/-- The agents that the act of an atom creates, if the act is not committed. -/
def Creating (S : Sys Ag Atom Vol A) : PAtom Ag Atom Vol A → Set Ag
  | .willing i => {z | ∃ g, S.vol g = i ∧ z ∈ S.created g}
  | .prop _ _ g => {z | ∃ g', S.vol g' = S.vol g ∧ z ∈ S.created g'}
  | .heard _ g => {z | ∃ g', S.vol g' = S.vol g ∧ z ∈ S.created g'}
  | .recd (.att _ g) => {z | ∃ g', S.vol g' = S.vol g ∧ z ∈ S.created g'}
  | .send (.att _ g) _ => {z | ∃ g', S.vol g' = S.vol g ∧ z ∈ S.created g'}
  | _ => ∅

/-- Each agent of an act that an agent records has begun, or the act creates it. -/
def AllBegun (M : Names S) (c : PConf Ag Atom Vol A) : Prop :=
  ∀ x b, b ∈ c x → ∀ z ∈ M.ofAct b, Begun S c z ∨ z ∈ Creating S b

variable [LinearOrder Ag] {M : Names S} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem Begun.loc (wf : S.WF) {x : Ag} {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A}
    (hf : Fires S x (c x) l D N) {z : Ag} (h : Begun S c z) :
    Begun S (Function.update c x ((c x \ D) ∪ N)) z := by
  have hD : ∀ r g y, PAtom.send (.commit r g) y ∉ D := fun r g y => hf.keeps.2.2.2.2.2 _ _
  have hD1 : ∀ a, S.undertaking a → PAtom.app a ∉ D := by
    intro a ha
    cases hf <;> simp <;> exact fun h => wf.permanent _ _ _ _ h ha
  rcases h with (h | ⟨a, h1, h2⟩) | ⟨e, g, h1, h2⟩
  · exact .inl (.inl h)
  · refine .inl (.inr ⟨a, h1, ?_⟩)
    rw [mem_upd]
    by_cases hz : z = x
    · subst hz; exact .inl ⟨rfl, .inl ⟨h2, hD1 a h1⟩⟩
    · exact .inr ⟨hz, h2⟩
  · by_cases hb : z = x ∧ PAtom.recd (.commit e g) ∈ D
    · obtain ⟨rfl, hb⟩ := hb
      left; right
      have key : N = .app '' S.add g z (c z).app := by
        cases hf <;> simp at hb
        case closeVoter => obtain ⟨-, rfl⟩ := hb; rfl
        case closeRecipient => obtain ⟨-, rfl⟩ := hb; rfl
        case clear h _ _ => subst hb; simp at h
      obtain ⟨a, h3, h4⟩ := h2 (c z).app
      refine ⟨a, h4, ?_⟩
      rw [mem_upd]; exact .inl ⟨rfl, .inr (key ▸ ⟨a, h3, rfl⟩)⟩
    · refine .inr ⟨e, g, ?_, h2⟩
      rcases h1 with h1 | ⟨y, h1⟩
      · left; rw [mem_upd]
        by_cases hz : z = x
        · exact .inl ⟨hz, .inl ⟨hz ▸ h1, fun h => hb ⟨hz, h⟩⟩⟩
        · exact .inr ⟨hz, h1⟩
      · right; refine ⟨y, ?_⟩; rw [mem_upd]
        by_cases hy : y = x
        · exact .inl ⟨hy, .inl ⟨hy ▸ h1, hD _ _ _⟩⟩
        · exact .inr ⟨hy, h1⟩

/-- A proposal of an act is by a proposer of the act. -/
def AllProposers (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) : Prop :=
  ∀ x k a g, .prop k a g ∈ c x → IsProposer S g x

theorem PReach.proposers {s : PState Ag Atom Vol A} (h : PReach S s) : AllProposers S s.conf := by
  induction h with
  | init => intro x k a g h; exact absurd h id
  | step _ hs ih =>
    intro x k a g h
    cases hs with
    | will => exact ih _ _ _ _ h
    | unwill => exact ih _ _ _ _ h
    | @join c w y =>
      simp only [Function.update_apply] at h
      split at h
      · subst_vars; simp at h; exact ih _ _ _ _ h
      · exact ih _ _ _ _ h
    | @meet c w y z =>
      simp only [Function.update_apply] at h
      split at h
      · subst_vars; simp at h; exact ih _ _ _ _ h
      · exact ih _ _ _ _ h
    | create => simp at h; exact ih _ _ _ _ h
    | @communicate c w y μ z hxy =>
      rw [mem_comm hxy] at h
      simp at h
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨-, -, h⟩ <;> exact ih _ _ _ _ h
    | @loc c w y l D N hx hf =>
      rw [mem_upd] at h
      rcases h with ⟨rfl, ⟨h, -⟩ | h⟩ | ⟨-, h⟩
      · exact ih _ _ _ _ h
      · cases hf <;> simp at h
        case propose => obtain ⟨-, -, rfl⟩ := h; assumption
        case attempt => obtain ⟨-, -, rfl⟩ := h; exact ih _ _ _ _ ‹PAtom.prop _ _ _ ∈ c x›
      · exact ih _ _ _ _ h

/-- What an act of one agent adds has only agents that have begun, or that its act creates. -/
theorem AllBegun.fires (wf : S.WF) (F : Firsts S) (hcp : ∀ g, S.created g ⊆ S.parts g)
    (J : AllBegun M c) (R : AllProposers S c) {x : Ag} {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A}
    (hf : Fires S x (c x) l D N) : ∀ b ∈ N, ∀ z ∈ M.ofAct b,
      Begun S (Function.update c x ((c x \ D) ∪ N)) z ∨ z ∈ Creating S b := by
  have mono : ∀ {z}, Begun S c z → Begun S (Function.update c x ((c x \ D) ∪ N)) z :=
    fun h => h.loc wf hf
  obtain ⟨c', hc'⟩ : ∃ c', c' = Function.update c x ((c x \ D) ∪ N) := ⟨_, rfl⟩
  rw [← hc'] at mono ⊢
  have knows : ∀ {g}, x ∈ S.guards g → Knows S g x (c x) → Present S x (c x) →
      ∀ z ∈ M.names (S.vol g), Begun S c z ∨ z ∈ Creating S (.willing (S.vol g) : PAtom Ag Atom Vol A) := by
    intro g hg hk hp z hz
    by_cases hzx : z = x
    · rw [hzx]; exact .inl (.inl hp)
    · rcases M.other g x _ hg hk.1 z hz hzx with h1 | h1 | ⟨a, h1, h2⟩
      · exact (J _ _ (hk.2 z h1) z rfl).imp_right (absurd · id)
      · exact .inr ⟨g, rfl, h1⟩
      · exact (J _ _ h1 z h2).imp_right (absurd · id)
  cases hf with
  | willing h1 _ h3 _ h5 => rintro b rfl z hz; exact (knows h1 h3 h5 z hz).imp_left mono
  | willingAtt h1 h2 => rintro b rfl z hz; exact (J _ _ h2 z hz).imp_left mono
  | willingHeard h1 h2 => rintro b rfl z hz; exact (J _ _ h2 z hz).imp_left mono
  | willingAgain h1 h2 h3 h4 h5 _ h7 => rintro b rfl z hz; exact (knows h1 h4 h7 z hz).imp_left mono
  | withdraw => simp
  | @propose g k hp hc hw hi =>
    rintro b (rfl | rfl) z hz
    · obtain ⟨hz, hne⟩ := hz
      have hg : x ∈ S.guards g := hp.resolve_right fun h => hne h.1
      rcases hw hg with h1 | ⟨r', g', -, h1, -, h2⟩
      · exact (J _ _ h1 z hz).imp_left mono
      · have := (J _ _ h1 z (by simpa [Names.ofAct, h2] using hz)).imp_left mono
        simpa [Creating, h2] using this
    · exact absurd hz id
  | @attempt g k a hp _ hcond _ _ =>
    have this : ∀ z ∈ M.names (S.vol g), Begun S c z ∨ z ∈ {z | ∃ g', S.vol g' = S.vol g ∧ z ∈ S.created g'} := by
      intro z hz
      by_cases hu : S.guards g = ∅
      · have hpr := ((R _ _ _ _ hp).resolve_left fun h => by rw [hu] at h; exact h).2
        have hi : x ∈ S.initiators g := hpr ▸ wf.proposer g hu
        left
        by_cases hzx : z = x
        · rw [hzx]
          rcases F.part g x _ (wf.initiators_parts g hi) hcond with h | h | ⟨a, h, h'⟩
          · rw [F.guarded g hu] at h; exact absurd h id
          · rw [hu] at h; exact absurd h id
          · exact .inl (.inr ⟨a, h', h⟩)
        · obtain ⟨a, h1, h2⟩ := M.init g x _ hu hi (F.init g x _ hcond) z hz hzx
          exact (J _ _ h1 z h2).resolve_right id
      · exact J _ _ hp z ⟨hz, hu⟩
    rintro b ((rfl | rfl | rfl) | ⟨y, hy, -, rfl⟩) z hz
    · exact (this z hz).imp_left mono
    · exact absurd hz id
    · exact (this z hz.1).imp_left mono
    · exact (this z hz).imp_left mono
  | voteYes => rintro b (rfl | rfl | rfl) z hz <;> exact absurd hz id
  | voteNo => rintro b (rfl | rfl | rfl | rfl) z hz <;> exact absurd hz id
  | voteUnwilling _ _ h1 =>
    rintro b (rfl | rfl | rfl) z hz
    · exact absurd hz id
    · exact (J _ _ h1 z hz).imp_left mono
    · exact absurd hz id
  | @commit g r hr h1 =>
    have key : ∀ z ∈ M.names (S.vol g), Begun S c' z := by
      intro z hz
      rcases J _ _ h1 z hz with h | ⟨g', h2, h3⟩
      · exact mono h
      · have hzp : z ∈ S.parts g := wf.vol_parts _ _ h2 ▸ hcp g' h3
        have had : ∀ s, ∃ a ∈ S.add g z s, S.undertaking a := by
          rw [← wf.vol_add _ _ h2]; exact F.creates g' z h3
        by_cases hzx : z = x
        · subst hzx
          obtain ⟨a, h4, h5⟩ := had (c z).app
          refine .inl (.inr ⟨a, h5, ?_⟩)
          rw [hc', mem_upd]; exact .inl ⟨rfl, .inr (.inl ⟨a, h4, rfl⟩)⟩
        · refine .inr ⟨r, g, .inr ⟨x, ?_⟩, had⟩
          rw [hc', mem_upd]; exact .inl ⟨rfl, .inr (.inr ⟨z, hzp, hzx, rfl⟩)⟩
    rintro b (⟨a, ha, rfl⟩ | ⟨y, hy, -, rfl⟩) z hz
    · exact .inl (key z (M.add _ _ _ _ ha hz))
    · exact .inl (key z hz)
  | abortNo => rintro b (rfl | ⟨y, hy, -, rfl⟩) z hz <;> exact absurd hz id
  | abortUnwilling => rintro b (rfl | ⟨y, hy, -, rfl⟩) z hz <;> exact absurd hz id
  | abortWithdrawal => rintro b ⟨y, hy, -, rfl⟩ z hz; exact absurd hz id
  | abortWound => rintro b ⟨y, hy, -, rfl⟩ z hz; exact absurd hz id
  | giveUp => rintro b ⟨y, hy, -, rfl⟩ z hz; exact absurd hz id
  | dropGiveUp => simp
  | closeVoter _ _ h1 =>
    rintro b ⟨a, ha, rfl⟩ z hz
    exact .inl (mono ((J _ _ h1 z (M.add _ _ _ _ ha hz)).resolve_right id))
  | closeRecipient _ _ h1 =>
    rintro b ⟨a, ha, rfl⟩ z hz
    exact .inl (mono ((J _ _ h1 z (M.add _ _ _ _ ha hz)).resolve_right id))
  | closeAbort => simp
  | closeAbortFree => simp
  | closeAbortVoted => simp
  | wound => rintro b (rfl | ⟨-, rfl⟩) z hz <;> exact absurd hz id
  | dropUnwilling => simp
  | dropNo => rintro b (rfl | rfl) z hz <;> exact absurd hz id
  | retract => rintro b rfl z hz; exact absurd hz id
  | retracted => simp
  | retractOwn => simp
  | retractDecline => simp
  | clear => simp

theorem AllBegun.step (wf : S.WF) (F : Firsts S) (hcp : ∀ g, S.created g ⊆ S.parts g)
    {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (J : AllBegun M s.conf) (R : AllProposers S s.conf)
    (hs : PStep S s l s') : AllBegun M s'.conf := by
  -- a transition that keeps the atoms of the contracts and the transactions
  have grow : ∀ {c c' : PConf Ag Atom Vol A}, (∀ x b, b ∈ c x → b ∈ c' x) → ∀ {z}, Begun S c z →
      Begun S c' z := by
    rintro c c' h z ((h1 | ⟨a, h1, h2⟩) | ⟨e, g, h1, h2⟩)
    · exact .inl (.inl h1)
    · exact .inl (.inr ⟨a, h1, h _ _ h2⟩)
    · exact .inr ⟨e, g, h1.imp (h _ _) fun ⟨y, h3⟩ => ⟨y, h _ _ h3⟩, h2⟩
  cases hs with
  | will => exact J
  | unwill => exact J
  | @join c w x =>
    have sub : ∀ y b, b ∈ c y → b ∈ Function.update c x (insert .joined (c x)) y := by
      intro y b hb; simp only [Function.update_apply]; split <;> simp_all
    intro y b hb z hz
    simp only [Function.update_apply] at hb
    split at hb
    · subst_vars
      rcases hb with rfl | hb
      · exact absurd hz id
      · exact (J _ _ hb z hz).imp_left (grow sub)
    · exact (J _ _ hb z hz).imp_left (grow sub)
  | @meet c w x y _ hy =>
    have sub : ∀ z b, b ∈ c z → b ∈ Function.update c x (insert (.met y) (c x)) z := by
      intro y b hb; simp only [Function.update_apply]; split <;> simp_all
    intro t b hb z hz
    simp only [Function.update_apply] at hb
    split at hb
    · subst_vars
      rcases hb with rfl | hb
      · rw [show z = y from hz]; exact .inl (.inl (.inl hy))
      · exact (J _ _ hb z hz).imp_left (grow sub)
    · exact (J _ _ hb z hz).imp_left (grow sub)
  | @create c w g x hx hxg hne hk hp hj hnc hz hw =>
    intro y b hb z hz'
    have sub : ∀ y b, b ∈ c y → b ∈ c y ∪ {b | y = x ∧ (b = .willing (S.vol g) ∨
        ∃ z ∈ S.created g, b = .started z)} ∪ {b | y ∈ S.created g ∧ (b = .joined ∨ b = .maker x)} :=
      fun y b hb => .inl (.inl hb)
    refine Or.imp_left (grow (c := c) sub) ?_
    rcases hb with (hb | ⟨rfl, rfl | ⟨z, hz', rfl⟩⟩) | ⟨h1, rfl | rfl⟩
    · exact J _ _ hb z hz'
    · by_cases hzx : z = y
      · rw [hzx]; exact .inl (.inl hp)
      · rcases M.other g y _ hxg hk.1 z hz' hzx with h1 | h1 | ⟨a, h1, h2⟩
        · exact (J _ _ (hk.2 z h1) z rfl).imp_right (absurd · id)
        · exact .inr ⟨g, rfl, h1⟩
        · exact (J _ _ h1 z h2).imp_right (absurd · id)
    all_goals exact absurd hz' id
  | @communicate c w x μ y hxy hx hy hm =>
    have mono : ∀ {z}, Begun S c z → Begun S (Function.update (Function.update c x
        (c x \ {.send μ y})) y (insert (.recd μ) (c y))) z := by
      rintro z ((h1 | ⟨a, h1, h2⟩) | ⟨e, g, h1, h2⟩)
      · exact .inl (.inl h1)
      · refine .inl (.inr ⟨a, h1, ?_⟩); rw [mem_comm hxy]; grind
      · refine .inr ⟨e, g, ?_, h2⟩
        rcases h1 with h1 | ⟨t, h1⟩
        · left; rw [mem_comm hxy]; grind
        · by_cases he : t = x ∧ (.send (.commit e g) z : PAtom Ag Atom Vol A) = .send μ y
          · obtain ⟨rfl, he⟩ := he
            simp only [PAtom.send.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            left; rw [mem_comm hxy]; simp
          · right; refine ⟨t, ?_⟩; rw [mem_comm hxy]; grind
    intro t b hb z hz
    rw [mem_comm hxy] at hb
    rcases hb with ⟨rfl, rfl | hb⟩ | ⟨rfl, hb, -⟩ | ⟨-, -, hb⟩
    · cases μ <;> first | exact absurd hz id | exact (J _ _ hm z hz).imp_left mono
    all_goals exact (J _ _ hb z hz).imp_left mono
  | @loc c w x l D N hx hf =>
    intro t b hb z hz
    rw [mem_upd] at hb
    rcases hb with ⟨rfl, ⟨hb, -⟩ | hb⟩ | ⟨-, hb⟩
    · exact (J _ _ hb z hz).imp_left (·.loc wf hf)
    · exact J.fires wf F hcp R hf b hb z hz
    · exact (J _ _ hb z hz).imp_left (·.loc wf hf)

theorem PReach.begun (wf : S.WF) (F : Firsts S) (hcp : ∀ g, S.created g ⊆ S.parts g) (M : Names S)
    {s : PState Ag Atom Vol A} (h : PReach S s) : AllBegun M s.conf := by
  induction h with
  | init => intro x b hb; exact absurd hb id
  | step h hs ih => exact ih.step wf F hcp h.proposers hs

end Grassroots.IVMAT
