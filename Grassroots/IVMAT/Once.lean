/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4, from the proof of Lemma
(Termination): "An agent has a message to send to an agent at most once."  Section 9 needs it: a
message that arrives is then not still to be sent.
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Phases

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- The attempt `r` is not in the record of `y`, and no agent has it to send to `y`. -/
def Passed (c : PConf Ag Atom Vol A) (r : Att Ag) (y : Ag) : Prop :=
  (∀ g, .recd (.att r g) ∉ c y) ∧ ∀ z g, .send (.att r g) y ∉ c z

/-- What an agent that has a message to send has done with the attempt. -/
structure Once (c : PConf Ag Atom Vol A) (H : Hist Ag A) : Prop where
  no_rec : ∀ x r g, .recd (.no r g x) ∈ c x → x ≠ r.by_ → Passed c r x
  no : ∀ x r g y z, .send (.no r g y) z ∈ c x → x = y ∧ Passed c r x
  unwilling : ∀ x r y z, .send (.unwilling r y) z ∈ c x → x = y ∧ Passed c r x
  retract : ∀ x r y z, .send (.retract r y) z ∈ c x → x = y ∧ x ≠ r.by_ ∧ Passed c r x ∧
    (∀ g, .recd (.no r g x) ∉ c x) ∧ ∃ g, (r, g) ∈ H.atts
  yes : ∀ x r g y z, .send (.yes r g y) z ∈ c x → x = y ∧
    ((∃ g, .recd (.att r g) ∈ c x) → .busy r ∈ c x) ∧ ∀ z g, .send (.att r g) x ∉ c z
  wound : ∀ x r y z, .send (.wound r y) z ∈ c x → x = y ∧
    (.recd (.wound r x) ∈ c x ∨ Passed c r x)

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem Once.initial : Once (fun _ => ∅ : PConf Ag Atom Vol A) (⟨∅, ∅, ∅⟩ : Hist Ag A) := by
  constructor <;> simp

/-- The proof of each field of `Once` after an act of the agent `x`. -/
macro "once_loc" O:ident h:ident K:ident hf:ident : tactic => `(tactic| (
  have a1 := ($h).rec_att; have a2 := ($h).send_att; have a3 := ($h).atts_fun; have a4 := ($h).busy_rec
  have a5 := ($h).busy_apart
  have b1 := ($K).no_rec; have b2 := ($K).send_att; have b3 := ($K).no_send
  have b4 := ($K).unwilling_send; have b5 := ($K).voted_att; have b6 := ($K).wound_send_att
  have b7 := ($h).yes_send; have b8 := ($h).atts_prop
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := $O
  cases $hf:ident
  case attempt g k a hp hw hc hfr hfi =>
    have new : ∀ g', ((⟨_, k, a + 1⟩ : Att _), g') ∉ _ := fun g' hh => by
      have := (b8 _ _ _ _ hh hp).1
      simp only at this
      omega
    clear b8 $h $K hfi hc hw
    intros <;> (try simp only [Passed, mem_upd] at *) <;>
      (try simp [Hist.next] at *) <;> first | done | grind (branches := 25)
  all_goals clear b8 $h $K
  all_goals intros <;> (try simp only [Passed, mem_upd] at *) <;>
    (try simp [Hist.next] at *) <;> first | done | grind (branches := 25)))

set_option maxHeartbeats 0 in
theorem Once.loc_no_rec (O : Once c H) (h : Inv S c H) (K : Msgs S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N)
    {c' : PConf Ag Atom Vol A} (hc' : c' = Function.update c x ((c x \ D) ∪ N)) :
    ∀ y r g, .recd (.no r g y) ∈ c' y → y ≠ r.by_ → Passed c' r y := by
  subst hc'
  once_loc O h K hf

set_option maxHeartbeats 0 in
theorem Once.loc_no (O : Once c H) (h : Inv S c H) (K : Msgs S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N)
    {c' : PConf Ag Atom Vol A} (hc' : c' = Function.update c x ((c x \ D) ∪ N)) :
    ∀ x r g y z, .send (.no r g y) z ∈ c' x → x = y ∧ Passed c' r x := by
  subst hc'
  once_loc O h K hf

set_option maxHeartbeats 0 in
theorem Once.loc_unwilling (O : Once c H) (h : Inv S c H) (K : Msgs S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N)
    {c' : PConf Ag Atom Vol A} (hc' : c' = Function.update c x ((c x \ D) ∪ N)) :
    ∀ x r y z, .send (.unwilling r y) z ∈ c' x → x = y ∧ Passed c' r x := by
  subst hc'
  once_loc O h K hf

set_option maxHeartbeats 0 in
theorem Once.loc_retract (O : Once c H) (h : Inv S c H) (K : Msgs S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N)
    {c' : PConf Ag Atom Vol A} (hc' : c' = Function.update c x ((c x \ D) ∪ N)) :
    ∀ x r y z, .send (.retract r y) z ∈ c' x → x = y ∧ x ≠ r.by_ ∧ Passed c' r x ∧
    (∀ g, .recd (.no r g x) ∉ c' x) ∧ ∃ g, (r, g) ∈ (H.next N l).atts := by
  subst hc'
  once_loc O h K hf

set_option maxHeartbeats 0 in
theorem Once.loc_yes (O : Once c H) (h : Inv S c H) (K : Msgs S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N)
    {c' : PConf Ag Atom Vol A} (hc' : c' = Function.update c x ((c x \ D) ∪ N)) :
    ∀ x r g y z, .send (.yes r g y) z ∈ c' x → x = y ∧
    ((∃ g, .recd (.att r g) ∈ c' x) → .busy r ∈ c' x) ∧ ∀ z g, .send (.att r g) x ∉ c' z := by
  subst hc'
  have a1 := h.rec_att; have a2 := h.send_att; have a3 := h.atts_fun; have a4 := h.busy_rec
  have b8 := h.atts_prop
  have b1 := K.no_rec; have b2 := K.send_att; have b3 := K.no_send
  have b4 := K.unwilling_send; have b5 := K.voted_att; have b7 := h.yes_send
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := O
  cases hf
  case attempt g k a hp hw hc hfr hfi =>
    have new : ∀ g', ((⟨_, k, a + 1⟩ : Att _), g') ∉ _ := fun g' hh => by
      have := (b8 _ _ _ _ hh hp).1
      simp only at this
      omega
    clear b8 h K hfi hc hw
    intros <;> (try simp only [mem_upd] at *) <;> (try simp at *) <;> grind (branches := 25)
  case giveUp => clear b8 h K; intros <;> (try simp only [mem_upd] at *) <;> (try simp at *) <;> first | done | grind (branches := 25)
  case voteYes => clear b8 h K; intros <;> (try simp only [mem_upd] at *) <;> (try simp at *) <;> first | done | grind (branches := 25)
  case voteNo => clear b8 h K; intros <;> (try simp only [mem_upd] at *) <;> (try simp at *) <;> first | done | grind (branches := 25)
  all_goals clear b8 h K
  all_goals intros <;> (try simp only [mem_upd] at *) <;> (try simp at *) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 0 in
theorem Once.loc_wound (O : Once c H) (h : Inv S c H) (K : Msgs S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N)
    {c' : PConf Ag Atom Vol A} (hc' : c' = Function.update c x ((c x \ D) ∪ N)) :
    ∀ x r y z, .send (.wound r y) z ∈ c' x → x = y ∧
    (.recd (.wound r x) ∈ c' x ∨ Passed c' r x) := by
  subst hc'
  once_loc O h K hf

theorem Once.loc (O : Once c H) (h : Inv S c H) (K : Msgs S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N) :
    Once (Function.update c x ((c x \ D) ∪ N)) (H.next N l) :=
  ⟨O.loc_no_rec h K hf rfl, O.loc_no h K hf rfl, O.loc_unwilling h K hf rfl, O.loc_retract h K hf rfl,
    O.loc_yes h K hf rfl, O.loc_wound h K hf rfl⟩

set_option maxHeartbeats 0 in
theorem Once.communicate (O : Once c H) (h : Inv S c H) (K : Msgs S c H) {x y : Ag} (hxy : x ≠ y)
    {μ : Msg Ag A} (hs : .send μ y ∈ c x) :
    Once (Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y))) H := by
  have a2 := h.send_att; have b3 := K.no_send; have b2 := K.send_att
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := O
  clear h K
  constructor <;> intros <;> (try simp only [Passed, mem_comm hxy] at *) <;> grind (branches := 25)

theorem Once.other (O : Once c H) {c' : PConf Ag Atom Vol A}
    (hc : ∀ x b, ¬ b.Other → (b ∈ c' x ↔ b ∈ c x)) : Once c' H := by
  have e1 := fun x μ => hc x (.recd μ) id
  have e2 := fun x μ y => hc x (.send μ y) id
  have e3 := fun x r => hc x (.busy r) id
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := O
  constructor <;> simp only [Passed, e1, e2, e3] <;> assumption

theorem PRun.once (wf : S.WF) (r : PRun S) (n : ℕ) : Once (r.state n).conf (r.hist n) := by
  induction n with
  | zero => rw [r.init]; exact Once.initial
  | succ n O =>
    obtain ⟨h, K⟩ := r.facts wf n
    show Once _ ((r.hist n).after _ (r.label n))
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact O
    | some l =>
      have hs := r.step n l hl
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | will => exact O
      | unwill => exact O
      | join =>
        refine O.other ?_
        intro y b hb
        simp only [Function.update_apply]
        split
        · subst_vars; cases b <;> simp_all [PAtom.Other]
        · rfl
      | meet =>
        refine O.other ?_
        intro y b hb
        simp only [Function.update_apply]
        split
        · subst_vars; cases b <;> simp_all [PAtom.Other]
        · rfl
      | create =>
        refine O.other ?_
        intro y b hb
        cases b <;> simp_all [PAtom.Other]
      | communicate hxy _ _ hm => exact O.communicate h K hxy hm
      | loc _ hf =>
        rw [Hist.after_loc h hf]
        exact O.loc h K hf

set_option maxHeartbeats 0 in
/-- "An agent has a message to send to an agent at most once": an act adds a message to send that
its agent does not have to send. -/
theorem PReach.send_new (wf : S.WF) {s : PState Ag Atom Vol A} (h : PReach S s) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (s.conf x) l D N) {μ : Msg Ag A}
    {y : Ag} (hN : .send μ y ∈ N) : .send μ y ∉ s.conf x := by
  obtain ⟨r, n, rfl, -⟩ := h.run
  obtain ⟨h, K⟩ := r.facts wf n
  have O := r.once wf n
  generalize r.hist n = H at *
  generalize (r.state n).conf = c at *
  intro hc
  have a1 := h.rec_att; have a2 := h.send_att
  have hcr : ∀ g, x ∈ S.voters g → S.conflict g g x := fun g => wf.conflict_refl
  have a8 := h.commit_send; have a9 := h.abort_send; have a4 := h.busy_rec
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := O
  cases hf
  case attempt g k a hp hw hg hfr hfi =>
    simp at hN
    obtain ⟨z, hz, hne, rfl, rfl⟩ := hN
    have := (h.atts_prop _ _ _ _ (h.send_att _ _ _ _ hc).1 hp).1
    simp only at this
    omega
  all_goals clear h K; simp only [Passed, Free] at *; simp at hN <;> grind
