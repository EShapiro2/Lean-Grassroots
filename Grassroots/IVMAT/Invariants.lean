/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters):
Lemma (Invariants).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Protocol

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

abbrev PConf (Ag Atom Vol A : Type) := Ag → PLoc Ag Atom Vol A

/-- What the run has done up to a state: the attempts, each with its act, the attempts that were
committed, and the attempts that were aborted or cancelled. -/
structure Hist (Ag A : Type) where
  atts : Set (Att Ag × A)
  com : Set (Att Ag)
  abt : Set (Att Ag)

/-- The invariants of the atoms of the protocol: items 1, 2 and 6 of Lemma (Invariants), with the
facts of the messages from which their proof has them. -/
structure Inv [LinearOrder Ag] (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) (H : Hist Ag A) : Prop where
  count_unique : ∀ x k k', .count k ∈ c x → .count k' ∈ c x → k = k'
  tick_unique : ∀ x k k', .tick k ∈ c x → .tick k' ∈ c x → k = k'
  asked_le : ∀ x k a g, .asked k a g ∈ c x → ∃ n, .count n ∈ c x ∧ k ≤ n
  asked_unique : ∀ x k a g a' g', .asked k a g ∈ c x → .asked k a' g' ∈ c x → a = a' ∧ g = g'
  asked_act : ∀ x k a k' a' g, .asked k a g ∈ c x → .asked k' a' g ∈ c x → k = k'
  asked_voter : ∀ x k a g, .asked k a g ∈ c x → x ∈ S.voters g
  asked_proposer : ∀ x k a g, .asked k a g ∈ c x → IsProposer S g x
  atts_fun : ∀ e g g', (e, g) ∈ H.atts → (e, g') ∈ H.atts → g = g'
  atts_pos : ∀ e g, (e, g) ∈ H.atts → 1 ≤ e.try_
  atts_voter : ∀ e g, (e, g) ∈ H.atts → e.by_ ∈ S.voters g
  atts_le : ∀ e g, (e, g) ∈ H.atts → ∃ n, .count n ∈ c e.by_ ∧ e.num ≤ n
  atts_asked : ∀ e g a g', (e, g) ∈ H.atts → .asked e.num a g' ∈ c e.by_ → e.try_ ≤ a ∧ g' = g
  dec_atts : ∀ e, e ∈ H.com ∨ e ∈ H.abt → ∃ g, (e, g) ∈ H.atts
  dec_once : ∀ e, e ∈ H.com → e ∉ H.abt
  sent_ok : ∀ x e y, .sent e y ∈ c x → x = e.by_ ∧
    (∃ g, .asked e.num e.try_ g ∈ c x ∧ (e, g) ∈ H.atts ∧ y ∈ S.voters g) ∧ e ∉ H.com ∧ e ∉ H.abt
  waits_ok : ∀ x e y, .waits e y ∈ c x → x = e.by_ ∧ (∃ g, .asked e.num e.try_ g ∈ c x) ∧ e ∈ H.abt
  waits_unique : ∀ x e y y', .waits e y ∈ c x → .waits e y' ∈ c x → y = y'
  att_rec : ∀ x e g, .recd (.att e g) ∈ c x → (e, g) ∈ H.atts ∧ x ∈ S.voters g ∧
    (x = e.by_ → .sent e x ∈ c x)
  att_send : ∀ x e g y, .send (.att e g) y ∈ c x → (e, g) ∈ H.atts ∧ y ∈ S.voters g ∧ y ≠ e.by_
  line_ok : ∀ x e g m, .line e g m ∈ c x → (e, g) ∈ H.atts ∧ x ∈ S.voters g ∧
    (x = e.by_ → .sent e x ∈ c x) ∧ ∃ t, .tick t ∈ c x ∧ m < t
  line_place : ∀ x e g e' g' m, .line e g m ∈ c x → .line e' g' m ∈ c x → e = e'
  busy_line : ∀ x e g b, .busy e g b ∈ c x → b = bindOf S g x e ∧ ∃ m, .line e g m ∈ c x ∧ IsFirst S g x (c x) m
  yes_rec : ∀ x e y, .recd (.yes e y) ∈ c x → x = e.by_ ∧ ∃ g, (e, g) ∈ H.atts ∧ y ∈ S.voters g ∧
    (e ∈ H.com ∨ e ∈ H.abt ∨ ∃ b, .busy e g b ∈ c y)
  yes_send : ∀ x e y z, .send (.yes e y) z ∈ c x → z = e.by_ ∧ ∃ g, (e, g) ∈ H.atts ∧ y ∈ S.voters g ∧
    (e ∈ H.com ∨ e ∈ H.abt ∨ ∃ b, .busy e g b ∈ c y)
  commit_rec : ∀ x e g, .recd (.commit e g) ∈ c x → (e, g) ∈ H.atts ∧ e ∈ H.com ∧ x ∈ S.parts g ∧ x ≠ e.by_ ∧
    (x ∈ S.voters g → ∃ b, .busy e g b ∈ c x) ∧ ∀ y, .send (.commit e g) x ∉ c y
  commit_send : ∀ x e g y, .send (.commit e g) x ∈ c y → y = e.by_ ∧
    (e, g) ∈ H.atts ∧ e ∈ H.com ∧ x ∈ S.parts g ∧ x ≠ e.by_ ∧ (x ∈ S.voters g → ∃ b, .busy e g b ∈ c x)
  abort_rec : ∀ x e, .recd (.abort e) ∈ c x → e ∈ H.abt
  abort_send : ∀ x e y, .send (.abort e) x ∈ c y → e ∈ H.abt
  retry_rec : ∀ x e, .recd (.retry e) ∈ c x → e ∈ H.abt
  retry_send : ∀ x e y, .send (.retry e) x ∈ c y → e ∈ H.abt

/-- What the run has done after a transition of `x`, from the local state `s`, that adds `N`. -/
def Hist.next (H : Hist Ag A) (x : Ag) (s N : PLoc Ag Atom Vol A) : Rule Ag Vol A → Hist Ag A
  | .attempt _ _ => { H with atts := H.atts ∪ {q | q.1.by_ = x ∧ .asked q.1.num q.1.try_ q.2 ∈ N} }
  | .commit e _ => { H with com := insert e H.com }
  | .abort e _ => { H with abt := insert e H.abt }
  | .cancel k _ | .giveUp k _ => { H with abt := H.abt ∪ {e | e.by_ = x ∧ e.num = k ∧ ∃ y, .sent e y ∈ s} }
  | _ => H

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem IsProposer.voter (wf : S.WF) {g : A} {p : Ag} (h : IsProposer S g p) : p ∈ S.voters g := by
  rcases h with h | ⟨h, h'⟩
  · exact wf.guards_voters g h.1
  · exact h' ▸ wf.proposer_voter g h

theorem mem_upd {x y : Ag} {D N : PLoc Ag Atom Vol A} {b : PAtom Ag Atom Vol A} :
    b ∈ Function.update c x ((c x \ D) ∪ N) y ↔
      (y = x ∧ (b ∈ c x ∧ b ∉ D ∨ b ∈ N)) ∨ (y ≠ x ∧ b ∈ c y) := by
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- The attempt of a request that is open, or for whose voter the proposer waits. -/
theorem Inv.key (h : Inv S c H) (x : Ag) : ∀ k a g e y, .asked k a g ∈ c x → (.sent e y ∈ c x ∨ .waits e y ∈ c x) →
    e.num = k → e = ⟨x, k, a⟩ := by
  rintro k a g e y h1 h2 rfl
  rcases h2 with h2 | h2
  · obtain ⟨h3, ⟨g', h4, -⟩, -⟩ := h.sent_ok _ _ _ h2
    exact Att.ext h3.symm rfl (h.asked_unique _ _ _ _ _ _ h4 h1).1
  · obtain ⟨h3, ⟨g', h4⟩, -⟩ := h.waits_ok _ _ _ h2
    exact Att.ext h3.symm rfl (h.asked_unique _ _ _ _ _ _ h4 h1).1

/-- An attempt of its own that an agent agreed to is open. -/
theorem Inv.own (h : Inv S c H) (x : Ag) : ∀ e g b, .busy e g b ∈ c x → x = e.by_ →
    .sent e x ∈ c x ∧ (e, g) ∈ H.atts ∧ e ∉ H.com ∧ e ∉ H.abt := by
  intro e g b h1 h2
  obtain ⟨-, m, h3, -⟩ := h.busy_line _ _ _ _ h1
  obtain ⟨h4, -, h5, -⟩ := h.line_ok _ _ _ _ h3
  exact ⟨h5 h2, h4, (h.sent_ok _ _ _ (h5 h2)).2.2⟩

/-- An atom that the invariants are not of. -/
def PAtom.Other : PAtom Ag Atom Vol A → Prop
  | .joined | .willing _ | .met _ | .started _ | .maker _ => True
  | _ => False

/-- Atoms of other kinds may be added. -/
theorem Inv.other (h : Inv S c H) {c' : PConf Ag Atom Vol A}
    (hc : ∀ x b, ¬ b.Other → (b ∈ c' x ↔ b ∈ c x)) : Inv S c' H := by
  have e1 := fun x k => hc x (.count k) id
  have e2 := fun x k => hc x (.tick k) id
  have e3 := fun x k a g => hc x (.asked k a g) id
  have e4 := fun x e y => hc x (.sent e y) id
  have e5 := fun x e y => hc x (.waits e y) id
  have e6 := fun x μ => hc x (.recd μ) id
  have e7 := fun x μ y => hc x (.send μ y) id
  have e8 := fun x e g m => hc x (.line e g m) id
  have e9 := fun x e g b => hc x (.busy e g b) id
  clear hc
  constructor <;> (try simp only [IsFirst, e1, e2, e3, e4, e5, e6, e7, e8, e9])
  · exact h.count_unique
  · exact h.tick_unique
  · exact h.asked_le
  · exact h.asked_unique
  · exact h.asked_act
  · exact h.asked_voter
  · exact h.asked_proposer
  · exact h.atts_fun
  · exact h.atts_pos
  · exact h.atts_voter
  · exact h.atts_le
  · exact h.atts_asked
  · exact h.dec_atts
  · exact h.dec_once
  · exact h.sent_ok
  · exact h.waits_ok
  · exact h.waits_unique
  · exact h.att_rec
  · exact h.att_send
  · exact h.line_ok
  · exact h.line_place
  · exact h.busy_line
  · exact h.yes_rec
  · exact h.yes_send
  · exact h.commit_rec
  · exact h.commit_send
  · exact h.abort_rec
  · exact h.abort_send
  · exact h.retry_rec
  · exact h.retry_send

/-- The proof of each invariant after a transition, from the invariants that it needs. -/
macro "inv_tac" h:ident : tactic => `(tactic| (
  constructor
  case' count_unique =>
    have h0 := ($h).count_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' tick_unique =>
    have h0 := ($h).tick_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' asked_le =>
    have h0 := ($h).asked_le; have h1 := ($h).count_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' asked_unique =>
    have h0 := ($h).asked_unique; have h1 := ($h).count_unique; have h2 := ($h).asked_le; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' asked_act =>
    have h0 := ($h).asked_act; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' asked_voter =>
    have h0 := ($h).asked_voter; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' asked_proposer =>
    have h0 := ($h).asked_proposer; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_fun =>
    have h0 := ($h).atts_fun; have h1 := ($h).atts_asked; have h2 := ($h).asked_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_pos =>
    have h0 := ($h).atts_pos; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_voter =>
    have h0 := ($h).atts_voter; have h1 := ($h).asked_voter; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_le =>
    have h0 := ($h).atts_le; have h1 := ($h).asked_le; have h2 := ($h).count_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_asked =>
    have h0 := ($h).atts_asked; have h1 := ($h).asked_unique; have h2 := ($h).atts_le; have h3 := ($h).count_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' dec_atts =>
    have h0 := ($h).dec_atts; have h1 := ($h).sent_ok; have h2 := ($h).busy_line; have h3 := ($h).line_ok; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' dec_once =>
    have h0 := ($h).dec_once; have h1 := ($h).sent_ok; have h2 := ($h).busy_line; have h3 := ($h).line_ok; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' sent_ok =>
    have h0 := ($h).sent_ok; have h1 := ($h).asked_unique; have h2 := ($h).atts_asked; have h3 := ($h).dec_atts; have h4 := ($h).waits_ok; have h5 := ($h).atts_pos; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' waits_ok =>
    have h0 := ($h).waits_ok; have h1 := ($h).waits_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' waits_unique =>
    have h0 := ($h).waits_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' att_rec =>
    have h0 := ($h).att_rec; have h1 := ($h).sent_ok; have h2 := ($h).asked_unique; have h3 := ($h).atts_fun; have h4 := ($h).atts_asked; have h5 := ($h).waits_ok; have h6 := ($h).atts_pos; have h7 := ($h).dec_atts; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' att_send =>
    have h0 := ($h).att_send; have h1 := ($h).sent_ok; have h2 := ($h).asked_unique; have h3 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' line_ok =>
    have h0 := ($h).line_ok; have h1 := ($h).att_rec; have h2 := ($h).tick_unique; have h3 := ($h).waits_ok; have h4 := ($h).sent_ok; have h5 := ($h).atts_pos; have h6 := ($h).dec_atts; have h7 := ($h).asked_unique; have h8 := ($h).atts_asked; have h9 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' line_place =>
    have h0 := ($h).line_place; have h1 := ($h).line_ok; have h2 := ($h).tick_unique; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' busy_line =>
    have h0 := ($h).busy_line; have h1 := ($h).line_ok; have h2 := ($h).tick_unique; have h3 := ($h).line_place; have h4 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' yes_rec =>
    have h0 := ($h).yes_rec; have h1 := ($h).line_ok; have h2 := ($h).atts_fun; have h3 := ($h).commit_rec; have h4 := ($h).abort_rec; have h5 := ($h).sent_ok; have h6 := ($h).waits_ok; have h7 := ($h).busy_line; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' yes_send =>
    have h0 := ($h).yes_send; have h1 := ($h).line_ok; have h2 := ($h).atts_fun; have h3 := ($h).commit_rec; have h4 := ($h).abort_rec; have h5 := ($h).sent_ok; have h6 := ($h).waits_ok; have h7 := ($h).busy_line; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' commit_rec =>
    have h0 := ($h).commit_rec; have h1 := ($h).atts_fun; have h2 := ($h).dec_once; have h3 := ($h).abort_rec; have h4 := ($h).line_ok; have h5 := ($h).busy_line; have h6 := ($h).sent_ok; have h7 := ($h).commit_send; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' commit_send =>
    have h0 := ($h).commit_send; have h1 := ($h).atts_fun; have h2 := ($h).dec_once; have h3 := ($h).abort_rec; have h4 := ($h).line_ok; have h5 := ($h).busy_line; have h6 := ($h).sent_ok; have h7 := ($h).commit_rec; have h8 := ($h).yes_rec; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' abort_rec =>
    have h0 := ($h).abort_rec; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' abort_send =>
    have h0 := ($h).abort_send; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' retry_rec =>
    have h0 := ($h).retry_rec; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' retry_send =>
    have h0 := ($h).retry_send; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, IsFirst, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 20) | skip
  ))

theorem mem_comm {x y z : Ag} (hxy : x ≠ y) {μ : Msg Ag A} {b : PAtom Ag Atom Vol A} :
    b ∈ Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)) z ↔
      (z = y ∧ (b = .recd μ ∨ b ∈ c y)) ∨ (z = x ∧ b ∈ c x ∧ b ≠ .send μ y) ∨
        (z ≠ x ∧ z ≠ y ∧ b ∈ c z) := by
  by_cases h : z = y
  · subst h; simp [Ne.symm hxy]
  · by_cases h' : z = x
    · subst h'; simp [h]
    · simp [h, h']

set_option maxHeartbeats 0 in
theorem Inv.communicate (h : Inv S c H) {x y : Ag} (hxy : x ≠ y) {μ : Msg Ag A}
    (hs : .send μ y ∈ c x) :
    Inv S (Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)))
      H := by
  constructor
  case count_unique =>
    have h0 := h.count_unique; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case tick_unique =>
    have h0 := h.tick_unique; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case asked_le =>
    have h0 := h.asked_le; have h1 := h.count_unique; have h2 := h.tick_unique; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case asked_unique =>
    have h0 := h.asked_unique; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case asked_act =>
    have h0 := h.asked_act; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case asked_voter =>
    have h0 := h.asked_voter; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case asked_proposer =>
    have h0 := h.asked_proposer; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case atts_fun =>
    have h0 := h.atts_fun; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case atts_pos =>
    have h0 := h.atts_pos; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case atts_voter =>
    have h0 := h.atts_voter; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case atts_le =>
    have h0 := h.atts_le; have h1 := h.count_unique; have h2 := h.tick_unique; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case atts_asked =>
    have h0 := h.atts_asked; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case dec_atts =>
    have h0 := h.dec_atts; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case dec_once =>
    have h0 := h.dec_once; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case sent_ok =>
    have h0 := h.sent_ok; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case waits_ok =>
    have h0 := h.waits_ok; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case waits_unique =>
    have h0 := h.waits_unique; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case att_rec =>
    have h0 := h.att_rec; have h1 := h.att_send; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case att_send =>
    have h0 := h.att_send; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case line_ok =>
    have h0 := h.line_ok; have h1 := h.count_unique; have h2 := h.tick_unique; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case line_place =>
    have h0 := h.line_place; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case busy_line =>
    have h0 := h.busy_line; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case yes_rec =>
    have h0 := h.yes_rec; have h1 := h.yes_send; have h2 := h.line_ok; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case yes_send =>
    have h0 := h.yes_send; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case commit_rec =>
    have h0 := h.commit_rec; have h1 := h.commit_send; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case commit_send =>
    have h0 := h.commit_send; have h1 := h.commit_rec; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case abort_rec =>
    have h0 := h.abort_rec; have h1 := h.abort_send; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case abort_send =>
    have h0 := h.abort_send; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case retry_rec =>
    have h0 := h.retry_rec; have h1 := h.retry_send; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind
  case retry_send =>
    have h0 := h.retry_send; clear h; intros; (try simp only [mem_comm hxy, IsFirst] at *); grind

set_option maxHeartbeats 0 in
theorem Inv.willing (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.willing i) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.willing i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.withdraw (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.withdraw i) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.withdraw i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.ask (wf : S.WF) (h : Inv S c H) {x : Ag} (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.ask g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.ask g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf with
  | @ask g k hp _ hc hw hi hr =>
  have le1 : ∀ k' a g, .asked k' a g ∈ c x → k' ≤ k := fun k' a g hh => by
    obtain ⟨n, hn, hle⟩ := h.asked_le _ _ _ _ hh
    rcases hc with hc | ⟨-, hc⟩
    · exact h.count_unique _ _ _ hc hn ▸ hle
    · exact absurd hn (hc n)
  have le2 : ∀ e g, (e, g) ∈ H.atts → e.by_ = x → e.num ≤ k := fun e g hh hx => by
    obtain ⟨n, hn, hle⟩ := h.atts_le _ _ hh
    rw [hx] at hn
    rcases hc with hc | ⟨-, hc⟩
    · exact h.count_unique _ _ _ hc hn ▸ hle
    · exact absurd hn (hc n)
  clear hw hr
  inv_tac h
  case asked_le =>
    rename_i y k' a g' hq
    rcases hq with ⟨rfl, hq | hq⟩ | ⟨hy, hq⟩
    · exact ⟨k + 1, .inl ⟨rfl, .inr rfl⟩, by have := le1 _ _ _ hq; omega⟩
    · exact ⟨k + 1, .inl ⟨rfl, .inr rfl⟩, by omega⟩
    · obtain ⟨n, hn, hle⟩ := h.asked_le _ _ _ _ hq
      exact ⟨n, .inr ⟨hy, hn⟩, hle⟩
  case atts_le =>
    rename_i e g' hq
    by_cases hy : e.by_ = x
    · exact ⟨k + 1, .inl ⟨hy, .inr rfl⟩, by have := le2 _ _ hq hy; omega⟩
    · obtain ⟨n, hn, hle⟩ := h.atts_le _ _ hq
      exact ⟨n, .inr ⟨hy, hn⟩, hle⟩

set_option maxHeartbeats 0 in
theorem Inv.consent (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.consent e g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.consent e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.cancel (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.cancel k g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.cancel k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  have key := h.key x; have own := h.own x
  cases hf <;> (try simp only [IsAt] at *) <;> inv_tac h
  all_goals
    rename_i y' e z' hq
    rcases hq with ⟨rfl, hq, hne⟩ | ⟨hy, hq⟩
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      exact ⟨h1, ⟨g', .inl ⟨rfl, h2, fun h4 h5 _ => hne (Att.ext h1.symm h4 h5)⟩⟩, .inl h3⟩
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      exact ⟨h1, ⟨g', .inr ⟨hy, h2⟩⟩, .inl h3⟩

set_option maxHeartbeats 0 in
theorem Inv.giveUp (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.giveUp k g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.giveUp k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  have key := h.key x; have own := h.own x
  cases hf <;> (try simp only [IsAt] at *) <;> inv_tac h
  all_goals
    rename_i y' e z' hq
    rcases hq with ⟨rfl, hq, hne⟩ | ⟨hy, hq⟩
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      exact ⟨h1, ⟨g', .inl ⟨rfl, h2, fun h4 h5 _ => hne (Att.ext h1.symm h4 h5)⟩⟩, .inl h3⟩
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      exact ⟨h1, ⟨g', .inr ⟨hy, h2⟩⟩, .inl h3⟩

set_option maxHeartbeats 0 in
theorem Inv.attempt (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.attempt k g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.attempt k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  have key := h.key x; have own := h.own x
  cases hf with
  | @attempt g k y hp hw hr hy =>
  have a := 0
  have new : ∀ g', ((⟨x, k, 1⟩ : Att Ag), g') ∉ H.atts := fun g' hh => by
    have := (h.atts_asked _ _ _ _ hh hp).1
    simp only at this
    omega
  have hy := hy.1
  clear hw
  rcases eq_or_ne y x with rfl | hyx <;> [simp only [sendTo, ite_true]; simp only [sendTo, ite_eq_right hyx]] <;> inv_tac h
  all_goals
    rename_i y' e z' hq
    rcases hq with ⟨rfl, hq⟩ | ⟨hy, hq⟩
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      refine ⟨h1, ⟨g', .inl ⟨rfl, .inl ⟨h2, fun h4 h5 _ => ?_⟩⟩⟩, h3⟩
      obtain ⟨g'', h6⟩ := h.dec_atts _ (.inr h3)
      have := h.atts_pos _ _ h6
      omega
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      exact ⟨h1, ⟨g', .inr ⟨hy, h2⟩⟩, h3⟩
  | @attemptNext g k a y z hp hw _ hz hr hy =>
  have new : ∀ g', ((⟨x, k, a + 1⟩ : Att Ag), g') ∉ H.atts := fun g' hh => by
    have := (h.atts_asked _ _ _ _ hh hp).1
    simp only at this
    omega
  have hy := hy.1
  clear hw
  rcases eq_or_ne y x with rfl | hyx <;> [simp only [sendTo, ite_true]; simp only [sendTo, ite_eq_right hyx]] <;> inv_tac h
  all_goals
    rename_i y' e z' hq
    rcases hq with ⟨rfl, hq, hne⟩ | ⟨hy, hq⟩
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      refine ⟨h1, ⟨g', .inl ⟨rfl, .inl ⟨h2, fun h4 h5 _ => ?_⟩⟩⟩, h3⟩
      have he : e = ⟨_, k, a⟩ := Att.ext h1.symm h4 h5
      exact hne he (h.waits_unique _ _ _ _ (he ▸ hq) hz)
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      exact ⟨h1, ⟨g', .inr ⟨hy, h2⟩⟩, h3⟩
  | @attemptOn g k a y z hp hw _ hs hr hy hn =>
  have hy := hy.1
  clear hw
  rcases eq_or_ne z x with rfl | hyx <;> [simp only [sendTo, ite_true]; simp only [sendTo, ite_eq_right hyx]] <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.lineUp (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.lineUp e) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.lineUp e)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf with
  | @lineUp g e m hx ha ht =>
  have le1 : ∀ e' g' m', .line e' g' m' ∈ c x → m' < m := fun e' g' m' hh => by
    obtain ⟨-, -, -, t, h1, h2⟩ := h.line_ok _ _ _ _ hh
    rcases ht with ht | ⟨-, ht⟩
    · exact h.tick_unique _ _ _ ht h1 ▸ h2
    · exact absurd h1 (ht t)
  inv_tac h
  case line_ok =>
    rename_i y e' g' m' hq
    rcases hq with ⟨rfl, hq | ⟨rfl, rfl, rfl⟩⟩ | ⟨hy, hq⟩
    · obtain ⟨h1, h2, h3, -⟩ := h.line_ok _ _ _ _ hq
      exact ⟨h1, h2, fun hh => .inl ⟨rfl, h3 hh⟩, m + 1, .inl ⟨rfl, .inr rfl⟩, by have := le1 _ _ _ hq; omega⟩
    · obtain ⟨h1, h2, h3⟩ := h.att_rec _ _ _ ha
      exact ⟨h1, h2, fun hh => .inl ⟨rfl, h3 hh⟩, _, .inl ⟨rfl, .inr rfl⟩, by omega⟩
    · obtain ⟨h1, h2, h3, t, h4, h5⟩ := h.line_ok _ _ _ _ hq
      exact ⟨h1, h2, fun hh => .inr ⟨hy, h3 hh⟩, t, .inr ⟨hy, h4⟩, h5⟩

set_option maxHeartbeats 0 in
theorem Inv.voteYes (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteYes e g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.voteYes e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.voteNo (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteNo e) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.voteNo e)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.commit (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.commit e g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.commit e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  have key := h.key x; have own := h.own x
  cases hf <;> inv_tac h
  all_goals
    rename_i y' e z' hq
    rcases hq with ⟨rfl, hq, hne⟩ | ⟨hy, hq⟩
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      exact ⟨h1, ⟨g', .inl ⟨rfl, h2, fun h4 h5 _ => hne (Att.ext h1.symm h4 h5)⟩⟩, h3⟩
    · obtain ⟨h1, ⟨g', h2⟩, h3⟩ := h.waits_ok _ _ _ hq
      exact ⟨h1, ⟨g', .inr ⟨hy, h2⟩⟩, h3⟩

set_option maxHeartbeats 0 in
theorem Inv.abort (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.abort e g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.abort e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.closeCommit (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeCommit e g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.closeCommit e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.closeAbort (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeAbort e) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.closeAbort e)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.closeRetry (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeRetry e) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.closeRetry e)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.closeCancel (wf : S.WF) (h : Inv S c H) {x : Ag} (p : Ag) (k : ℕ)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeCancel p k) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.closeCancel p k)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.clear (wf : S.WF) (h : Inv S c H) {x : Ag} (μ : Msg Ag A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.clear μ) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.clear μ)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> inv_tac h

theorem Inv.initial : Inv S (fun _ => ∅) (⟨∅, ∅, ∅⟩ : Hist Ag A) := by
  constructor <;> simp

theorem Inv.loc (wf : S.WF) (h : Inv S c H) {x : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N l) := by
  cases l
  case willing => exact h.willing wf _ hf
  case withdraw => exact h.withdraw wf _ hf
  case ask => exact h.ask wf _ hf
  case consent => exact h.consent wf _ _ hf
  case cancel => exact h.cancel wf _ _ hf
  case giveUp => exact h.giveUp wf _ _ hf
  case attempt => exact h.attempt wf _ _ hf
  case lineUp => exact h.lineUp wf _ hf
  case voteYes => exact h.voteYes wf _ _ hf
  case voteNo => exact h.voteNo wf _ hf
  case commit => exact h.commit wf _ _ hf
  case abort => exact h.abort wf _ _ hf
  case closeCommit => exact h.closeCommit wf _ _ hf
  case closeAbort => exact h.closeAbort wf _ hf
  case closeRetry => exact h.closeRetry wf _ hf
  case closeCancel => exact h.closeCancel wf _ _ hf
  case clear => exact h.clear wf _ hf

/-- Each transition keeps the invariants. -/
theorem Inv.step (wf : S.WF) {s s' : PState Ag Atom Vol A} {l : PLabel Ag Vol A}
    (h : Inv S s.conf H) (hs : PStep S s l s') : ∃ H', Inv S s'.conf H' := by
  cases hs with
  | will => exact ⟨H, h⟩
  | unwill => exact ⟨H, h⟩
  | join =>
    refine ⟨H, h.other fun y b hb => ?_⟩
    simp only [Function.update_apply]
    split
    · subst_vars; cases b <;> simp_all [PAtom.Other]
    · rfl
  | meet =>
    refine ⟨H, h.other fun y b hb => ?_⟩
    simp only [Function.update_apply]
    split
    · subst_vars; cases b <;> simp_all [PAtom.Other]
    · rfl
  | create =>
    refine ⟨H, h.other fun y b hb => ?_⟩
    cases b <;> simp_all [PAtom.Other]
  | communicate hxy _ _ hm => exact ⟨H, h.communicate hxy hm⟩
  | loc _ hf => exact ⟨_, h.loc wf hf⟩

/-- Lemma (Invariants), items 1, 2 and 6. -/
theorem PReach.inv (wf : S.WF) {s : PState Ag Atom Vol A} (h : PReach S s) :
    ∃ H, Inv S s.conf H := by
  induction h with
  | init => exact ⟨_, Inv.initial⟩
  | step _ hs ih => obtain ⟨H, hi⟩ := ih; exact hi.step wf hs

end Grassroots.IVMAT
