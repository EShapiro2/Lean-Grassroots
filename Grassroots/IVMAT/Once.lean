/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4, from the proof of Lemma (Termination): an agent
has a message to send to an agent at most once.  Section 9 needs it: a message that is read is then not still to be sent.
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex and sections/proofs.tex.
-/
import Grassroots.IVMAT.RequestsRun
import Grassroots.IVMAT.Quiet

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- What an agent that has a message to send has done with the attempt or the request. -/
structure Once [LinearOrder Ag] (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) (H : Hist Ag A) : Prop where
  yes_from : ∀ x e y z, .send (.yes e y) z ∈ c x → x = y
  yes_sent : ∀ e y z, .send (.yes e y) z ∈ c y → .sent e y ∈ c e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt
  yes_att : ∀ e y z, .send (.yes e y) z ∈ c y → (∀ g, .recd (.att e g) ∉ c y) ∧ ∀ g, .send (.att e g) y ∉ c e.by_
  yes_busy : ∀ e y z g m, .send (.yes e y) z ∈ c y → .line e g m ∈ c y → ∃ b, .busy e g b ∈ c y
  again_free : ∀ y e g, .again e g ∈ c y → e ∈ H.abt ∧ (∀ g, .recd (.att e g) ∉ c y) ∧ (∀ g m, .line e g m ∉ c y) ∧ (∀ g, .voted e g ∉ c y) ∧
    (∀ g, .send (.att e g) y ∉ c e.by_) ∧ ∀ z, .send (.ready e y) z ∉ c y
  ready_free : ∀ e y z, e.try_ ≠ 0 → .send (.ready e y) z ∈ c y → e ∈ H.abt ∧ (∀ g, .recd (.att e g) ∉ c y) ∧ (∀ g m, .line e g m ∉ c y) ∧ (∀ g, .voted e g ∉ c y) ∧
    (∀ g, .send (.att e g) y ∉ c e.by_) ∧ ∀ g, .again e g ∉ c y
  ready_first : ∀ p k y z, .send (.ready ⟨p, k, 0⟩ y) z ∈ c y → .recd (.ready ⟨p, k, 0⟩ y) ∈ c y ∨ ∀ g, .recd (.req p k g) ∉ c y ∧ .send (.req p k g) y ∉ c p
  cancel_from : ∀ x p k g z, .send (.cancel p k g) z ∈ c x → x = p
  com_cancel : ∀ p k a y g, (⟨p, k, a⟩ : Att Ag) ∈ H.com → .send (.cancel p k g) y ∉ c p ∧ .recd (.cancel p k g) ∉ c y
  cancel_act : ∀ p k g g' y y', .recd (.cancel p k g) ∈ c y ∨ .send (.cancel p k g) y ∈ c p → .recd (.req p k g') ∈ c y' ∨ .send (.req p k g') y' ∈ c p → g = g'

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem Once.initial : Once S (fun _ => ∅) (⟨∅, ∅, ∅⟩ : Hist Ag A) := by
  constructor <;> simp
set_option maxHeartbeats 1000000 in
theorem Once.loc_yes_from (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ x e y z, .send (.yes e y) z ∈ (Function.update c u ((c u \ D) ∪ N)) x → x = y := by
  have w' := wf.guards_voters
  intro x e y z j1
  have i0 := O.yes_from x e y z
  clear O R K h wf
  (try simp only [mem_upd] at j1 ⊢)
  rcases eq_or_ne x u with h0 | h0 <;>
  (try simp only [h0, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_yes_sent (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ e y z, .send (.yes e y) z ∈ (Function.update c u ((c u \ D) ∪ N)) y → .sent e y ∈ (Function.update c u ((c u \ D) ∪ N)) e.by_ ∨ e ∈ (H.next u (c u) N l).com ∨ e ∈ (H.next u (c u) N l).abt := by
  have w' := wf.guards_voters
  intro e y z j1
  have i0 := O.yes_sent e y z
  have i1 := K.line_sent y e
  have i2 := h.sent_ok e.by_ e y
  clear O R K h wf
  (try simp only [mem_upd] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne e.by_ u with h1 | h1 <;>
  (try simp only [h0, h1, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_yes_att (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ e y z, .send (.yes e y) z ∈ (Function.update c u ((c u \ D) ∪ N)) y → (∀ g, .recd (.att e g) ∉ (Function.update c u ((c u \ D) ∪ N)) y) ∧ ∀ g, .send (.att e g) y ∉ (Function.update c u ((c u \ D) ∪ N)) e.by_ := by
  have w' := wf.guards_voters
  intro e y z j1
  have i0 := O.yes_att e y z
  have i1 := O.yes_sent e y z
  have i2 := fun x g => K.send_once x e g y
  have i3 := fun g => K.att_once y e g
  have i4 := fun g g' => h.atts_fun e g g'
  have i5 := fun y => h.sent_ok e.by_ e y
  have i6 := h.dec_atts e
  have i7 := fun g a' g' => h.atts_asked e g a' g'
  have i8 := O.yes_from u e y z
  clear O R K h wf
  (try simp only [mem_upd] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne e.by_ u with h1 | h1 <;>
  (try simp only [h0, h1, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_yes_busy (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ e y z g m, .send (.yes e y) z ∈ (Function.update c u ((c u \ D) ∪ N)) y → .line e g m ∈ (Function.update c u ((c u \ D) ∪ N)) y → ∃ b, .busy e g b ∈ (Function.update c u ((c u \ D) ∪ N)) y := by
  have w' := wf.guards_voters
  intro e y z g1 m j1 j2
  have i0 := O.yes_busy e y z g1 m
  have i1 := O.yes_att e y z
  have i2 := h.atts_fun e g1
  have i3 := h.line_ok y e g1 m
  have i4 := fun g' m' => h.line_ok y e g' m'
  have i5 := h.sent_ok e.by_ e y
  have i6 := K.line_once y e g1 m
  clear O R K h wf
  (try simp only [mem_upd] at j1 j2 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;>
  (try simp only [h0, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 j2 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_again_free (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ y e g, .again e g ∈ (Function.update c u ((c u \ D) ∪ N)) y → e ∈ (H.next u (c u) N l).abt ∧ (∀ g, .recd (.att e g) ∉ (Function.update c u ((c u \ D) ∪ N)) y) ∧ (∀ g m, .line e g m ∉ (Function.update c u ((c u \ D) ∪ N)) y) ∧ (∀ g, .voted e g ∉ (Function.update c u ((c u \ D) ∪ N)) y) ∧
    (∀ g, .send (.att e g) y ∉ (Function.update c u ((c u \ D) ∪ N)) e.by_) ∧ ∀ z, .send (.ready e y) z ∉ (Function.update c u ((c u \ D) ∪ N)) y := by
  have w' := wf.guards_voters
  intro y e g1 j1
  have i0 := fun g => O.again_free y e g
  have i1 := O.ready_free e y
  have i2 := h.retry_rec y e
  have i3 := fun g => K.att_once y e g
  have i4 := fun g m => K.line_once y e g m
  have i5 := fun x g1 => K.send_once x e g1 y
  have i6 := fun g => K.voted_ok y e g
  have i7 := fun g g' => h.atts_fun e g g'
  have i8 := fun g => R.again_ok y e g
  have i9 := fun y => h.sent_ok e.by_ e y
  have i10 := fun g => h.atts_pos e g
  have i11 := fun g a' g' => h.atts_asked e g a' g'
  have i12 := h.dec_atts e
  clear O R K h wf
  (try simp only [mem_upd] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne e.by_ u with h1 | h1 <;>
  (try simp only [h0, h1, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_ready_free (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ e y z, e.try_ ≠ 0 → .send (.ready e y) z ∈ (Function.update c u ((c u \ D) ∪ N)) y → e ∈ (H.next u (c u) N l).abt ∧ (∀ g, .recd (.att e g) ∉ (Function.update c u ((c u \ D) ∪ N)) y) ∧ (∀ g m, .line e g m ∉ (Function.update c u ((c u \ D) ∪ N)) y) ∧ (∀ g, .voted e g ∉ (Function.update c u ((c u \ D) ∪ N)) y) ∧
    (∀ g, .send (.att e g) y ∉ (Function.update c u ((c u \ D) ∪ N)) e.by_) ∧ ∀ g, .again e g ∉ (Function.update c u ((c u \ D) ∪ N)) y := by
  have w' := wf.guards_voters
  intro e y z j1 j2
  have i0 := fun z => O.ready_free e y z
  have i1 := fun g => O.again_free y e g
  have i2 := h.retry_rec y e
  have i3 := fun g => K.att_once y e g
  have i4 := fun g m => K.line_once y e g m
  have i5 := fun x g => K.send_once x e g y
  have i6 := fun g => K.voted_ok y e g
  have i7 := fun g g' => h.atts_fun e g g'
  have i8 := fun g => R.again_ok y e g
  have i9 := fun y => h.sent_ok e.by_ e y
  have i10 := fun g a' g' => h.atts_asked e g a' g'
  have i11 := h.dec_atts e
  clear O R K h wf
  (try simp only [mem_upd] at j1 j2 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne e.by_ u with h1 | h1 <;>
  (try simp only [h0, h1, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 j2 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_ready_first (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k y z, .send (.ready ⟨p, k, 0⟩ y) z ∈ (Function.update c u ((c u \ D) ∪ N)) y → .recd (.ready ⟨p, k, 0⟩ y) ∈ (Function.update c u ((c u \ D) ∪ N)) y ∨ ∀ g, .recd (.req p k g) ∉ (Function.update c u ((c u \ D) ∪ N)) y ∧ .send (.req p k g) y ∉ (Function.update c u ((c u \ D) ∪ N)) p := by
  have w' := wf.guards_voters
  intro p k y z j1
  have i0 := O.ready_first p k y z
  have i1 := R.ready_from y ⟨p, k, 0⟩ y z
  have i2 := fun q => R.ready_le y p k 0 y (Or.inl q)
  have i3 := fun z q => R.ready_le y p k 0 y (Or.inr ⟨z, q⟩)
  have i4 := fun n n' => h.count_unique p n n'
  have i5 := fun x g => R.req_ok x p k g y
  have i6 := fun g => R.rec_ok p k g y
  have i7 := fun g a g' => R.act_one p k g y a g'
  have i8 := fun g => R.ended p k g y
  have i9 := fun a => R.com_req p k a
  have i10 := fun a g => h.commit_rec y ⟨p, k, a⟩ g
  have i11 := fun a => O.com_cancel p k a y
  have i12 := fun g g' => O.cancel_act p k g g' y y
  have i13 := fun g => h.atts_pos ⟨p, k, 0⟩ g
  have i14 := fun g => R.again_ok y ⟨p, k, 0⟩ g
  have i15 := fun (e : Att Ag) g' (q : .recd (.commit e g') ∈ c y) (q1 : e.by_ = p) (q2 : e.num = k) => (show ((⟨p, k, e.try_⟩ : Att Ag), g') ∈ H.atts ∧ (⟨p, k, e.try_⟩ : Att Ag) ∈ H.com by subst q1 q2; exact ⟨(h.commit_rec y e g' q).1, (h.commit_rec y e g' q).2.1⟩)
  have l1 := fun (q : Cnt c p k) => q.le h
  have l2 : Cnt c p k → ∃ n, .count n ∈ c p := fun ⟨n, q, _⟩ => ⟨n, q⟩
  have l4 : ∀ n, .count n ∈ c p → _ → Cnt c p k := fun n q r => ⟨n, q, r⟩
  generalize Cnt c p k = Q0 at *
  clear O R K h wf
  (try simp only [mem_upd] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne p u with h1 | h1 <;>
  (try simp only [h0, h1, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_cancel_from (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ x p k g z, .send (.cancel p k g) z ∈ (Function.update c u ((c u \ D) ∪ N)) x → x = p := by
  have w' := wf.guards_voters
  intro x p k g1 z j1
  have i0 := O.cancel_from x p k g1 z
  clear O R K h wf
  (try simp only [mem_upd] at j1 ⊢)
  rcases eq_or_ne x u with h0 | h0 <;>
  (try simp only [h0, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_com_cancel (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k a y g, (⟨p, k, a⟩ : Att Ag) ∈ (H.next u (c u) N l).com → .send (.cancel p k g) y ∉ (Function.update c u ((c u \ D) ∪ N)) p ∧ .recd (.cancel p k g) ∉ (Function.update c u ((c u \ D) ∪ N)) y := by
  have w' := wf.guards_voters
  intro p k a y g1 j1
  have i0 := O.com_cancel p k a y g1
  have i1 := fun x q => R.cancel_ok x p k g1 (Or.inl q)
  have i2 := fun x z q => R.cancel_ok x p k g1 (Or.inr ⟨z, q⟩)
  have i3 := R.com_req p k a
  have i4 := O.cancel_from u p k g1 y
  have l1 := fun (q : Cnt c p k) => q.le h
  have l2 : Cnt c p k → ∃ n, .count n ∈ c p := fun ⟨n, q, _⟩ => ⟨n, q⟩
  have l4 : ∀ n, .count n ∈ c p → _ → Cnt c p k := fun n q r => ⟨n, q, r⟩
  generalize Cnt c p k = Q0 at *
  clear O R K h wf
  (try simp only [mem_upd] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne p u with h1 | h1 <;>
  (try simp only [h0, h1, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.loc_cancel_act (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k g g' y y', .recd (.cancel p k g) ∈ (Function.update c u ((c u \ D) ∪ N)) y ∨ .send (.cancel p k g) y ∈ (Function.update c u ((c u \ D) ∪ N)) p → .recd (.req p k g') ∈ (Function.update c u ((c u \ D) ∪ N)) y' ∨ .send (.req p k g') y' ∈ (Function.update c u ((c u \ D) ∪ N)) p → g = g' := by
  have w' := wf.guards_voters
  intro p k g1 g2 y y' j1 j2
  have i0 := O.cancel_act p k g1 g2 y y'
  have i1 := fun a => R.act_one p k g2 y' a g1
  have i2 := fun x q => R.cancel_ok x p k g1 (Or.inl q)
  have i3 := fun x z q => R.cancel_ok x p k g1 (Or.inr ⟨z, q⟩)
  have i4 := O.cancel_from u p k g1 y
  have i5 := fun x => R.req_ok x p k g2 y'
  have i6 := fun n n' => h.count_unique p n n'
  have l1 := fun (q : Cnt c p k) => q.le h
  have l2 : Cnt c p k → ∃ n, .count n ∈ c p := fun ⟨n, q, _⟩ => ⟨n, q⟩
  have l4 : ∀ n, .count n ∈ c p → _ → Cnt c p k := fun n q r => ⟨n, q, r⟩
  generalize Cnt c p k = Q0 at *
  clear O R K h wf
  (try simp only [mem_upd] at j1 j2 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y' u with h1 | h1 <;> rcases eq_or_ne p u with h2 | h2 <;>
  (try simp only [h0, h1, h2, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j1 j2 ⊢) <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_yes_from (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ x e y z, .send (.yes e y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x → x = y := by
  intro x e y z j1
  have i0 := O.yes_from x e y z
  clear O R K h
  (try simp only [mem_comm hxy] at j1 ⊢)
  rcases eq_or_ne x u with h0 | h0 <;> rcases eq_or_ne x v with h0' | h0' <;>
  (try simp [h0, h0', hxy, Ne.symm hxy] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_yes_sent (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ e y z, .send (.yes e y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → .sent e y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt := by
  intro e y z j1
  have i0 := O.yes_sent e y z
  have i1 := K.line_sent y e
  have i2 := h.sent_ok e.by_ e y
  clear O R K h
  (try simp only [mem_comm hxy] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;> rcases eq_or_ne e.by_ u with h1 | h1 <;> rcases eq_or_ne e.by_ v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_yes_att (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ e y z, .send (.yes e y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → (∀ g, .recd (.att e g) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y) ∧ ∀ g, .send (.att e g) y ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) e.by_ := by
  intro e y z j1
  have i0 := O.yes_att e y z
  have i1 := O.yes_sent e y z
  have i2 := fun x g => K.send_once x e g y
  have i3 := fun g => K.att_once y e g
  have i4 := fun g g' => h.atts_fun e g g'
  have i5 := fun y => h.sent_ok e.by_ e y
  have i6 := h.dec_atts e
  have i7 := fun g a' g' => h.atts_asked e g a' g'
  have i8 := O.yes_from u e y z
  clear O R K h
  (try simp only [mem_comm hxy] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;> rcases eq_or_ne e.by_ u with h1 | h1 <;> rcases eq_or_ne e.by_ v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_yes_busy (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ e y z g m, .send (.yes e y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → .line e g m ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → ∃ b, .busy e g b ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y := by
  intro e y z g1 m j1 j2
  have i0 := O.yes_busy e y z g1 m
  have i1 := O.yes_att e y z
  have i2 := h.atts_fun e g1
  have i3 := h.line_ok y e g1 m
  have i4 := fun g' m' => h.line_ok y e g' m'
  have i5 := h.sent_ok e.by_ e y
  have i6 := K.line_once y e g1 m
  clear O R K h
  (try simp only [mem_comm hxy] at j1 j2 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;>
  (try simp [h0, h0', hxy, Ne.symm hxy] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_again_free (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ y e g, .again e g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → e ∈ H.abt ∧ (∀ g, .recd (.att e g) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y) ∧ (∀ g m, .line e g m ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y) ∧ (∀ g, .voted e g ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y) ∧
    (∀ g, .send (.att e g) y ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) e.by_) ∧ ∀ z, .send (.ready e y) z ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y := by
  intro y e g1 j1
  have i0 := fun g => O.again_free y e g
  have i1 := O.ready_free e y
  have i2 := h.retry_rec y e
  have i3 := fun g => K.att_once y e g
  have i4 := fun g m => K.line_once y e g m
  have i5 := fun x g1 => K.send_once x e g1 y
  have i6 := fun g => K.voted_ok y e g
  have i7 := fun g g' => h.atts_fun e g g'
  have i8 := fun g => R.again_ok y e g
  have i9 := fun y => h.sent_ok e.by_ e y
  have i10 := fun g => h.atts_pos e g
  have i11 := fun g a' g' => h.atts_asked e g a' g'
  have i12 := h.dec_atts e
  clear O R K h
  (try simp only [mem_comm hxy] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;> rcases eq_or_ne e.by_ u with h1 | h1 <;> rcases eq_or_ne e.by_ v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_ready_free (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ e y z, e.try_ ≠ 0 → .send (.ready e y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → e ∈ H.abt ∧ (∀ g, .recd (.att e g) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y) ∧ (∀ g m, .line e g m ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y) ∧ (∀ g, .voted e g ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y) ∧
    (∀ g, .send (.att e g) y ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) e.by_) ∧ ∀ g, .again e g ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y := by
  intro e y z j1 j2
  have i0 := fun z => O.ready_free e y z
  have i1 := fun g => O.again_free y e g
  have i2 := h.retry_rec y e
  have i3 := fun g => K.att_once y e g
  have i4 := fun g m => K.line_once y e g m
  have i5 := fun x g => K.send_once x e g y
  have i6 := fun g => K.voted_ok y e g
  have i7 := fun g g' => h.atts_fun e g g'
  have i8 := fun g => R.again_ok y e g
  have i9 := fun y => h.sent_ok e.by_ e y
  have i10 := fun g a' g' => h.atts_asked e g a' g'
  have i11 := h.dec_atts e
  clear O R K h
  (try simp only [mem_comm hxy] at j1 j2 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;> rcases eq_or_ne e.by_ u with h1 | h1 <;> rcases eq_or_ne e.by_ v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_ready_first (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k y z, .send (.ready ⟨p, k, 0⟩ y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → .recd (.ready ⟨p, k, 0⟩ y) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∨ ∀ g, .recd (.req p k g) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∧ .send (.req p k g) y ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p := by
  intro p k y z j1
  have i0 := O.ready_first p k y z
  have i1 := R.ready_from y ⟨p, k, 0⟩ y z
  have i2 := fun q => R.ready_le y p k 0 y (Or.inl q)
  have i3 := fun z q => R.ready_le y p k 0 y (Or.inr ⟨z, q⟩)
  have i4 := fun n n' => h.count_unique p n n'
  have i5 := fun x g => R.req_ok x p k g y
  have i6 := fun g => R.rec_ok p k g y
  have i7 := fun g a g' => R.act_one p k g y a g'
  have i8 := fun g => R.ended p k g y
  have i9 := fun a => R.com_req p k a
  have i10 := fun a g => h.commit_rec y ⟨p, k, a⟩ g
  have i11 := fun a => O.com_cancel p k a y
  have i12 := fun g g' => O.cancel_act p k g g' y y
  have i13 := fun g => h.atts_pos ⟨p, k, 0⟩ g
  have i14 := fun g => R.again_ok y ⟨p, k, 0⟩ g
  have i15 := fun (e : Att Ag) g' (q : .recd (.commit e g') ∈ c y) (q1 : e.by_ = p) (q2 : e.num = k) => (show ((⟨p, k, e.try_⟩ : Att Ag), g') ∈ H.atts ∧ (⟨p, k, e.try_⟩ : Att Ag) ∈ H.com by subst q1 q2; exact ⟨(h.commit_rec y e g' q).1, (h.commit_rec y e g' q).2.1⟩)
  generalize Cnt c p k = Q0 at *
  clear O R K h
  (try simp only [mem_comm hxy] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;> rcases eq_or_ne p u with h1 | h1 <;> rcases eq_or_ne p v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_cancel_from (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ x p k g z, .send (.cancel p k g) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x → x = p := by
  intro x p k g1 z j1
  have i0 := O.cancel_from x p k g1 z
  clear O R K h
  (try simp only [mem_comm hxy] at j1 ⊢)
  rcases eq_or_ne x u with h0 | h0 <;> rcases eq_or_ne x v with h0' | h0' <;>
  (try simp [h0, h0', hxy, Ne.symm hxy] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_com_cancel (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k a y g, (⟨p, k, a⟩ : Att Ag) ∈ H.com → .send (.cancel p k g) y ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∧ .recd (.cancel p k g) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y := by
  intro p k a y g1 j1
  have i0 := O.com_cancel p k a y g1
  have i1 := fun x q => R.cancel_ok x p k g1 (Or.inl q)
  have i2 := fun x z q => R.cancel_ok x p k g1 (Or.inr ⟨z, q⟩)
  have i3 := R.com_req p k a
  have i4 := O.cancel_from u p k g1 y
  generalize Cnt c p k = Q0 at *
  clear O R K h
  (try simp only [mem_comm hxy] at j1 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;> rcases eq_or_ne p u with h1 | h1 <;> rcases eq_or_ne p v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Once.comm_cancel_act (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k g g' y y', .recd (.cancel p k g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∨ .send (.cancel p k g) y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p → .recd (.req p k g') ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y' ∨ .send (.req p k g') y' ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p → g = g' := by
  intro p k g1 g2 y y' j1 j2
  have i0 := O.cancel_act p k g1 g2 y y'
  have i1 := fun a => R.act_one p k g2 y' a g1
  have i2 := fun x q => R.cancel_ok x p k g1 (Or.inl q)
  have i3 := fun x z q => R.cancel_ok x p k g1 (Or.inr ⟨z, q⟩)
  have i4 := O.cancel_from u p k g1 y
  have i5 := fun x => R.req_ok x p k g2 y'
  have i6 := fun n n' => h.count_unique p n n'
  generalize Cnt c p k = Q0 at *
  clear O R K h
  (try simp only [mem_comm hxy] at j1 j2 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;> rcases eq_or_ne y' u with h1 | h1 <;> rcases eq_or_ne y' v with h1' | h1' <;> rcases eq_or_ne p u with h2 | h2 <;> rcases eq_or_ne p v with h2' | h2' <;>
  (try simp [h0, h0', h1, h1', h2, h2', hxy, Ne.symm hxy] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

theorem Once.loc (wf : S.WF) (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    Once S (Function.update c u ((c u \ D) ∪ N)) (H.next u (c u) N l) :=
  ⟨O.loc_yes_from wf R K h hf, O.loc_yes_sent wf R K h hf, O.loc_yes_att wf R K h hf, O.loc_yes_busy wf R K h hf, O.loc_again_free wf R K h hf, O.loc_ready_free wf R K h hf, O.loc_ready_first wf R K h hf, O.loc_cancel_from wf R K h hf, O.loc_com_cancel wf R K h hf, O.loc_cancel_act wf R K h hf⟩

theorem Once.communicate (O : Once S c H) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v)
    {μ : Msg Ag A} (hs : .send μ v ∈ c u) :
    Once S (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) H :=
  ⟨O.comm_yes_from R K h hxy hs, O.comm_yes_sent R K h hxy hs, O.comm_yes_att R K h hxy hs, O.comm_yes_busy R K h hxy hs, O.comm_again_free R K h hxy hs, O.comm_ready_free R K h hxy hs, O.comm_ready_first R K h hxy hs, O.comm_cancel_from R K h hxy hs, O.comm_com_cancel R K h hxy hs, O.comm_cancel_act R K h hxy hs⟩

theorem Once.other (O : Once S c H) {c' : PConf Ag Atom Vol A} (hc : ∀ x b, ¬ b.Other → (b ∈ c' x ↔ b ∈ c x)) :
    Once S c' H := by
  have e1 := fun x μ => hc x (.recd μ) id
  have e2 := fun x μ y => hc x (.send μ y) id
  have e3 := fun x e g b => hc x (.busy e g b) id
  have e4 := fun x e y => hc x (.sent e y) id
  have e5 := fun x e g m => hc x (.line e g m) id
  have e6 := fun x e g => hc x (.voted e g) id
  have e7 := fun x e g => hc x (.again e g) id
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := O
  constructor <;> simp only [e1, e2, e3, e4, e5, e6, e7] <;> assumption

theorem PRun.once (wf : S.WF) (r : PRun S) (n : ℕ) : Once S (r.state n).conf (r.hist n) := by
  induction n with
  | zero => rw [r.init]; exact Once.initial
  | succ n O =>
    obtain ⟨h, K⟩ := r.facts wf n
    have R := r.reqs wf n
    show Once S _ ((r.hist n).after _ _ (r.label n))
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
      | communicate hxy _ _ hm => exact O.communicate R K h hxy hm
      | loc _ hf =>
        rw [Hist.after_loc h hf]
        exact O.loc wf R K h hf

set_option maxHeartbeats 1000000 in
/-- "An agent has a message to send to an agent at most once in a run": an act adds a message to send that its agent does
not have to send. -/
theorem PReach.send_new (wf : S.WF) {s : PState Ag Atom Vol A} (h : PReach S s) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (s.conf x) l D N) {μ : Msg Ag A}
    {y : Ag} (hN : .send μ y ∈ N) : .send μ y ∉ s.conf x := by
  obtain ⟨r, n, rfl, -⟩ := h.run
  obtain ⟨h, K⟩ := r.facts wf n
  have R := r.reqs wf n
  have O := r.once wf n
  generalize r.hist n = H at *
  generalize (r.state n).conf = c at *
  intro hc
  have i1 := h.sent_ok; have i2 := fun p k a g a' g' => h.atts_asked ⟨p, k, a⟩ g a' g'; have i3 := h.att_send; have i4 := h.commit_send; have i5 := h.abort_send
  have i6 := h.retry_send; have i7 := R.cancel_ok; have i8 := R.com_req; have i9 := K.no_send; have i10 := O.yes_busy
  have i11 := O.again_free; have i12 := O.ready_first; have i13 := K.att_sent; have i14 := h.busy_line
  have i15 := h.atts_fun; have i16 := h.line_ok; have i17 := h.atts_pos; have i18 := R.req_ok
  have i19 := fun p k (q : Cnt c p k) => q.le h
  have i21 := fun p k a y z (q : .send (.ready ⟨p, k, a⟩ y) z ∈ c y) => R.ready_le y p k a y (Or.inr ⟨z, q⟩)
  have i22 := fun x p k g z (q : .send (.cancel p k g) z ∈ c x) => R.cancel_ok x p k g (Or.inr ⟨z, q⟩)
  have i23 : ∀ p k, Cnt c p k → ∃ n, .count n ∈ c p := fun p k ⟨n, q, _⟩ => ⟨n, q⟩
  have i20 := h.asked_unique
  cases hf
  all_goals clear h K R O; (try simp only [IsAt] at *); simp [toGuards, cancelHead, eq_sendTo] at hN <;> first | done | grind

end Grassroots.IVMAT
