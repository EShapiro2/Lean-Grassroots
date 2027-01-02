/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): each transition keeps where the
requests and the answers are, the first part.
Source: EShapiro2/IVMAT, commit faf0462, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Requests

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_waits_at (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k a g z, .waits ⟨p, k, a⟩ z ∈ (Function.update c u ((c u \ D) ∪ N)) p → .asked k a g ∈ (Function.update c u ((c u \ D) ∪ N)) p → z ∈ S.voters g ∧ z ≠ p ∧
    (∀ x, .send (.abort ⟨p, k, a⟩) z ∉ (Function.update c u ((c u \ D) ∪ N)) x) ∧ .recd (.abort ⟨p, k, a⟩) ∉ (Function.update c u ((c u \ D) ∪ N)) z ∧
    (.voted ⟨p, k, a⟩ g ∈ (Function.update c u ((c u \ D) ∪ N)) z ∧ (.send (.retry ⟨p, k, a⟩) z ∈ (Function.update c u ((c u \ D) ∪ N)) p ∨ .recd (.retry ⟨p, k, a⟩) ∈ (Function.update c u ((c u \ D) ∪ N)) z) ∨
      .again ⟨p, k, a⟩ g ∈ (Function.update c u ((c u \ D) ∪ N)) z ∨ .send (.ready ⟨p, k, a⟩ z) p ∈ (Function.update c u ((c u \ D) ∪ N)) z ∨ .recd (.ready ⟨p, k, a⟩ z) ∈ (Function.update c u ((c u \ D) ∪ N)) p) := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro p k a g1 z j1 j2
  have i0 := R.waits_at p k a g1 z
  have i1 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i2 := fun y => h.waits_ok p ⟨p, k, a⟩ y
  have i3 := fun y => h.sent_ok p ⟨p, k, a⟩ y
  have i4 := fun x => h.abort_send z ⟨p, k, a⟩ x
  have i5 := h.abort_rec z ⟨p, k, a⟩
  have i6 := R.no_voted ⟨p, k, a⟩ z
  have i7 := fun g => K.voted_ok z ⟨p, k, a⟩ g
  have i8 := fun g g' => h.atts_fun ⟨p, k, a⟩ g g'
  have i9 := K.no_rec p ⟨p, k, a⟩ z
  have i10 := h.dec_once ⟨p, k, a⟩
  have i11 := R.cancel_ok z p k
  have i12 := fun a g => h.asked_le p k a g
  have i13 := fun g a' => h.commit_rec z ⟨p, k, a'⟩ g
  have i14 := fun a' => R.com_req p k a'
  have l1 := fun (q : Cnt c p k) => q.le h
  have l2 : Cnt c p k → ∃ n, .count n ∈ c p := fun ⟨n, q, _⟩ => ⟨n, q⟩
  have l3 : Cnt c p k → _ := Cnt.loc h hf
  have j0 : ∀ n, _ → _ → Cnt (Function.update c u ((c u \ D) ∪ N)) p k := fun n q r => ⟨n, q, r⟩
  have l4 : ∀ n, .count n ∈ c p → _ → Cnt c p k := fun n q r => ⟨n, q, r⟩
  generalize Cnt (Function.update c u ((c u \ D) ∪ N)) p k = Q at *
  generalize Cnt c p k = Q0 at *
  have j00 := j0 k
  clear R K h wf
  simp only [mem_upd] at j0 j00 j1 j2 ⊢
  rcases eq_or_ne p u with hp | hp <;> rcases eq_or_ne z u with hz | hz <;>
  simp only [hp, hz, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j0 j00 j1 j2 ⊢ <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_asked_req (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k a g y, .asked k a g ∈ (Function.update c u ((c u \ D) ∪ N)) p → y ∈ S.guards g → y ≠ p → .recd (.req p k g) ∈ (Function.update c u ((c u \ D) ∪ N)) y ∨
    a = 0 ∧ .send (.req p k g) y ∈ (Function.update c u ((c u \ D) ∪ N)) p ∧ .recd (.ready ⟨p, k, 0⟩ y) ∉ (Function.update c u ((c u \ D) ∪ N)) y ∧ .recd (.ready ⟨p, k, 0⟩ y) ∉ (Function.update c u ((c u \ D) ∪ N)) p ∧
      .send (.ready ⟨p, k, 0⟩ y) p ∉ (Function.update c u ((c u \ D) ∪ N)) y := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro p k a g1 y j1 j2 j3
  have i0 := fun a => R.asked_req p k a g1 y
  have i1 := fun x => R.req_ok x p k g1 y
  have i2 := R.rec_ok p k g1 y
  have i3 := fun n n' => h.count_unique p n n'
  have i4 := fun x a q => R.ready_le x p k a y (Or.inl q)
  have i5 := fun x a z q => R.ready_le x p k a y (Or.inr ⟨z, q⟩)
  have i6 := R.cancel_ok y p k
  have i7 := fun a => R.com_req p k a
  have i8 := fun (e : Att Ag) g' (q : .recd (.commit e g') ∈ c y) (q1 : e.by_ = p) (q2 : e.num = k) => R.com_req p k e.try_ (by subst q1 q2; exact (h.commit_rec y e g' q).2.1)
  have i9 := fun g a' g' => R.act_one p k g y a' g'
  have i10 := fun x a => R.ready_from x ⟨p, k, a⟩ y
  have i11 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i12 := fun a g => R.again_ok y ⟨p, k, a⟩ g
  have i13 := fun a g => h.atts_pos ⟨p, k, a⟩ g
  have i14 := fun a b => h.own p ⟨p, k, a⟩ g1 b
  have i15 := fun a y => h.waits_ok p ⟨p, k, a⟩ y
  have i16 := fun a => h.dec_atts ⟨p, k, a⟩
  have l1 := fun (q : Cnt c p k) => q.le h
  have l2 : Cnt c p k → ∃ n, .count n ∈ c p := fun ⟨n, q, _⟩ => ⟨n, q⟩
  have l3 : Cnt c p k → _ := Cnt.loc h hf
  have j0 : ∀ n, _ → _ → Cnt (Function.update c u ((c u \ D) ∪ N)) p k := fun n q r => ⟨n, q, r⟩
  have l4 : ∀ n, .count n ∈ c p → _ → Cnt c p k := fun n q r => ⟨n, q, r⟩
  generalize Cnt (Function.update c u ((c u \ D) ∪ N)) p k = Q at *
  generalize Cnt c p k = Q0 at *
  have j00 := j0 k
  clear R K h wf
  simp only [mem_upd] at j0 j00 j1 j2 j3 ⊢
  rcases eq_or_ne p u with hp | hp <;> rcases eq_or_ne y u with hy | hy <;>
  simp only [hp, hy, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j0 j00 j1 j2 j3 ⊢ <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j1 j2 j3 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_ended (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k g y, .send (.req p k g) y ∈ (Function.update c u ((c u \ D) ∪ N)) p ∨ .recd (.req p k g) ∈ (Function.update c u ((c u \ D) ∪ N)) y → (∃ a, .asked k a g ∈ (Function.update c u ((c u \ D) ∪ N)) p) ∨
    .send (.cancel p k g) y ∈ (Function.update c u ((c u \ D) ∪ N)) p ∨ .recd (.cancel p k g) ∈ (Function.update c u ((c u \ D) ∪ N)) y ∨
      .recd (.req p k g) ∈ (Function.update c u ((c u \ D) ∪ N)) y ∧ ∃ a, .send (.commit ⟨p, k, a⟩ g) y ∈ (Function.update c u ((c u \ D) ∪ N)) p ∨ .recd (.commit ⟨p, k, a⟩ g) ∈ (Function.update c u ((c u \ D) ∪ N)) y := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro p k g1 y j
  have i0 := R.ended p k g1 y
  have i1 := fun a => R.asked_req p k a g1 y
  have i2 := fun x => R.req_ok x p k g1 y
  have i3 := R.rec_ok p k g1 y
  have i4 := fun a g' => R.act_one p k g1 y a g'
  have i5 := w g1
  have i6 := fun a b => h.own p ⟨p, k, a⟩ g1 b
  have i7 := fun a => h.atts_pos ⟨p, k, a⟩ g1
  have i8 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i9 := fun a => h.commit_send y ⟨p, k, a⟩ g1
  have l1 := fun (q : Cnt c p k) => q.le h
  have l2 : Cnt c p k → ∃ n, .count n ∈ c p := fun ⟨n, q, _⟩ => ⟨n, q⟩
  have l3 : Cnt c p k → _ := Cnt.loc h hf
  have j0 : ∀ n, _ → _ → Cnt (Function.update c u ((c u \ D) ∪ N)) p k := fun n q r => ⟨n, q, r⟩
  have l4 : ∀ n, .count n ∈ c p → _ → Cnt c p k := fun n q r => ⟨n, q, r⟩
  generalize Cnt (Function.update c u ((c u \ D) ∪ N)) p k = Q at *
  generalize Cnt c p k = Q0 at *
  have j00 := j0 k
  clear R K h wf
  simp only [mem_upd] at j0 j00 j ⊢
  rcases eq_or_ne p u with hp | hp <;> rcases eq_or_ne y u with hy | hy <;>
  simp only [hp, hy, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j0 j00 j ⊢ <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j ⊢) <;> first | done | grind (branches := 25)

end Grassroots.IVMAT
