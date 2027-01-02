/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): each transition keeps where the
requests and the answers are, the second part, and so it holds at each state of a run.
Source: EShapiro2/IVMAT, commit 59d396a, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.RequestsKept
import Grassroots.IVMAT.Runs

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_req_ok (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ x p k g y, .send (.req p k g) y ∈ (Function.update c u ((c u \ D) ∪ N)) x → x = p ∧ y ∈ S.guards g ∧ y ≠ p ∧ .recd (.req p k g) ∉ (Function.update c u ((c u \ D) ∪ N)) y ∧
    IsProposer S g p ∧ Cnt (Function.update c u ((c u \ D) ∪ N)) p k := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro x1 p k g1 y j
  have i0 := fun x => R.req_ok x p k g1 y
  have i1 := fun n n' => h.count_unique p n n'
  have i2 := R.rec_ok p k g1 y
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

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_rec_ok (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k g y, .recd (.req p k g) ∈ (Function.update c u ((c u \ D) ∪ N)) y → y ∈ S.guards g ∧ y ≠ p ∧ IsProposer S g p ∧ Cnt (Function.update c u ((c u \ D) ∪ N)) p k := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro p k g1 y j
  have i0 := R.rec_ok p k g1 y
  have i1 := fun n n' => h.count_unique p n n'
  have i2 := fun x => R.req_ok x p k g1 y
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
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_again_ok (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ x e g, .again e g ∈ (Function.update c u ((c u \ D) ∪ N)) x → (e, g) ∈ (H.next u (c u) N l).atts ∧ x ∈ S.voters g ∧ x ≠ e.by_ := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro x1 e g1 j
  have i0 := R.again_ok x1 e g1
  have i1 := K.voted_ok x1 e g1
  clear R K h wf
  simp only [mem_upd] at j ⊢
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_ready_le (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ x p k a y, .recd (.ready ⟨p, k, a⟩ y) ∈ (Function.update c u ((c u \ D) ∪ N)) x ∨ (∃ z, .send (.ready ⟨p, k, a⟩ y) z ∈ (Function.update c u ((c u \ D) ∪ N)) x) →
    Cnt (Function.update c u ((c u \ D) ∪ N)) p k := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro x1 p k a y j
  have i0 := fun x => R.ready_le x p k a y
  have i1 := fun n n' => h.count_unique p n n'
  have i2 := fun g => R.rec_ok p k g y
  have i3 := fun g => R.again_ok y ⟨p, k, a⟩ g
  have i4 := fun g => h.atts_le ⟨p, k, a⟩ g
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
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_ready_from (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ x e y z, .send (.ready e y) z ∈ (Function.update c u ((c u \ D) ∪ N)) x → x = y ∧ z = e.by_ ∧ y ≠ e.by_ := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro x1 e y z j
  have i0 := R.ready_from x1 e y z
  clear R K h wf
  simp only [mem_upd] at j ⊢
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_no_from (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ x e y z, .send (.no e y) z ∈ (Function.update c u ((c u \ D) ∪ N)) x → x = y := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro x1 e y z j
  have i0 := R.no_from x1 e y z
  clear R K h wf
  simp only [mem_upd] at j ⊢
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_cancel_ok (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ x p k g, .recd (.cancel p k g) ∈ (Function.update c u ((c u \ D) ∪ N)) x ∨ (∃ z, .send (.cancel p k g) z ∈ (Function.update c u ((c u \ D) ∪ N)) x) →
    (∀ a g', .asked k a g' ∉ (Function.update c u ((c u \ D) ∪ N)) p) ∧ Cnt (Function.update c u ((c u \ D) ∪ N)) p k := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro x1 p k g1 j
  have i0 := fun x => R.cancel_ok x p k g1
  have i1 := fun n n' => h.count_unique p n n'
  have i2 := fun k a g => h.asked_le p k a g
  have i3 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i4 := fun a g k' a' => h.asked_act p k a k' a' g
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
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_com_req (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k a, (⟨p, k, a⟩ : Att Ag) ∈ (H.next u (c u) N l).com → ∀ a' g, .asked k a' g ∉ (Function.update c u ((c u \ D) ∪ N)) p := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro p k a j a' g1
  have i0 := R.com_req p k a
  have i1 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i2 := fun g => h.atts_le ⟨p, k, a⟩ g
  have i3 := h.dec_atts ⟨p, k, a⟩
  have i4 := fun n n' => h.count_unique p n n'
  have i5 := fun a g k' a' => h.asked_act p k a k' a' g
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
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_act_one (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k g y a g', .send (.req p k g) y ∈ (Function.update c u ((c u \ D) ∪ N)) p ∨ .recd (.req p k g) ∈ (Function.update c u ((c u \ D) ∪ N)) y →
    .asked k a g' ∈ (Function.update c u ((c u \ D) ∪ N)) p ∨ ((⟨p, k, a⟩ : Att Ag), g') ∈ (H.next u (c u) N l).atts → g' = g := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro p k g1 y a g2 j1 j2
  have i0 := fun a g' => R.act_one p k g1 y a g'
  have i1 := fun x => R.req_ok x p k g1 y
  have i2 := R.rec_ok p k g1 y
  have i3 := fun n n' => h.count_unique p n n'
  have i4 := fun g => h.atts_le ⟨p, k, a⟩ g
  have i5 := fun k a g => h.asked_le p k a g
  have i6 := fun a g a' g' => h.asked_unique p k a g a' g'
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
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_answered (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k g y, .asked k 0 g ∈ (Function.update c u ((c u \ D) ∪ N)) p → y ≠ p → .recd (.ready ⟨p, k, 0⟩ y) ∈ (Function.update c u ((c u \ D) ∪ N)) y →
    .send (.ready ⟨p, k, 0⟩ y) p ∈ (Function.update c u ((c u \ D) ∪ N)) y ∨ .recd (.ready ⟨p, k, 0⟩ y) ∈ (Function.update c u ((c u \ D) ∪ N)) p := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro p k g1 y j1 j2 j3
  have i0 := fun g => R.answered p k g y
  have i1 := R.ready_le y p k 0 y
  have i2 := fun n n' => h.count_unique p n n'
  have i3 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i4 := fun a g => h.sent_ok p ⟨p, k, a⟩ g
  have i5 := fun a g => h.atts_pos ⟨p, k, a⟩ g
  have i6 := fun a b g => h.own p ⟨p, k, a⟩ g b
  have i7 := fun a g => R.again_ok y ⟨p, k, a⟩ g
  have i8 := fun x => R.ready_from x ⟨p, k, 0⟩ y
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
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j1 j2 j3 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_open_or (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ p k a g, .asked k a g ∈ (Function.update c u ((c u \ D) ∪ N)) p → a ≠ 0 → (∃ y, .sent ⟨p, k, a⟩ y ∈ (Function.update c u ((c u \ D) ∪ N)) p) ∨ ∃ z, .waits ⟨p, k, a⟩ z ∈ (Function.update c u ((c u \ D) ∪ N)) p := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro p k a g1 j1 j2
  have i0 := fun a => R.open_or p k a g1
  have i1 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i2 := fun a y => h.sent_ok p ⟨p, k, a⟩ y
  have i3 := fun a y => h.waits_ok p ⟨p, k, a⟩ y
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
  rcases eq_or_ne p u with hp | hp <;>
  simp only [hp, true_and, false_and, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, true_or, or_true, false_or, or_false, true_implies, false_implies] at j0 j00 j1 j2 ⊢ <;>
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j0 j00 j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_no_voted (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ e y, .recd (.no e y) ∈ (Function.update c u ((c u \ D) ∪ N)) e.by_ ∨ .send (.no e y) e.by_ ∈ (Function.update c u ((c u \ D) ∪ N)) y → e ∉ (H.next u (c u) N l).com → e ∉ (H.next u (c u) N l).abt →
    ∃ g, .voted e g ∈ (Function.update c u ((c u \ D) ∪ N)) y := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro e y j1 j2 j3
  have i0 := R.no_voted e y
  have i1 := h.abort_rec y e
  have i2 := h.retry_rec y e
  have i3 := K.no_rec e.by_ e y
  have i4 := fun z => K.no_send y e y z
  have i5 := fun x z => R.no_from x e y z
  clear R K h wf
  simp only [mem_upd] at j1 j2 j3 ⊢
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 j2 j3 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.loc_voted_com (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    ∀ y e g, .voted e g ∈ (Function.update c u ((c u \ D) ∪ N)) y → e ∉ (H.next u (c u) N l).com := by
  have w := fun g => Set.Subset.trans (wf.guards_voters g) (wf.voters_parts g)
  have w' := wf.guards_voters
  intro y e g1 j1 j2
  have i0 := R.voted_com y e g1
  have i1 := K.voted_ok y e g1
  have i2 := fun m => h.line_ok y e g1 m
  have i3 := K.committed e g1 y
  have i4 := h.commit_rec y e g1
  have i5 := fun z => h.commit_send y e g1 z
  have i6 := fun g g' => h.atts_fun e g g'
  have i7 := h.yes_rec e.by_ e y
  have i8 := fun g b => h.busy_line y e g b
  have i9 := fun g m => K.line_once y e g m
  have i10 := fun g b => h.own e.by_ e g b
  have i11 := fun g a g' => h.atts_asked e g a g'
  clear R K h wf
  simp only [mem_upd] at j1 j2 ⊢
  cases hf <;> (try simp [clears, toGuards, cancelHead, eq_sendTo, Hist.next, IsAt, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_req_ok (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ x p k g y, .send (.req p k g) y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x → x = p ∧ y ∈ S.guards g ∧ y ≠ p ∧ .recd (.req p k g) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∧
    IsProposer S g p ∧ Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k := by
  intro x1 p k g1 y j
  have i0 := fun x => R.req_ok x p k g1 y
  have i1 := fun n n' => h.count_unique p n n'
  have i2 := R.rec_ok p k g1 y
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne x1 u with h0 | h0 <;> rcases eq_or_ne x1 v with h0' | h0' <;> rcases eq_or_ne p u with h1 | h1 <;> rcases eq_or_ne p v with h1' | h1' <;> rcases eq_or_ne y u with h2 | h2 <;> rcases eq_or_ne y v with h2' | h2' <;>
  (try simp [h0, h0', h1, h1', h2, h2', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_rec_ok (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k g y, .recd (.req p k g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → y ∈ S.guards g ∧ y ≠ p ∧ IsProposer S g p ∧ Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k := by
  intro p k g1 y j
  have i0 := R.rec_ok p k g1 y
  have i1 := fun n n' => h.count_unique p n n'
  have i2 := fun x => R.req_ok x p k g1 y
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne p u with h0 | h0 <;> rcases eq_or_ne p v with h0' | h0' <;> rcases eq_or_ne y u with h1 | h1 <;> rcases eq_or_ne y v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_again_ok (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ x e g, .again e g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x → (e, g) ∈ H.atts ∧ x ∈ S.voters g ∧ x ≠ e.by_ := by
  intro x1 e g1 j
  have i0 := R.again_ok x1 e g1
  have i1 := K.voted_ok x1 e g1
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne x1 u with h0 | h0 <;> rcases eq_or_ne x1 v with h0' | h0' <;>
  (try simp [h0, h0', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_ready_le (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ x p k a y, .recd (.ready ⟨p, k, a⟩ y) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x ∨ (∃ z, .send (.ready ⟨p, k, a⟩ y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x) →
    Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k := by
  intro x1 p k a y j
  have i0 := fun x => R.ready_le x p k a y
  have i1 := fun n n' => h.count_unique p n n'
  have i2 := fun g => R.rec_ok p k g y
  have i3 := fun g => R.again_ok y ⟨p, k, a⟩ g
  have i4 := fun g => h.atts_le ⟨p, k, a⟩ g
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne x1 u with h0 | h0 <;> rcases eq_or_ne x1 v with h0' | h0' <;> rcases eq_or_ne p u with h1 | h1 <;> rcases eq_or_ne p v with h1' | h1' <;> rcases eq_or_ne y u with h2 | h2 <;> rcases eq_or_ne y v with h2' | h2' <;>
  (try simp [h0, h0', h1, h1', h2, h2', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_ready_from (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ x e y z, .send (.ready e y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x → x = y ∧ z = e.by_ ∧ y ≠ e.by_ := by
  intro x1 e y z j
  have i0 := R.ready_from x1 e y z
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne x1 u with h0 | h0 <;> rcases eq_or_ne x1 v with h0' | h0' <;> rcases eq_or_ne y u with h1 | h1 <;> rcases eq_or_ne y v with h1' | h1' <;> rcases eq_or_ne z u with h2 | h2 <;> rcases eq_or_ne z v with h2' | h2' <;>
  (try simp [h0, h0', h1, h1', h2, h2', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_no_from (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ x e y z, .send (.no e y) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x → x = y := by
  intro x1 e y z j
  have i0 := R.no_from x1 e y z
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne x1 u with h0 | h0 <;> rcases eq_or_ne x1 v with h0' | h0' <;> rcases eq_or_ne y u with h1 | h1 <;> rcases eq_or_ne y v with h1' | h1' <;> rcases eq_or_ne z u with h2 | h2 <;> rcases eq_or_ne z v with h2' | h2' <;>
  (try simp [h0, h0', h1, h1', h2, h2', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_cancel_ok (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ x p k g, .recd (.cancel p k g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x ∨ (∃ z, .send (.cancel p k g) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x) →
    (∀ a g', .asked k a g' ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p) ∧ Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k := by
  intro x1 p k g1 j
  have i0 := fun x => R.cancel_ok x p k g1
  have i1 := fun n n' => h.count_unique p n n'
  have i2 := fun k a g => h.asked_le p k a g
  have i3 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i4 := fun a g k' a' => h.asked_act p k a k' a' g
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne x1 u with h0 | h0 <;> rcases eq_or_ne x1 v with h0' | h0' <;> rcases eq_or_ne p u with h1 | h1 <;> rcases eq_or_ne p v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_com_req (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k a, (⟨p, k, a⟩ : Att Ag) ∈ H.com → ∀ a' g, .asked k a' g ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p := by
  intro p k a j a' g1
  have i0 := R.com_req p k a
  have i1 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i2 := fun g => h.atts_le ⟨p, k, a⟩ g
  have i3 := h.dec_atts ⟨p, k, a⟩
  have i4 := fun n n' => h.count_unique p n n'
  have i5 := fun a g k' a' => h.asked_act p k a k' a' g
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne p u with h0 | h0 <;> rcases eq_or_ne p v with h0' | h0' <;>
  (try simp [h0, h0', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_act_one (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k g y a g', .send (.req p k g) y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∨ .recd (.req p k g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y →
    .asked k a g' ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∨ ((⟨p, k, a⟩ : Att Ag), g') ∈ H.atts → g' = g := by
  intro p k g1 y a g2 j1 j2
  have i0 := fun a g' => R.act_one p k g1 y a g'
  have i1 := fun x => R.req_ok x p k g1 y
  have i2 := R.rec_ok p k g1 y
  have i3 := fun n n' => h.count_unique p n n'
  have i4 := fun g => h.atts_le ⟨p, k, a⟩ g
  have i5 := fun k a g => h.asked_le p k a g
  have i6 := fun a g a' g' => h.asked_unique p k a g a' g'
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j1 j2 ⊢)
  rcases eq_or_ne p u with h0 | h0 <;> rcases eq_or_ne p v with h0' | h0' <;> rcases eq_or_ne y u with h1 | h1 <;> rcases eq_or_ne y v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_asked_req (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k a g y, .asked k a g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p → y ∈ S.guards g → y ≠ p → .recd (.req p k g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∨
    a = 0 ∧ .send (.req p k g) y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∧ .recd (.ready ⟨p, k, 0⟩ y) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∧ .recd (.ready ⟨p, k, 0⟩ y) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∧
      .send (.ready ⟨p, k, 0⟩ y) p ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y := by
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
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j1 j2 j3 ⊢)
  rcases eq_or_ne p u with h0 | h0 <;> rcases eq_or_ne p v with h0' | h0' <;> rcases eq_or_ne y u with h1 | h1 <;> rcases eq_or_ne y v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 j2 j3 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_ended (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k g y, .send (.req p k g) y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∨ .recd (.req p k g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → (∃ a, .asked k a g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p) ∨
    .send (.cancel p k g) y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∨ .recd (.cancel p k g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∨
      .recd (.req p k g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∧ ∃ a, .send (.commit ⟨p, k, a⟩ g) y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∨ .recd (.commit ⟨p, k, a⟩ g) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y := by
  intro p k g1 y j
  have i0 := R.ended p k g1 y
  have i1 := fun a => R.asked_req p k a g1 y
  have i2 := fun x => R.req_ok x p k g1 y
  have i3 := R.rec_ok p k g1 y
  have i4 := fun a g' => R.act_one p k g1 y a g'
  have i5 := fun a b => h.own p ⟨p, k, a⟩ g1 b
  have i6 := fun a => h.atts_pos ⟨p, k, a⟩ g1
  have i7 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i8 := fun a => h.commit_send y ⟨p, k, a⟩ g1
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j ⊢)
  rcases eq_or_ne p u with h0 | h0 <;> rcases eq_or_ne p v with h0' | h0' <;> rcases eq_or_ne y u with h1 | h1 <;> rcases eq_or_ne y v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_answered (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k g y, .asked k 0 g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p → y ≠ p → .recd (.ready ⟨p, k, 0⟩ y) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y →
    .send (.ready ⟨p, k, 0⟩ y) p ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y ∨ .recd (.ready ⟨p, k, 0⟩ y) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p := by
  intro p k g1 y j1 j2 j3
  have i0 := fun g => R.answered p k g y
  have i1 := R.ready_le y p k 0 y
  have i2 := fun n n' => h.count_unique p n n'
  have i3 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i4 := fun a g => h.sent_ok p ⟨p, k, a⟩ g
  have i5 := fun a g => h.atts_pos ⟨p, k, a⟩ g
  have i6 := fun a b g => h.own p ⟨p, k, a⟩ g b
  have i7 := fun a g => R.again_ok y ⟨p, k, a⟩ g
  have i8 := fun x => R.ready_from x ⟨p, k, 0⟩ y
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j1 j2 j3 ⊢)
  rcases eq_or_ne p u with h0 | h0 <;> rcases eq_or_ne p v with h0' | h0' <;> rcases eq_or_ne y u with h1 | h1 <;> rcases eq_or_ne y v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 j2 j3 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_open_or (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k a g, .asked k a g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p → a ≠ 0 → (∃ y, .sent ⟨p, k, a⟩ y ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p) ∨ ∃ z, .waits ⟨p, k, a⟩ z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p := by
  intro p k a g1 j1 j2
  have i0 := fun a => R.open_or p k a g1
  have i1 := fun a g a' g' => h.asked_unique p k a g a' g'
  have i2 := fun a y => h.sent_ok p ⟨p, k, a⟩ y
  have i3 := fun a y => h.waits_ok p ⟨p, k, a⟩ y
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j1 j2 ⊢)
  rcases eq_or_ne p u with h0 | h0 <;> rcases eq_or_ne p v with h0' | h0' <;>
  (try simp [h0, h0', hxy, Ne.symm hxy] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_no_voted (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ e y, .recd (.no e y) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) e.by_ ∨ .send (.no e y) e.by_ ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → e ∉ H.com → e ∉ H.abt →
    ∃ g, .voted e g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y := by
  intro e y j1 j2 j3
  have i0 := R.no_voted e y
  have i1 := h.abort_rec y e
  have i2 := h.retry_rec y e
  have i3 := K.no_rec e.by_ e y
  have i4 := fun z => K.no_send y e y z
  have i5 := fun x z => R.no_from x e y z
  clear R K h
  (try simp only [mem_comm hxy] at j1 j2 j3 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;> rcases eq_or_ne e.by_ u with h1 | h1 <;> rcases eq_or_ne e.by_ v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 j2 j3 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_voted_com (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ y e g, .voted e g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) y → e ∉ H.com := by
  intro y e g1 j1 j2
  have i0 := R.voted_com y e g1
  have i1 := K.voted_ok y e g1
  have i2 := fun m => h.line_ok y e g1 m
  have i3 := K.committed e g1 y
  have i4 := h.commit_rec y e g1
  have i5 := fun z => h.commit_send y e g1 z
  have i6 := fun g g' => h.atts_fun e g g'
  have i7 := h.yes_rec e.by_ e y
  have i8 := fun g b => h.busy_line y e g b
  have i9 := fun g m => K.line_once y e g m
  have i10 := fun g b => h.own e.by_ e g b
  have i11 := fun g a g' => h.atts_asked e g a g'
  clear R K h
  (try simp only [mem_comm hxy] at j1 j2 ⊢)
  rcases eq_or_ne y u with h0 | h0 <;> rcases eq_or_ne y v with h0' | h0' <;>
  (try simp [h0, h0', hxy, Ne.symm hxy] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

set_option maxHeartbeats 1000000 in
theorem Reqs.comm_waits_at (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    ∀ p k a g z, .waits ⟨p, k, a⟩ z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p → .asked k a g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p → z ∈ S.voters g ∧ z ≠ p ∧
    (∀ x, .send (.abort ⟨p, k, a⟩) z ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) x) ∧ .recd (.abort ⟨p, k, a⟩) ∉ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) z ∧
    (.voted ⟨p, k, a⟩ g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) z ∧ (.send (.retry ⟨p, k, a⟩) z ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p ∨ .recd (.retry ⟨p, k, a⟩) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) z) ∨
      .again ⟨p, k, a⟩ g ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) z ∨ .send (.ready ⟨p, k, a⟩ z) p ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) z ∨ .recd (.ready ⟨p, k, a⟩ z) ∈ (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p) := by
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
  have l3 : Cnt c p k → _ := Cnt.comm hxy (μ := μ)
  generalize Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k = Q at *
  generalize Cnt c p k = Q0 at *
  clear R K h
  (try simp only [mem_comm hxy] at j1 j2 ⊢)
  rcases eq_or_ne p u with h0 | h0 <;> rcases eq_or_ne p v with h0' | h0' <;> rcases eq_or_ne z u with h1 | h1 <;> rcases eq_or_ne z v with h1' | h1' <;>
  (try simp [h0, h0', h1, h1', hxy, Ne.symm hxy] at j1 j2 ⊢) <;> first | done | grind (branches := 25)

theorem Reqs.loc (wf : S.WF) (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N) :
    Reqs S (Function.update c u ((c u \ D) ∪ N)) (H.next u (c u) N l) :=
  ⟨R.loc_req_ok wf K h hf, R.loc_rec_ok wf K h hf, R.loc_again_ok wf K h hf, R.loc_ready_le wf K h hf, R.loc_ready_from wf K h hf, R.loc_no_from wf K h hf, R.loc_cancel_ok wf K h hf, R.loc_com_req wf K h hf, R.loc_act_one wf K h hf, R.loc_asked_req wf K h hf, R.loc_ended wf K h hf, R.loc_answered wf K h hf, R.loc_open_or wf K h hf, R.loc_no_voted wf K h hf, R.loc_voted_com wf K h hf, R.loc_waits_at wf K h hf⟩

theorem Reqs.communicate (R : Reqs S c H) (K : Msgs S c H) (h : Inv S c H) {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A}
    (hs : .send μ v ∈ c u) :
    Reqs S (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) H :=
  ⟨R.comm_req_ok K h hxy hs, R.comm_rec_ok K h hxy hs, R.comm_again_ok K h hxy hs, R.comm_ready_le K h hxy hs, R.comm_ready_from K h hxy hs, R.comm_no_from K h hxy hs, R.comm_cancel_ok K h hxy hs, R.comm_com_req K h hxy hs, R.comm_act_one K h hxy hs, R.comm_asked_req K h hxy hs, R.comm_ended K h hxy hs, R.comm_answered K h hxy hs, R.comm_open_or K h hxy hs, R.comm_no_voted K h hxy hs, R.comm_voted_com K h hxy hs, R.comm_waits_at K h hxy hs⟩

theorem PRun.reqs (wf : S.WF) (r : PRun S) (n : ℕ) : Reqs S (r.state n).conf (r.hist n) := by
  induction n with
  | zero => rw [r.init]; exact Reqs.initial
  | succ n ih =>
    obtain ⟨h, K⟩ := r.facts wf n
    show Reqs S _ ((r.hist n).after _ _ (r.label n))
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih
    | some l =>
      have hs := r.step n l hl
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | will => exact ih
      | unwill => exact ih
      | join =>
        refine ih.other ?_
        intro y b hb
        simp only [Function.update_apply]
        split
        · subst_vars; cases b <;> simp_all [PAtom.Other]
        · rfl
      | meet =>
        refine ih.other ?_
        intro y b hb
        simp only [Function.update_apply]
        split
        · subst_vars; cases b <;> simp_all [PAtom.Other]
        · rfl
      | create =>
        refine ih.other ?_
        intro y b hb
        cases b <;> simp_all [PAtom.Other]
      | communicate hxy _ _ hm => exact ih.communicate K h hxy hm
      | loc _ hf =>
        rw [Hist.after_loc h hf]
        exact ih.loc wf K h hf

end Grassroots.IVMAT
