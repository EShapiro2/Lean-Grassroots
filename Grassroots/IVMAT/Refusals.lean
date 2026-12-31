/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the
facts of the votes no, the refusals and the declines, from which the proof of Proposition (Liveness
in a Run with Stopped Agents) has its items (f) and (h).
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Messages

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- Where the votes no, their retractions, the refusals and the declines are.  A vote no is in the
record of its voter until the voter retracts it, and the retraction arrives while the refusal is
there. -/
structure Refs (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) (H : Hist Ag A) : Prop where
  no_own : ∀ x r g y, .recd (.no r g y) ∈ c x → x = y ∨ x = r.by_
  no_from : ∀ x r g y z, .send (.no r g y) z ∈ c x → x = y ∧ z = r.by_
  un_rec : ∀ x r y, .recd (.unwilling r y) ∈ c x → x = r.by_
  un_from : ∀ x r y z, .send (.unwilling r y) z ∈ c x → x = y ∧ z = r.by_
  ret_from : ∀ x r y z, .send (.retract r y) z ∈ c x → x = y ∧ z = r.by_
  refused : ∀ x r g y, .refused g r y ∈ c x → r.by_ = x ∧ r ∉ H.com ∧ (r ∈ H.abt ∨ ∀ g', (r, g') ∉ H.atts) ∧
    y ∈ S.voters g ∧ (y ≠ x → (r, g) ∈ H.atts)
  refused_num : ∀ x r g y, .refused g r y ∈ c x → (∀ a g', .prop r.num a g' ∉ c x) ∧ ∃ n, .count n ∈ c x ∧ r.num ≤ n
  declined : ∀ x r g y, .declined g r y ∈ c x → r.by_ = x ∧ r ∈ H.abt ∧ (r, g) ∈ H.atts
  refused_unique : ∀ x r g y g' y', .refused g r y ∈ c x → .refused g' r y' ∈ c x → g = g' ∧ y = y'
  refused_declined : ∀ x r g y g' y', .refused g r y ∈ c x → .declined g' r y' ∉ c x
  fresh_rec : ∀ r g y, .recd (.att r g) ∈ c y → y ≠ r.by_ → .recd (.no r g y) ∉ c r.by_ ∧
    .send (.no r g y) r.by_ ∉ c y ∧ .refused g r y ∉ c r.by_
  fresh_send : ∀ r g y z, .send (.att r g) y ∈ c z → y ≠ r.by_ → .recd (.no r g y) ∉ c r.by_ ∧
    .send (.no r g y) r.by_ ∉ c y ∧ .refused g r y ∉ c r.by_
  once_rec : ∀ r g y, .recd (.no r g y) ∈ c r.by_ → y ≠ r.by_ → .send (.no r g y) r.by_ ∉ c y ∧
    .refused g r y ∉ c r.by_
  once_send : ∀ r g y, .send (.no r g y) r.by_ ∈ c y → y ≠ r.by_ → .refused g r y ∉ c r.by_
  kept_rec : ∀ r g y, .recd (.no r g y) ∈ c r.by_ → y ≠ r.by_ →
    .recd (.no r g y) ∈ c y ∨ .send (.retract r y) r.by_ ∈ c y ∨ .recd (.retract r y) ∈ c r.by_
  kept_send : ∀ r g y, .send (.no r g y) r.by_ ∈ c y → y ≠ r.by_ →
    .recd (.no r g y) ∈ c y ∨ .send (.retract r y) r.by_ ∈ c y ∨ .recd (.retract r y) ∈ c r.by_
  kept_refused : ∀ r g y, .refused g r y ∈ c r.by_ → y ≠ r.by_ →
    .recd (.no r g y) ∈ c y ∨ .send (.retract r y) r.by_ ∈ c y ∨ .recd (.retract r y) ∈ c r.by_

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem Refs.initial : Refs S (fun _ => ∅) (⟨∅, ∅, ∅⟩ : Hist Ag A) := by
  constructor <;> simp

/-- The proof of each fact after a transition, from the facts that it needs. -/
macro "ref_tac" h:ident K:ident R:ident x:ident : tactic => `(tactic| (
  constructor
  case' no_own =>
    have k0 := ($R).no_own; have k1 := ($R).no_from; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' no_from =>
    have k0 := ($R).no_from; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' un_rec =>
    have k0 := ($R).un_rec; have k1 := ($R).un_from; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' un_from =>
    have k0 := ($R).un_from; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' ret_from =>
    have k0 := ($R).ret_from; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' refused =>
    have k0 := ($R).refused; have k1 := ($R).refused_num; have k2 := ($h).rec_att; have k3 := ($h).atts_prop; have k4 := ($h).prop_le; have k5 := ($h).prop_unique; have k6 := ($h).count_unique; have k7 := ($h).dec_once; have k8 := ($h).dec_atts; have k9 := ($K).no_rec; have k10 := ($h).atts_fun; have k11 := ($h).prop_voter; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' refused_num =>
    have k0 := ($R).refused_num; have k1 := ($R).refused; have k2 := ($h).rec_att; have k3 := ($h).prop_le; have k4 := ($h).prop_unique; have k5 := ($h).count_unique; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' declined =>
    have k0 := ($R).declined; have k1 := ($h).rec_att; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' refused_unique =>
    have k0 := ($R).refused_unique; have k1 := ($R).refused; have k2 := ($R).refused_num; have k3 := ($h).rec_att; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' refused_declined =>
    have k0 := ($R).refused_declined; have k1 := ($R).refused; have k2 := ($R).declined; have k3 := ($h).rec_att; have k4 := ($h).atts_prop; clear $R $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' fresh_rec =>
    have k0 := ($R).fresh_rec; have k1 := ($R).fresh_send; have k2 := ($h).rec_att; clear $R $K $h; intro r₁ g₁ y₁ a1 a2; by_cases e1 : y₁ = $x <;> by_cases e2 : r₁.by_ = $x <;> (try simp only [Hist.next, mem_upd, e1, e2, true_and, false_and, not_true_eq_false, not_false_eq_true, ne_eq, false_or, or_false] at a1 a2 ⊢) <;> (try simp at a1 a2 ⊢) <;> first | done | grind (branches := 30) | skip
  case' fresh_send =>
    have k0 := ($R).fresh_send; have k1 := ($K).send_att; have k2 := ($K).no_rec; have k3 := ($K).no_send; have k4 := ($R).refused; clear $R $K $h; intro r₁ g₁ y₁ z₁ a1 a2; by_cases e1 : y₁ = $x <;> by_cases e2 : r₁.by_ = $x <;> (try simp only [Hist.next, mem_upd, e1, e2, true_and, false_and, not_true_eq_false, not_false_eq_true, ne_eq, false_or, or_false] at a1 a2 ⊢) <;> (try simp at a1 a2 ⊢) <;> first | done | grind (branches := 30) | skip
  case' once_rec =>
    have k0 := ($R).once_rec; have k1 := ($R).fresh_rec; have k2 := ($h).rec_att; have k3 := ($R).refused; clear $R $K $h; intro r₁ g₁ y₁ a1 a2; by_cases e1 : y₁ = $x <;> by_cases e2 : r₁.by_ = $x <;> (try simp only [Hist.next, mem_upd, e1, e2, true_and, false_and, not_true_eq_false, not_false_eq_true, ne_eq, false_or, or_false] at a1 a2 ⊢) <;> (try simp at a1 a2 ⊢) <;> first | done | grind (branches := 30) | skip
  case' once_send =>
    have k0 := ($R).once_send; have k1 := ($R).once_rec; have k2 := ($R).fresh_rec; have k3 := ($R).refused; clear $R $K $h; intro r₁ g₁ y₁ a1 a2; by_cases e1 : y₁ = $x <;> by_cases e2 : r₁.by_ = $x <;> (try simp only [Hist.next, mem_upd, e1, e2, true_and, false_and, not_true_eq_false, not_false_eq_true, ne_eq, false_or, or_false] at a1 a2 ⊢) <;> (try simp at a1 a2 ⊢) <;> first | done | grind (branches := 30) | skip
  case' kept_rec =>
    have k0 := ($R).kept_rec; have k1 := ($R).once_rec; have k2 := ($R).refused_unique; have k3 := ($R).kept_send; have k4 := ($h).atts_fun; have k5 := ($K).no_rec; have k6 := ($R).refused; clear $R $K $h; intro r₁ g₁ y₁ a1 a2; by_cases e1 : y₁ = $x <;> by_cases e2 : r₁.by_ = $x <;> (try simp only [Hist.next, mem_upd, e1, e2, true_and, false_and, not_true_eq_false, not_false_eq_true, ne_eq, false_or, or_false] at a1 a2 ⊢) <;> (try simp at a1 a2 ⊢) <;> first | done | grind (branches := 30) | skip
  case' kept_send =>
    have k0 := ($R).kept_send; have k1 := ($R).once_send; have k2 := ($R).refused_unique; have k3 := ($h).atts_fun; have k4 := ($K).no_send; have k5 := ($R).refused; clear $R $K $h; intro r₁ g₁ y₁ a1 a2; by_cases e1 : y₁ = $x <;> by_cases e2 : r₁.by_ = $x <;> (try simp only [Hist.next, mem_upd, e1, e2, true_and, false_and, not_true_eq_false, not_false_eq_true, ne_eq, false_or, or_false] at a1 a2 ⊢) <;> (try simp at a1 a2 ⊢) <;> first | done | grind (branches := 30) | skip
  case' kept_refused =>
    have k0 := ($R).kept_refused; have k1 := ($R).kept_rec; have k2 := ($R).refused_unique; have k3 := ($h).atts_fun; have k4 := ($K).no_rec; have k5 := ($R).refused; clear $R $K $h; intro r₁ g₁ y₁ a1 a2; by_cases e1 : y₁ = $x <;> by_cases e2 : r₁.by_ = $x <;> (try simp only [Hist.next, mem_upd, e1, e2, true_and, false_and, not_true_eq_false, not_false_eq_true, ne_eq, false_or, or_false] at a1 a2 ⊢) <;> (try simp at a1 a2 ⊢) <;> first | done | grind (branches := 30) | skip
  ))

set_option maxHeartbeats 0 in
theorem Refs.willing (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.willing i) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.willing i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.withdraw (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.withdraw i) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.withdraw i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.propose (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.propose g) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.propose g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf with
  | @propose _ k₀ hp hc hw hi h1 h2 h3 =>
  have num : ∀ r g y, .refused g r y ∈ c x → r.num ≤ k₀ := by
    intro r g y hh
    obtain ⟨-, n, h4, h5⟩ := R.refused_num _ _ _ _ hh
    rcases hc with hc | ⟨rfl, hc⟩
    · rw [← h.count_unique _ _ _ hc h4] at h5; exact h5
    · exact absurd h4 (hc n)
  have key : ∀ x' r g' y, .refused g' r y ∈ c x' → (∀ (a : ℕ) (g'' : A),
      (x' = x → PAtom.prop r.num a g'' ∉ c x ∧ (r.num = k₀ + 1 → a = 0 → ¬g'' = g)) ∧
        (¬x' = x → PAtom.prop r.num a g'' ∉ c x')) ∧
      ∃ n, (x' = x ∧ (PAtom.count n ∈ c x ∧ ¬n = k₀ ∨ n = k₀ + 1) ∨ ¬x' = x ∧ PAtom.count n ∈ c x') ∧
        r.num ≤ n := by
    intro x' r g' y hh
    obtain ⟨h4, n, h5, h6⟩ := R.refused_num _ _ _ _ hh
    refine ⟨fun a g'' => ⟨?_, fun _ => h4 a g''⟩, ?_⟩
    · rintro rfl
      have := num _ _ _ hh
      exact ⟨h4 a g'', by omega⟩
    · by_cases e : x' = x
      · subst e
        have := num _ _ _ hh
        exact ⟨k₀ + 1, .inl ⟨rfl, .inr rfl⟩, by omega⟩
      · exact ⟨n, .inr ⟨e, h5⟩, h6⟩
  clear hp hw hi
  ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.attempt (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.attempt k) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.attempt k)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf with
  | attempt hp hw hc hfr hfi =>
  rename_i g a
  have new : ∀ g', ((⟨x, k, a + 1⟩ : Att Ag), g') ∉ H.atts := fun g' hh => by
    have := (h.atts_prop _ _ _ _ hh hp).1
    simp only at this
    omega
  simp only [Free] at hfr
  clear hfi hc hw
  ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.voteYes (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteYes r) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteYes r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.voteNo (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteNo r) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteNo r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.voteUnwilling (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteUnwilling r) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteUnwilling r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.commit (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.commit r g) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.commit r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.abort (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.abort r g) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.abort r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.giveUp (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.giveUp r g) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.giveUp r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.closeCommit (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeCommit r g) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.closeCommit r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.closeAbort (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeAbort r) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.closeAbort r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.woundR (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.wound r) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.wound r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.drop (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.drop k) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.drop k)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  have new : ∀ a g g', .prop k a g ∈ c x → ((⟨x, k, a + 1⟩ : Att Ag), g') ∉ H.atts := by
    intro a g g' hp hh
    have := (h.atts_prop _ _ _ _ hh hp).1
    simp only at this
    omega
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.dropGiveUp (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.dropGiveUp k g) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.dropGiveUp k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  have new : ∀ a g g', .prop k a g ∈ c x → ((⟨x, k, a + 1⟩ : Att Ag), g') ∉ H.atts := by
    intro a g g' hp hh
    have := (h.atts_prop _ _ _ _ hh hp).1
    simp only at this
    omega
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.retract (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.retract r) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.retract r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

set_option maxHeartbeats 0 in
theorem Refs.clear (R : Refs S c H) (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (μ : Msg Ag A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.clear μ) D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.clear μ)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> ref_tac h K R x

theorem kept_comm {x y : Ag} (hxy : x ≠ y) {μ : Msg Ag A} {r : Att Ag} {g : A} {y₁ : Ag}
    (hk : .recd (.no r g y₁) ∈ c y₁ ∨ .send (.retract r y₁) r.by_ ∈ c y₁ ∨
      .recd (.retract r y₁) ∈ c r.by_) :
    let c' := Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y))
    .recd (.no r g y₁) ∈ c' y₁ ∨ .send (.retract r y₁) r.by_ ∈ c' y₁ ∨
      .recd (.retract r y₁) ∈ c' r.by_ := by
  rcases hk with h | h | h
  · exact .inl (recd_comm hxy h)
  · exact .inr (send_comm hxy h)
  · exact .inr (.inr (recd_comm hxy h))

set_option maxHeartbeats 0 in
theorem Refs.communicate (R : Refs S c H) (K : Msgs S c H) (h : Inv S c H) {x y : Ag} (hxy : x ≠ y)
    {μ : Msg Ag A} (hs : .send μ y ∈ c x) :
    Refs S (Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)))
      H := by
  constructor
  case no_own =>
    have k0 := R.no_own; have k1 := R.no_from; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case no_from =>
    have k0 := R.no_from; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case un_rec =>
    have k0 := R.un_rec; have k1 := R.un_from; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case un_from =>
    have k0 := R.un_from; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case ret_from =>
    have k0 := R.ret_from; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case refused =>
    have k0 := R.refused; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case refused_num =>
    have k0 := R.refused_num; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case declined =>
    have k0 := R.declined; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case refused_unique =>
    have k0 := R.refused_unique; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case refused_declined =>
    have k0 := R.refused_declined; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case fresh_rec =>
    intro r g y₁ a1 a2
    rw [mem_comm hxy] at a1
    have a1 : .recd (.att r g) ∈ c y₁ ∨ (y₁ = y ∧ μ = .att r g) := by grind
    have a3 : .recd (.no r g y₁) ∉ c r.by_ ∧ .send (.no r g y₁) r.by_ ∉ c y₁ ∧
        .refused g r y₁ ∉ c r.by_ := by
      rcases a1 with a1 | ⟨rfl, rfl⟩
      · exact R.fresh_rec _ _ _ a1 a2
      · exact R.fresh_send _ _ _ _ hs a2
    have a4 := R.no_from
    clear R K h
    simp only [mem_comm hxy]
    grind
  case fresh_send =>
    have k0 := R.fresh_send; have k1 := R.no_from; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case once_rec =>
    have k0 := R.once_rec; have k1 := R.once_send; have k2 := R.no_from; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case once_send =>
    have k0 := R.once_send; clear R K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case kept_rec =>
    intro r g y₁ a1 a2
    rw [mem_comm hxy] at a1
    have a1 : .recd (.no r g y₁) ∈ c r.by_ ∨ (r.by_ = y ∧ μ = .no r g y₁) := by grind
    rcases a1 with a1 | ⟨rfl, rfl⟩
    · exact kept_comm hxy (R.kept_rec _ _ _ a1 a2)
    · obtain ⟨rfl, -⟩ := R.no_from _ _ _ _ _ hs
      exact kept_comm hxy (R.kept_send _ _ _ hs a2)
  case kept_send =>
    intro r g y₁ a1 a2
    rw [mem_comm hxy] at a1
    have a1 : .send (.no r g y₁) r.by_ ∈ c y₁ := by grind
    exact kept_comm hxy (R.kept_send _ _ _ a1 a2)
  case kept_refused =>
    intro r g y₁ a1 a2
    rw [mem_comm hxy] at a1
    have a1 : .refused g r y₁ ∈ c r.by_ := by grind
    exact kept_comm hxy (R.kept_refused _ _ _ a1 a2)

/-- Atoms of other kinds may be added. -/
theorem Refs.other (R : Refs S c H) {c' : PConf Ag Atom Vol A}
    (hc : ∀ x b, ¬ b.Other → (b ∈ c' x ↔ b ∈ c x)) : Refs S c' H := by
  have e1 := fun x μ => hc x (.recd μ) id
  have e2 := fun x μ y => hc x (.send μ y) id
  have e3 := fun x k => hc x (.count k) id
  have e4 := fun x g r y => hc x (.refused g r y) id
  have e5 := fun x k a g => hc x (.prop k a g) id
  have e6 := fun x g r y => hc x (.declined g r y) id
  constructor <;> simp only [e1, e2, e3, e4, e5, e6]
  · exact R.no_own
  · exact R.no_from
  · exact R.un_rec
  · exact R.un_from
  · exact R.ret_from
  · exact R.refused
  · exact R.refused_num
  · exact R.declined
  · exact R.refused_unique
  · exact R.refused_declined
  · exact R.fresh_rec
  · exact R.fresh_send
  · exact R.once_rec
  · exact R.once_send
  · exact R.kept_rec
  · exact R.kept_send
  · exact R.kept_refused

theorem Refs.loc (wf : S.WF) (h : Inv S c H) (K : Msgs S c H) (R : Refs S c H) {x : Ag}
    {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N) :
    Refs S (Function.update c x ((c x \ D) ∪ N)) (H.next N l) := by
  cases l
  case willing => exact R.willing K wf h _ hf
  case withdraw => exact R.withdraw K wf h _ hf
  case propose => exact R.propose K wf h _ hf
  case attempt => exact R.attempt K wf h _ hf
  case voteYes => exact R.voteYes K wf h _ hf
  case voteNo => exact R.voteNo K wf h _ hf
  case voteUnwilling => exact R.voteUnwilling K wf h _ hf
  case commit => exact R.commit K wf h _ _ hf
  case abort => exact R.abort K wf h _ _ hf
  case giveUp => exact R.giveUp K wf h _ _ hf
  case dropGiveUp => exact R.dropGiveUp K wf h _ _ hf
  case closeCommit => exact R.closeCommit K wf h _ _ hf
  case closeAbort => exact R.closeAbort K wf h _ hf
  case wound => exact R.woundR K wf h _ hf
  case drop => exact R.drop K wf h _ hf
  case retract => exact R.retract K wf h _ hf
  case clear => exact R.clear K wf h _ hf

end Grassroots.IVMAT
