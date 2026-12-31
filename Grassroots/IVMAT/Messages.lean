/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the
facts of the messages from which the proof of Lemma (Termination) has its items (a) and (b).
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Invariants

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- Where the messages of each attempt are. -/
structure Msgs (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) (H : Hist Ag A) : Prop where
  send_att : ∀ x r g y, .send (.att r g) y ∈ c x → x = r.by_ ∧ .recd (.att r g) ∉ c y ∧ .voted r ∉ c y
  voted_att : ∀ x r g, .voted r ∈ c x → .recd (.att r g) ∉ c x
  voted_atts : ∀ x r, .voted r ∈ c x → ∃ g, (r, g) ∈ H.atts
  undecided : ∀ r g, (r, g) ∈ H.atts → r ∉ H.com → r ∉ H.abt →
    .recd (.att r g) ∈ c r.by_ ∧ .busy r ∈ c r.by_ ∧ .prop r.num r.try_ g ∈ c r.by_
  votes : ∀ r g y, (r, g) ∈ H.atts → r ∉ H.com → r ∉ H.abt → y ∈ S.voters g → y ≠ r.by_ →
    .send (.att r g) y ∈ c r.by_ ∨ (.recd (.att r g) ∈ c y ∧ .busy r ∉ c y) ∨
    .recd (.yes r g y) ∈ c r.by_ ∨ .send (.yes r g y) r.by_ ∈ c y ∨
    .recd (.no r g y) ∈ c r.by_ ∨ .send (.no r g y) r.by_ ∈ c y ∨
    .recd (.unwilling r y) ∈ c r.by_ ∨ .send (.unwilling r y) r.by_ ∈ c y
  committed : ∀ r g y, (r, g) ∈ H.atts → r ∈ H.com → y ∈ S.voters g → y ≠ r.by_ →
    .recd (.commit r g) ∈ c y ∨ .send (.commit r g) y ∈ c r.by_ ∨
    (.recd (.att r g) ∉ c y ∧ .send (.att r g) y ∉ c r.by_)
  aborted : ∀ r g y, (r, g) ∈ H.atts → r ∈ H.abt → y ∈ S.voters g → y ≠ r.by_ →
    .recd (.abort r) ∈ c y ∨ .send (.abort r) y ∈ c r.by_ ∨
    (.recd (.att r g) ∉ c y ∧ .send (.att r g) y ∉ c r.by_)
  abort_send : ∀ x r y, .send (.abort r) y ∈ c x → x = r.by_
  wound_rec : ∀ x r y, .recd (.wound r y) ∈ c x → ∃ g, (r, g) ∈ H.atts
  wound_send_att : ∀ x r y z, .send (.wound r y) z ∈ c x → ∃ g, (r, g) ∈ H.atts
  no_rec : ∀ x r g y, .recd (.no r g y) ∈ c x → (r, g) ∈ H.atts ∧ y ∈ S.voters g ∧ y ≠ r.by_
  no_send : ∀ x r g y z, .send (.no r g y) z ∈ c x →
    (r, g) ∈ H.atts ∧ y ∈ S.voters g ∧ y ≠ r.by_
  unwilling_rec : ∀ x r y, .recd (.unwilling r y) ∈ c x →
    ∃ g, (r, g) ∈ H.atts ∧ y ∈ S.guards g ∧ y ≠ r.by_
  unwilling_send : ∀ x r y z, .send (.unwilling r y) z ∈ c x →
    ∃ g, (r, g) ∈ H.atts ∧ y ∈ S.guards g ∧ y ≠ r.by_
  own : ∀ x r y, .recd (.wound r y) ∈ c x → x = y ∨ x = r.by_
  wound_send : ∀ x r y z, .send (.wound r y) z ∈ c x → z = r.by_
  wounded : ∀ r g y, (r, g) ∈ H.atts → r ∉ H.com → r ∉ H.abt → .recd (.wound r y) ∈ c y → y ≠ r.by_ →
    .send (.wound r y) r.by_ ∈ c y ∨ .recd (.wound r y) ∈ c r.by_

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem Msgs.initial : Msgs S (fun _ => ∅) (⟨∅, ∅, ∅⟩ : Hist Ag A) := by
  constructor <;> simp

theorem Inv.att_ext (_ : Inv S c H) (r r' : Att Ag) (h1 : r.by_ = r'.by_) (h2 : r.num = r'.num) (h3 : r.try_ = r'.try_) : r = r' := by
  cases r; cases r'; simp_all

/-- The proof of each fact after a transition, from the facts that it needs. -/
macro "msg_tac" h:ident K:ident x:ident : tactic => `(tactic| (
  constructor
  case' send_att =>
    have k0 := ($K).send_att; have k1 := ($K).voted_att; have k2 := ($K).voted_atts; have k3 := ($h).rec_att; have k4 := ($h).atts_prop; have k5 := ($h).send_att; have k6 := ($h).atts_fun; have k7 := ($K).undecided; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' voted_att =>
    have k0 := ($K).voted_att; have k1 := ($K).send_att; have k2 := ($K).voted_atts; have k3 := ($h).rec_att; have k4 := ($h).atts_prop; have k5 := ($h).atts_fun; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' voted_atts =>
    have k0 := ($K).voted_atts; have k1 := ($h).rec_att; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' undecided =>
    have k0 := ($K).undecided; have ke := ($h).att_ext; have k2 := ($h).prop_unique; have k3 := ($h).atts_fun; have k4 := ($h).rec_att; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' votes =>
    intro r₁ g₁ y₁ a1 a2 a3 a4 a5
    have v := ($K).votes r₁ g₁ y₁; have u := ($K).undecided r₁ g₁
    have v1 := ($h).atts_fun r₁ g₁; have v2 := fun x g => ($h).rec_att x r₁ g
    have v4 := fun x => ($h).abort_rec x r₁
    have v5 := fun x g => ($h).commit_rec x r₁ g; have v6 := ($h).dec_once r₁
    clear $K $h
    (try simp only [Hist.next, mem_upd] at a1 a2 a3 ⊢)
    (try simp at a1 a2 a3 ⊢)
    by_cases e1 : y₁ = $x <;> by_cases e2 : r₁.by_ = $x <;> simp only [e1, e2, true_and, false_and, not_true_eq_false, not_false_eq_true, false_or, or_false, true_implies, false_implies, and_true] <;> first | done | grind (branches := 40) | skip
  case' committed =>
    have k0 := ($K).committed; have k1 := ($K).send_att; have k2 := ($h).atts_fun; have k3 := ($h).rec_att; have k4 := ($h).dec_atts; have k5 := ($h).atts_prop; have k6 := ($h).dec_once; have k7 := ($h).abort_rec; have k8 := ($h).commit_rec; have k9 := ($h).commit_send; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' aborted =>
    have k0 := ($K).aborted; have k1 := ($K).send_att; have k2 := ($K).voted_att; have k3 := ($h).atts_fun; have k4 := ($h).rec_att; have k5 := ($h).dec_atts; have k6 := ($h).atts_prop; have k7 := ($h).dec_once; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' abort_send =>
    have k0 := ($K).abort_send; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' wound_rec =>
    have k0 := ($K).wound_rec; have k1 := ($h).busy_rec; have k2 := ($h).rec_att; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' wound_send_att =>
    have k0 := ($K).wound_send_att; have k1 := ($h).busy_rec; have k2 := ($h).rec_att; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' no_rec =>
    have k0 := ($K).no_rec; have k1 := ($h).rec_att; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' no_send =>
    have k0 := ($K).no_send; have k1 := ($h).rec_att; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' unwilling_rec =>
    have k0 := ($K).unwilling_rec; have k1 := ($h).rec_att; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' unwilling_send =>
    have k0 := ($K).unwilling_send; have k1 := ($h).rec_att; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' own =>
    have k0 := ($K).own; have k1 := ($K).wound_send; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' wound_send =>
    have k0 := ($K).wound_send; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' wounded =>
    have k0 := ($K).wounded; have k1 := ($K).undecided; have k2 := ($h).atts_fun; have k3 := ($h).rec_att; have k4 := ($h).busy_rec; have k5 := ($h).abort_rec; have k6 := ($h).commit_rec; have k7 := ($K).wound_rec; clear $K $h; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 25) | skip
  ))

set_option maxHeartbeats 0 in
theorem Msgs.willing (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.willing i) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.willing i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.withdraw (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.withdraw i) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.withdraw i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.propose (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.propose g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.propose g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.attempt (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.attempt k) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.attempt k)) := by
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
  msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.voteYes (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteYes r) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteYes r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.voteNo (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteNo r) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteNo r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.voteUnwilling (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteUnwilling r) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteUnwilling r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.commit (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.commit r g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.commit r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.abort (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.abort r g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.abort r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.giveUp (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.giveUp r g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.giveUp r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.closeCommit (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeCommit r g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.closeCommit r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.closeAbort (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeAbort r) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.closeAbort r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.woundR (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.wound r) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.wound r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.drop (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.drop k) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.drop k)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.dropGiveUp (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.dropGiveUp k g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.dropGiveUp k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf with
  | dropGiveUp hp hg ha =>
  rename_i a
  have ka : ∀ r : Att Ag, .recd (.att r g) ∈ c x → r.by_ = x → r.num = k → r.try_ ≠ a := by
    rintro ⟨_, _, _⟩ h1 rfl rfl rfl
    exact ha h1
  msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.retract (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.retract r) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.retract r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem Msgs.clear (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (μ : Msg Ag A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.clear μ) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.clear μ)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> msg_tac h K x

set_option maxHeartbeats 0 in
theorem recd_comm {x y z : Ag} (hxy : x ≠ y) {μ m : Msg Ag A} (hm : PAtom.recd m ∈ c z) :
    .recd m ∈ Function.update (Function.update c x (c x \ {.send μ y})) y
      (insert (.recd μ) (c y)) z := by
  rw [mem_comm hxy]; grind

theorem send_comm {x y z t : Ag} (hxy : x ≠ y) {μ m : Msg Ag A} (hm : PAtom.send m t ∈ c z) :
    .send m t ∈ Function.update (Function.update c x (c x \ {.send μ y})) y
      (insert (.recd μ) (c y)) z ∨
    .recd m ∈ Function.update (Function.update c x (c x \ {.send μ y})) y
      (insert (.recd μ) (c y)) t := by
  by_cases e : (.send m t : PAtom Ag Atom Vol A) = .send μ y
  · simp only [PAtom.send.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    right; simp
  · left; rw [mem_comm hxy]; grind

theorem busy_comm {x y z : Ag} (hxy : x ≠ y) {μ : Msg Ag A} {r : Att Ag} :
    PAtom.busy r ∈ Function.update (Function.update c x (c x \ {.send μ y})) y
      (insert (.recd μ) (c y)) z ↔ .busy r ∈ c z := by
  rw [mem_comm hxy]; grind

set_option maxHeartbeats 0 in
theorem Msgs.communicate (K : Msgs S c H) (h : Inv S c H) {x y : Ag} (hxy : x ≠ y) {μ : Msg Ag A}
    (hs : .send μ y ∈ c x) :
    Msgs S (Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)))
      H := by
  constructor
  case send_att =>
    have k0 := K.send_att; have k1 := h.send_att; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case voted_att =>
    have k0 := K.voted_att; have k1 := K.send_att; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case voted_atts =>
    have k0 := K.voted_atts; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case undecided =>
    have k0 := K.undecided; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case votes =>
    intro r₁ g₁ y₁ a1 a2 a3 a4 a5
    have kr := fun z m (hm : PAtom.recd m ∈ c z) => recd_comm (μ := μ) hxy hm
    have ks := fun z t m (hm : PAtom.send m t ∈ c z) => send_comm (μ := μ) hxy hm
    have hb := busy_comm (c := c) (μ := μ) hxy (z := y₁) (r := r₁)
    rcases K.votes r₁ g₁ y₁ a1 a2 a3 a4 a5 with v | v | v | v | v | v | v | v
    · rcases ks _ _ _ v with v' | v'
      · exact .inl v'
      · refine .inr (.inl ⟨v', fun hh => ?_⟩)
        obtain ⟨g', h5, -⟩ := h.busy_rec _ _ (hb.1 hh)
        have e := h.atts_fun _ _ _ (h.rec_att _ _ _ h5).1 a1
        subst e
        exact (K.send_att _ _ _ _ v).2.1 h5
    · exact .inr (.inl ⟨kr _ _ v.1, fun hh => v.2 (hb.1 hh)⟩)
    · exact .inr (.inr (.inl (kr _ _ v)))
    · rcases ks _ _ _ v with v' | v' <;> tauto
    · have := kr _ _ v; tauto
    · rcases ks _ _ _ v with v' | v' <;> tauto
    · have := kr _ _ v; tauto
    · rcases ks _ _ _ v with v' | v' <;> tauto
  case committed =>
    have k0 := K.committed; have k1 := K.send_att; have k2 := h.send_att; have k3 := h.commit_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case aborted =>
    have k0 := K.aborted; have k1 := K.send_att; have k2 := h.send_att; have k3 := K.abort_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case abort_send =>
    have k0 := K.abort_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case wound_rec =>
    have k0 := K.wound_rec; have k1 := K.wound_send_att; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case wound_send_att =>
    have k0 := K.wound_send_att; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case no_rec =>
    have k0 := K.no_rec; have k1 := K.no_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case no_send =>
    have k0 := K.no_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case unwilling_rec =>
    have k0 := K.unwilling_rec; have k1 := K.unwilling_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case unwilling_send =>
    have k0 := K.unwilling_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case own =>
    have k0 := K.own; have k1 := K.wound_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case wound_send =>
    have k0 := K.wound_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)
  case wounded =>
    have k0 := K.wounded; have k1 := K.wound_send; clear K h; intros; (try simp only [mem_comm hxy] at *); grind (branches := 25)

/-- Atoms of other kinds may be added. -/
theorem Msgs.other (K : Msgs S c H) {c' : PConf Ag Atom Vol A}
    (hc : ∀ x b, ¬ b.Other → (b ∈ c' x ↔ b ∈ c x)) : Msgs S c' H := by
  have e1 := fun x μ => hc x (.recd μ) id
  have e2 := fun x μ y => hc x (.send μ y) id
  have e3 := fun x r => hc x (.busy r) id
  have e4 := fun x r => hc x (.voted r) id
  have e5 := fun x k a g => hc x (.prop k a g) id
  constructor <;> simp only [e1, e2, e3, e4, e5]
  · exact K.send_att
  · exact K.voted_att
  · exact K.voted_atts
  · exact K.undecided
  · exact K.votes
  · exact K.committed
  · exact K.aborted
  · exact K.abort_send
  · exact K.wound_rec
  · exact K.wound_send_att
  · exact K.no_rec
  · exact K.no_send
  · exact K.unwilling_rec
  · exact K.unwilling_send
  · exact K.own
  · exact K.wound_send
  · exact K.wounded

theorem Msgs.loc (wf : S.WF) (h : Inv S c H) (K : Msgs S c H) {x : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next N l) := by
  cases l
  case willing => exact K.willing wf h _ hf
  case withdraw => exact K.withdraw wf h _ hf
  case propose => exact K.propose wf h _ hf
  case attempt => exact K.attempt wf h _ hf
  case voteYes => exact K.voteYes wf h _ hf
  case voteNo => exact K.voteNo wf h _ hf
  case voteUnwilling => exact K.voteUnwilling wf h _ hf
  case commit => exact K.commit wf h _ _ hf
  case abort => exact K.abort wf h _ _ hf
  case giveUp => exact K.giveUp wf h _ _ hf
  case dropGiveUp => exact K.dropGiveUp wf h _ _ hf
  case closeCommit => exact K.closeCommit wf h _ _ hf
  case closeAbort => exact K.closeAbort wf h _ hf
  case wound => exact K.woundR wf h _ hf
  case drop => exact K.drop wf h _ hf
  case retract => exact K.retract wf h _ hf
  case clear => exact K.clear wf h _ hf

end Grassroots.IVMAT
