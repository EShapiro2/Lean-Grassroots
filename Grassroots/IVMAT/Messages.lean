/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): where the messages and the
votes of an attempt are, for the proof of Lemma (Termination).
Source: EShapiro2/IVMAT, commit 59d396a, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Invariants
import Mathlib.Data.Set.Finite.Lemmas

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- Where the messages and the votes of each attempt are. -/
structure Msgs [LinearOrder Ag] (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) (H : Hist Ag A) : Prop where
  send_once : ∀ x e g y, .send (.att e g) y ∈ c x → x = e.by_ ∧ (∀ g', .recd (.att e g') ∉ c y) ∧ (∀ g' m, .line e g' m ∉ c y) ∧ ∀ g', .voted e g' ∉ c y
  att_once : ∀ x e g, .recd (.att e g) ∈ c x → (∀ g' m, .line e g' m ∉ c x) ∧ ∀ g', .voted e g' ∉ c x
  line_once : ∀ x e g m, .line e g m ∈ c x → (∀ g' m', .line e g' m' ∈ c x → m' = m) ∧ ∀ g', .voted e g' ∉ c x
  voted_ok : ∀ x e g, .voted e g ∈ c x → (e, g) ∈ H.atts ∧ x ∈ S.voters g ∧ x ≠ e.by_
  att_sent : ∀ x e g y, .send (.att e g) y ∈ c x → .sent e y ∈ c e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt
  rec_sent : ∀ y e g, .recd (.att e g) ∈ c y → .sent e y ∈ c e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt
  line_sent : ∀ y e g m, .line e g m ∈ c y → .sent e y ∈ c e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt
  voted_sent : ∀ y e g, .voted e g ∈ c y → .sent e y ∈ c e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt
  opened : ∀ e g, (e, g) ∈ H.atts → e ∉ H.com → e ∉ H.abt → .asked e.num e.try_ g ∈ c e.by_ ∧ ∃ y, .sent e y ∈ c e.by_
  sent_before : ∀ x e y g z, .sent e y ∈ c x → (e, g) ∈ H.atts → z ∈ S.voters g → z < y → .sent e z ∈ c x ∧ .recd (.yes e z) ∈ c x
  no_rec : ∀ x e y, .recd (.no e y) ∈ c x → x = e.by_ ∧ y ≠ e.by_ ∧ ∃ g, (e, g) ∈ H.atts ∧ y ∈ S.voters g ∧ (∀ g', .recd (.att e g') ∉ c y) ∧ (∀ g' m, .line e g' m ∉ c y) ∧ ∀ z g', .send (.att e g') y ∉ c z
  no_send : ∀ x e y z, .send (.no e y) z ∈ c x → z = e.by_ ∧ y ≠ e.by_ ∧ ∃ g, (e, g) ∈ H.atts ∧ y ∈ S.voters g ∧ (∀ g', .recd (.att e g') ∉ c y) ∧ (∀ g' m, .line e g' m ∉ c y) ∧ ∀ z g', .send (.att e g') y ∉ c z
  no_sent : ∀ x e y, .recd (.no e y) ∈ c x ∨ (∃ z, .send (.no e y) z ∈ c x) → .sent e y ∈ c e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt
  votes : ∀ x e y g, .sent e y ∈ c x → (e, g) ∈ H.atts → .send (.att e g) y ∈ c x ∨ .recd (.att e g) ∈ c y ∨ ((∃ m, .line e g m ∈ c y) ∧ ∀ b, .busy e g b ∉ c y) ∨ (.recd (.yes e y) ∈ c x ∨ .send (.yes e y) x ∈ c y) ∨ .recd (.no e y) ∈ c x ∨ .send (.no e y) x ∈ c y
  committed : ∀ e g y, (e, g) ∈ H.atts → e ∈ H.com → y ∈ S.voters g → y ≠ e.by_ → .recd (.commit e g) ∈ c y ∨ .send (.commit e g) y ∈ c e.by_ ∨ ((∀ g', .recd (.att e g') ∉ c y) ∧ (∀ g' m, .line e g' m ∉ c y) ∧ ∀ z g', .send (.att e g') y ∉ c z)
  aborted : ∀ e g y, e ∈ H.abt → y ≠ e.by_ → ((∃ x, .send (.att e g) y ∈ c x) ∨ .recd (.att e g) ∈ c y ∨ (∃ m, .line e g m ∈ c y) ∨ .voted e g ∈ c y) → .recd (.abort e) ∈ c y ∨ .send (.abort e) y ∈ c e.by_ ∨ .voted e g ∈ c y ∧ (.recd (.retry e) ∈ c y ∨ .send (.retry e) y ∈ c e.by_)

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem Msgs.initial : Msgs S (fun _ => ∅) (⟨∅, ∅, ∅⟩ : Hist Ag A) := by
  constructor <;> simp

/-- The proof of each fact after a transition, from the facts that it needs. -/
macro "msg_tac" h:ident K:ident x:ident w:ident : tactic => `(tactic| (
  constructor
  case' send_once =>
    have h0 := ($K).send_once; have h1 := ($K).att_sent; have h2 := ($h).att_send; have h3 := ($h).sent_ok; have h4 := ($h).asked_unique; have h5 := ($h).att_rec; have h6 := ($h).line_ok; have h7 := ($h).atts_asked; have h8 := ($K).voted_ok; have h9 := ($h).dec_atts; have h10 := ($h).atts_fun; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' att_once =>
    have h0 := ($K).att_once; have h1 := ($K).line_sent; have h2 := ($K).voted_sent; have h3 := ($h).sent_ok; have h4 := ($h).asked_unique; have h5 := ($h).att_rec; have h6 := ($h).line_ok; have h7 := ($h).atts_asked; have h8 := ($K).voted_ok; have h9 := ($h).dec_atts; have h10 := ($K).line_once; have h11 := ($h).atts_fun; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' line_once =>
    have h0 := ($K).line_once; have h1 := ($K).att_once; have h2 := ($h).line_ok; have h3 := ($h).atts_fun; have h4 := ($h).att_rec; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' voted_ok =>
    have h0 := ($K).voted_ok; have h1 := ($h).line_ok; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' att_sent =>
    have h0 := ($K).att_sent; have h1 := ($h).sent_ok; have h2 := ($h).att_send; have h3 := ($K).send_once; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' rec_sent =>
    have h0 := ($K).rec_sent; have h1 := ($h).sent_ok; have h2 := ($h).att_rec; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' line_sent =>
    have h0 := ($K).line_sent; have h1 := ($h).sent_ok; have h2 := ($h).line_ok; have h3 := ($K).rec_sent; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' voted_sent =>
    have h0 := ($K).voted_sent; have h1 := ($h).sent_ok; have h2 := ($K).voted_ok; have h3 := ($K).line_sent; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' opened =>
    have h0 := ($K).opened; have h1 := ($h).asked_unique; have h2 := ($h).waits_ok; have h3 := ($h).atts_fun; have h4 := ($h).sent_ok; have h5 := ($h).atts_asked; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' sent_before =>
    have h0 := ($K).sent_before; have h1 := ($h).sent_ok; have h2 := ($h).atts_fun; have h3 := ($h).asked_unique; have h4 := ($h).atts_asked; have h5 := ($h).dec_atts; have h6 := ($h).atts_le; have h7 := ($h).yes_rec; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' no_rec =>
    have h0 := ($K).no_rec; have h1 := ($h).line_ok; have h2 := ($K).att_sent; have h3 := ($h).sent_ok; have h4 := ($h).dec_atts; have h5 := ($h).atts_asked; have h6 := ($h).asked_unique; have h7 := ($K).no_send; have h8 := ($h).atts_fun; have h9 := ($h).att_send; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' no_send =>
    have h0 := ($K).no_send; have h1 := ($h).line_ok; have h2 := ($K).att_once; have h3 := ($K).send_once; have h4 := ($K).line_once; have h5 := ($h).sent_ok; have h6 := ($h).dec_atts; have h7 := ($h).atts_asked; have h8 := ($h).asked_unique; have h9 := ($h).atts_fun; have h10 := ($h).att_rec; have h11 := ($h).att_send; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' no_sent =>
    have h0 := ($K).no_sent; have h1 := ($K).line_sent; have h2 := ($h).sent_ok; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' votes =>
    intro x1 e1 y1 g1 j1 j2; have i0 := ($K).votes x1 e1 y1 g1; have i1 := ($h).sent_ok x1 e1 y1; have i2 := fun g' => ($h).atts_fun e1 g1 g'; have i3 := fun b => ($h).busy_line y1 e1 g1 b; have i4 := fun g a g' => ($h).atts_asked e1 g a g'; have i5 := ($h).dec_atts e1; have i6 := fun g => ($h).commit_rec y1 e1 g; have i7 := ($h).abort_rec y1 e1; have i8 := fun m => ($h).line_ok y1 e1 g1 m; have i9 := fun m => ($K).line_once y1 e1 g1 m; have i10 := fun k a g a' g' => ($h).asked_unique x1 k a g a' g'; have i11 := fun y => ($h).waits_ok x1 e1 y; have i12 := fun g => ($K).att_once y1 e1 g; have i13 := fun g => ($h).att_rec y1 e1 g; clear $K $h; by_cases q1 : x1 = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  case' committed =>
    intro e1 g1 y1 j1 j2 j3 j4; have i0 := ($K).committed e1 g1 y1; have i1 := fun g' => ($h).atts_fun e1 g1 g'; have i2 := fun y => ($h).sent_ok e1.by_ e1 y; have i3 := ($h).dec_atts e1; have i4 := fun g => ($h).commit_rec y1 e1 g; have i5 := fun g m => ($K).line_once y1 e1 g m; have i6 := fun x g => ($K).send_once x e1 g y1; have i7 := ($h).dec_once e1; have i8 := ($h).abort_rec y1 e1; have i9 := fun g m => ($h).line_ok y1 e1 g m; have i10 := fun g => ($h).att_rec y1 e1 g; have i11 := fun x g => ($h).att_send x e1 g y1; have i12 := fun g => ($K).att_once y1 e1 g; have i13 := fun g b => ($h).own $x e1 g b; have i14 := fun g a g' => ($h).atts_asked e1 g a g'; have i15 := fun k a g a' g' => ($h).asked_unique e1.by_ k a g a' g'; have i16 := $w g1; clear $K $h; by_cases q1 : e1.by_ = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  case' aborted =>
    intro e1 g1 y1 j1 j2 j3; have i0 := ($K).aborted e1 g1 y1; have i1 := fun x => ($K).att_sent x e1 g1 y1; have i2 := ($K).rec_sent y1 e1 g1; have i3 := fun m => ($K).line_sent y1 e1 g1 m; have i4 := ($K).voted_sent y1 e1 g1; have i5 := fun y => ($h).sent_ok e1.by_ e1 y; have i6 := fun g' => ($h).atts_fun e1 g1 g'; have i7 := ($h).dec_once e1; have i8 := fun g => ($h).commit_rec y1 e1 g; have i9 := fun y => ($K).no_rec e1.by_ e1 y; have i10 := fun x => ($h).att_send x e1 g1 y1; have i11 := ($h).att_rec y1 e1 g1; have i12 := fun m => ($h).line_ok y1 e1 g1 m; have i13 := ($K).voted_ok y1 e1 g1; have i14 := fun y => ($K).sent_before e1.by_ e1 y g1 y1; have i15 := fun k a g a' g' => ($h).asked_unique e1.by_ k a g a' g'; have i16 := fun y => ($h).yes_rec e1.by_ e1 y; have i17 := fun y g b => ($h).busy_line y e1 g b; have i18 := fun z => ($K).sent_before e1.by_ e1 y1 g1 z; have i19 := fun g => ($K).voted_ok y1 e1 g; have i20 := fun m => ($K).line_once y1 e1 g1 m; have i21 := fun b => ($h).busy_line y1 e1 g1 b; have i22 := fun x => ($K).send_once x e1 g1 y1; have i23 := ($K).att_once y1 e1 g1; have i24 := fun g a g' => ($h).atts_asked e1 g a g'; have i25 := ($h).dec_atts e1; clear $K $h; by_cases q1 : e1.by_ = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  ))

macro "msg_tac2" h:ident K:ident x:ident w:ident n:ident l:ident r:ident : tactic => `(tactic| (
  constructor
  case' send_once =>
    intro x1 ⟨b1, n1, t1⟩ g1 y1 j; have i0 := ($K).send_once x1 (⟨b1, n1, t1⟩ : Att _) g1 y1; have i1 := fun g => ($K).rec_sent y1 (⟨b1, n1, t1⟩ : Att _) g; have i2 := fun g m => ($K).line_sent y1 (⟨b1, n1, t1⟩ : Att _) g m; have i3 := fun g => ($K).voted_sent y1 (⟨b1, n1, t1⟩ : Att _) g; have i4 := fun y => ($h).sent_ok $x (⟨b1, n1, t1⟩ : Att _) y; have i5 := fun g => ($h).att_rec y1 (⟨b1, n1, t1⟩ : Att _) g; have i6 := fun g m => ($h).line_ok y1 (⟨b1, n1, t1⟩ : Att _) g m; have i7 := fun g => ($K).voted_ok y1 (⟨b1, n1, t1⟩ : Att _) g; have i8 := fun g g' => ($h).atts_fun (⟨b1, n1, t1⟩ : Att _) g g'; have i9 := ($h).dec_atts (⟨b1, n1, t1⟩ : Att _); have i10 := fun g => ($h).att_send x1 (⟨b1, n1, t1⟩ : Att _) g y1; have i90 := $n; have i91 := $l y1; clear $K $h; by_cases q1 : x1 = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  case' att_once =>
    intro y1 ⟨b1, n1, t1⟩ g1 j; have i0 := ($K).att_once y1 (⟨b1, n1, t1⟩ : Att _) g1; have i1 := fun g => ($h).att_rec y1 (⟨b1, n1, t1⟩ : Att _) g; have i2 := fun g m => ($h).line_ok y1 (⟨b1, n1, t1⟩ : Att _) g m; have i3 := fun g => ($K).voted_ok y1 (⟨b1, n1, t1⟩ : Att _) g; have i4 := fun g g' => ($h).atts_fun (⟨b1, n1, t1⟩ : Att _) g g'; have i5 := fun g m => ($K).line_sent y1 (⟨b1, n1, t1⟩ : Att _) g m; have i6 := fun g => ($K).voted_sent y1 (⟨b1, n1, t1⟩ : Att _) g; have i7 := fun y => ($h).sent_ok $x (⟨b1, n1, t1⟩ : Att _) y; have i8 := ($h).dec_atts (⟨b1, n1, t1⟩ : Att _); have i90 := $n; have i91 := $l y1; clear $K $h; by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  case' line_once =>
    have h0 := ($K).line_once; have h1 := ($K).att_once; have h2 := ($h).line_ok; have h3 := ($h).atts_fun; have h4 := ($h).att_rec; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' voted_ok =>
    have h0 := ($K).voted_ok; have h1 := ($h).line_ok; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' att_sent =>
    have h0 := ($K).att_sent; have h1 := ($h).sent_ok; have h2 := ($h).att_send; have h3 := ($K).send_once; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' rec_sent =>
    have h0 := ($K).rec_sent; have h1 := ($h).sent_ok; have h2 := ($h).att_rec; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' line_sent =>
    have h0 := ($K).line_sent; have h1 := ($h).sent_ok; have h2 := ($h).line_ok; have h3 := ($K).rec_sent; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' voted_sent =>
    have h0 := ($K).voted_sent; have h1 := ($h).sent_ok; have h2 := ($K).voted_ok; have h3 := ($K).line_sent; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' opened =>
    intro ⟨b1, n1, t1⟩ g1 j1 j2 j3; have i0 := ($K).opened (⟨b1, n1, t1⟩ : Att _) g1; have i1 := ($h).atts_pos (⟨b1, n1, t1⟩ : Att _) g1; have i2 := fun y1 => ($h).waits_ok $x (⟨b1, n1, t1⟩ : Att _) y1; have i3 := fun y => ($h).sent_ok $x (⟨b1, n1, t1⟩ : Att _) y; have i4 := fun y => ($h).sent_ok b1 (⟨b1, n1, t1⟩ : Att _) y; have i5 := fun k a g a' g' => ($h).asked_unique $x k a g a' g'; have i6 := fun g a g' => ($h).atts_asked (⟨b1, n1, t1⟩ : Att _) g a g'; have i90 := $n; clear $K $h; by_cases q1 : b1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  case' sent_before =>
    have h0 := ($K).sent_before; have h1 := ($h).sent_ok; have h2 := ($h).atts_fun; have h3 := ($h).asked_unique; have h4 := ($h).atts_asked; have h5 := ($h).dec_atts; have h6 := ($h).atts_le; have h7 := ($h).yes_rec; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' no_rec =>
    intro x1 ⟨b1, n1, t1⟩ y1 j; have i0 := ($K).no_rec x1 (⟨b1, n1, t1⟩ : Att _) y1; have i1 := ($K).no_sent x1 (⟨b1, n1, t1⟩ : Att _) y1; have i2 := fun y => ($h).sent_ok $x (⟨b1, n1, t1⟩ : Att _) y; have i3 := ($h).dec_atts (⟨b1, n1, t1⟩ : Att _); have i4 := fun g => ($h).att_rec y1 (⟨b1, n1, t1⟩ : Att _) g; have i5 := fun g m => ($h).line_ok y1 (⟨b1, n1, t1⟩ : Att _) g m; have i6 := fun g g' => ($h).atts_fun (⟨b1, n1, t1⟩ : Att _) g g'; have i7 := fun g a g' => ($h).atts_asked (⟨b1, n1, t1⟩ : Att _) g a g'; have i8 := fun k a g a' g' => ($h).asked_unique $x k a g a' g'; have i90 := $n; have i91 := $l y1; clear $K $h; by_cases q1 : x1 = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  case' no_send =>
    intro x1 ⟨b1, n1, t1⟩ y1 z1 j; have i0 := ($K).no_send x1 (⟨b1, n1, t1⟩ : Att _) y1 z1; have i1 := ($K).no_sent x1 (⟨b1, n1, t1⟩ : Att _) y1; have i2 := fun y => ($h).sent_ok $x (⟨b1, n1, t1⟩ : Att _) y; have i3 := ($h).dec_atts (⟨b1, n1, t1⟩ : Att _); have i4 := fun g => ($h).att_rec y1 (⟨b1, n1, t1⟩ : Att _) g; have i5 := fun g m => ($h).line_ok y1 (⟨b1, n1, t1⟩ : Att _) g m; have i6 := fun g g' => ($h).atts_fun (⟨b1, n1, t1⟩ : Att _) g g'; have i7 := fun g a g' => ($h).atts_asked (⟨b1, n1, t1⟩ : Att _) g a g'; have i8 := fun k a g a' g' => ($h).asked_unique $x k a g a' g'; have i90 := $n; have i91 := $l y1; clear $K $h; by_cases q1 : x1 = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  case' no_sent =>
    have h0 := ($K).no_sent; have h1 := ($K).line_sent; have h2 := ($h).sent_ok; clear $K $h; intros; (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *); (try simp at *); first | done | grind (branches := 25) | skip
  case' votes =>
    intro x1 e1 y1 g1 j1 j2; have i0 := ($K).votes x1 e1 y1 g1; have i1 := ($h).sent_ok x1 e1 y1; have i2 := fun g' => ($h).atts_fun e1 g1 g'; have i3 := fun b => ($h).busy_line y1 e1 g1 b; have i4 := fun g a g' => ($h).atts_asked e1 g a g'; have i5 := ($h).dec_atts e1; have i6 := fun g => ($h).commit_rec y1 e1 g; have i7 := ($h).abort_rec y1 e1; have i8 := fun m => ($h).line_ok y1 e1 g1 m; have i9 := fun m => ($K).line_once y1 e1 g1 m; have i10 := fun k a g a' g' => ($h).asked_unique x1 k a g a' g'; have i11 := fun y => ($h).waits_ok x1 e1 y; have i12 := fun g => ($K).att_once y1 e1 g; have i13 := fun g => ($h).att_rec y1 e1 g; clear $K $h; by_cases q1 : x1 = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip
  case' committed =>
    first | exact $r |
    (intro ⟨b1, n1, t1⟩ g1 y1 j1 j2 j3 j4; have i0 := ($K).committed (⟨b1, n1, t1⟩ : Att _) g1 y1; have i1 := fun g' => ($h).atts_fun (⟨b1, n1, t1⟩ : Att _) g1 g'; have i2 := fun y => ($h).sent_ok b1 (⟨b1, n1, t1⟩ : Att _) y; have i3 := ($h).dec_atts (⟨b1, n1, t1⟩ : Att _); have i4 := fun g m => ($h).line_ok y1 (⟨b1, n1, t1⟩ : Att _) g m; have i5 := ($h).dec_once (⟨b1, n1, t1⟩ : Att _); have i6 := fun g => ($h).att_rec y1 (⟨b1, n1, t1⟩ : Att _) g; have i7 := fun x g => ($h).att_send x (⟨b1, n1, t1⟩ : Att _) g y1; have i8 := fun g b => ($h).own $x (⟨b1, n1, t1⟩ : Att _) g b; have i90 := $n; have i91 := $l y1; clear $K $h; by_cases q1 : b1 = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip)
  case' aborted =>
    first | exact $r |
    (intro ⟨b1, n1, t1⟩ g1 y1 j1 j2 j3; have i0 := ($K).aborted (⟨b1, n1, t1⟩ : Att _) g1 y1; have i1 := fun x => ($K).att_sent x (⟨b1, n1, t1⟩ : Att _) g1 y1; have i2 := ($K).rec_sent y1 (⟨b1, n1, t1⟩ : Att _) g1; have i3 := fun m => ($K).line_sent y1 (⟨b1, n1, t1⟩ : Att _) g1 m; have i4 := ($K).voted_sent y1 (⟨b1, n1, t1⟩ : Att _) g1; have i5 := fun y => ($h).sent_ok b1 (⟨b1, n1, t1⟩ : Att _) y; have i6 := fun g' => ($h).atts_fun (⟨b1, n1, t1⟩ : Att _) g1 g'; have i7 := ($h).dec_once (⟨b1, n1, t1⟩ : Att _); have i8 := ($K).no_rec b1 (⟨b1, n1, t1⟩ : Att _) y1; have i9 := fun x => ($h).att_send x (⟨b1, n1, t1⟩ : Att _) g1 y1; have i10 := ($h).att_rec y1 (⟨b1, n1, t1⟩ : Att _) g1; have i11 := fun m => ($h).line_ok y1 (⟨b1, n1, t1⟩ : Att _) g1 m; have i12 := ($K).voted_ok y1 (⟨b1, n1, t1⟩ : Att _) g1; have i13 := ($h).dec_atts (⟨b1, n1, t1⟩ : Att _); have i90 := $n; have i91 := $l y1; clear $K $h; by_cases q1 : b1 = $x <;> by_cases q2 : y1 = $x <;> (try simp only [Hist.next, mem_upd, clears, toGuards, cancelHead, sendTo, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, Set.mem_image] at *) <;> (try simp at *) <;> first | done | grind (branches := 30) | skip)
  ))

/-- The voter with the attempt is the last to which its proposer sent it. -/
theorem Msgs.last (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x y : Ag} {g : A} {e : Att Ag} (hy : IsAt S g (c x) e y)
    {a : ℕ} (ha : .asked e.num a g ∈ c x) (z : Ag) (hz : .sent e z ∈ c x) : z ≤ y := by
  by_contra hn
  obtain ⟨-, h2, h3⟩ := hy
  obtain ⟨-, ⟨g', h4, h5, h6⟩, -⟩ := h.sent_ok _ _ _ hz
  obtain rfl := (h.asked_unique _ _ _ _ _ _ ha h4).2
  have hf : ({u | u ∈ S.voters g ∧ y < u} : Set Ag).Finite := (wf.voters_finite g).subset fun _ h => h.1
  obtain ⟨u, hu, hm⟩ := Set.exists_min_image _ id hf ⟨z, h6, not_le.1 hn⟩
  have hle : ∀ v ∈ S.voters g, y < v → u ≤ v := fun v hv hv' => hm v ⟨hv, hv'⟩
  refine h3 u ⟨hu.1, hu.2, hle⟩ ?_
  rcases (hle z h6 (not_le.1 hn)).eq_or_lt with rfl | hl
  · exact hz
  · exact (K.sent_before _ _ _ _ _ hz h5 hu.1 hl).1

/-- The voter with a vote no is the last to which its proposer sent the attempt. -/
theorem Msgs.last_no (K : Msgs S c H) (h : Inv S c H) {x y : Ag} {e : Att Ag} (hn : .recd (.no e y) ∈ c x)
    (hy : .sent e y ∈ c x) (z : Ag) (hz : .sent e z ∈ c x) : z ≤ y := by
  by_contra hl
  obtain ⟨-, ⟨g, h4, h5, h6⟩, h7, h8⟩ := h.sent_ok _ _ _ hy
  have h9 := (K.sent_before _ _ _ _ _ hz h5 h6 (not_le.1 hl)).2
  obtain ⟨-, g', -, -, h10⟩ := h.yes_rec _ _ _ h9
  obtain ⟨b, hb⟩ := (h10.resolve_left h7).resolve_left h8
  obtain ⟨-, m, hm, -⟩ := h.busy_line _ _ _ _ hb
  obtain ⟨-, -, g'', -, -, -, h11, -⟩ := K.no_rec _ _ _ hn
  exact h11 _ _ hm

/-- The attempt is with `y`, or `y` voted no on it. -/
def With (c : PConf Ag Atom Vol A) (e : Att Ag) (g : A) (y : Ag) : Prop :=
  (∃ x, .send (.att e g) y ∈ c x) ∨ .recd (.att e g) ∈ c y ∨ (∃ m, .line e g m ∈ c y) ∨ .voted e g ∈ c y

/-- An atom of an attempt that is with an agent. -/
def PAtom.OfWith : PAtom Ag Atom Vol A → Prop
  | .send (.att _ _) _ | .recd (.att _ _) | .line _ _ _ | .voted _ _ => True
  | _ => False

/-- An atom that says to an agent that an attempt is aborted, or its vote no. -/
def PAtom.OfAbort : PAtom Ag Atom Vol A → Prop
  | .send (.abort _) _ | .recd (.abort _) | .send (.retry _) _ | .recd (.retry _) | .voted _ _ => True
  | _ => False

theorem With.of_upd {x y : Ag} {D N : PLoc Ag Atom Vol A} {e : Att Ag} {g : A} (hN : ∀ b ∈ N, ¬ b.OfWith)
    (hw : With (Function.update c x ((c x \ D) ∪ N)) e g y) : With c e g y := by
  have key : ∀ z (b : PAtom Ag Atom Vol A), b.OfWith → b ∈ Function.update c x ((c x \ D) ∪ N) z → b ∈ c z := fun z b hb hm => by
    rcases mem_upd.1 hm with ⟨rfl, hm | hm⟩ | ⟨-, hm⟩
    · exact hm.1
    · exact absurd hb (hN _ hm)
    · exact hm
  rcases hw with ⟨z, hz⟩ | hz | ⟨m, hz⟩ | hz
  · exact .inl ⟨z, key _ _ trivial hz⟩
  · exact .inr (.inl (key _ _ trivial hz))
  · exact .inr (.inr (.inl ⟨m, key _ _ trivial hz⟩))
  · exact .inr (.inr (.inr (key _ _ trivial hz)))

theorem Msgs.with_sent (K : Msgs S c H) {e : Att Ag} {g : A} {y : Ag} (hw : With c e g y) :
    .sent e y ∈ c e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt := by
  rcases hw with ⟨z, hz⟩ | hz | ⟨m, hz⟩ | hz
  · exact K.att_sent _ _ _ _ hz
  · exact K.rec_sent _ _ _ hz
  · exact K.line_sent _ _ _ _ hz
  · exact K.voted_sent _ _ _ hz

theorem Msgs.with_atts (K : Msgs S c H) (h : Inv S c H) {e : Att Ag} {g : A} {y : Ag} (hw : With c e g y) :
    (e, g) ∈ H.atts ∧ y ∈ S.voters g := by
  rcases hw with ⟨z, hz⟩ | hz | ⟨m, hz⟩ | hz
  · exact ⟨(h.att_send _ _ _ _ hz).1, (h.att_send _ _ _ _ hz).2.1⟩
  · exact ⟨(h.att_rec _ _ _ hz).1, (h.att_rec _ _ _ hz).2.1⟩
  · exact ⟨(h.line_ok _ _ _ _ hz).1, (h.line_ok _ _ _ _ hz).2.1⟩
  · exact ⟨(K.voted_ok _ _ _ hz).1, (K.voted_ok _ _ _ hz).2.1⟩

/-- The fact `aborted`, after a transition of `x` that aborts attempts of `x`. -/
theorem Msgs.aborted_upd (K : Msgs S c H) {x : Ag} {D N : PLoc Ag Atom Vol A} {abt : Set (Att Ag)}
    (hD : ∀ b ∈ D, ¬ b.OfAbort) (hN : ∀ b ∈ N, ¬ b.OfWith)
    (hA : ∀ e g y, e ∈ abt → e ∉ H.abt → y ≠ e.by_ → With c e g y → e.by_ = x ∧
      (.send (.abort e) y ∈ N ∨ .voted e g ∈ c y ∧ .send (.retry e) y ∈ N)) :
    ∀ e g y, e ∈ abt → y ≠ e.by_ →
      ((∃ z, .send (.att e g) y ∈ Function.update c x ((c x \ D) ∪ N) z) ∨
        .recd (.att e g) ∈ Function.update c x ((c x \ D) ∪ N) y ∨
        (∃ m, .line e g m ∈ Function.update c x ((c x \ D) ∪ N) y) ∨
        .voted e g ∈ Function.update c x ((c x \ D) ∪ N) y) →
      .recd (.abort e) ∈ Function.update c x ((c x \ D) ∪ N) y ∨
        .send (.abort e) y ∈ Function.update c x ((c x \ D) ∪ N) e.by_ ∨
        .voted e g ∈ Function.update c x ((c x \ D) ∪ N) y ∧
          (.recd (.retry e) ∈ Function.update c x ((c x \ D) ∪ N) y ∨
            .send (.retry e) y ∈ Function.update c x ((c x \ D) ∪ N) e.by_) := by
  intro e g y h1 h2 h3
  have hw : With c e g y := With.of_upd hN h3
  have up : ∀ z (b : PAtom Ag Atom Vol A), b.OfAbort → b ∈ c z → b ∈ Function.update c x ((c x \ D) ∪ N) z := fun z b hb hm => by
    by_cases hz : z = x
    · subst hz; exact mem_upd.2 (.inl ⟨rfl, .inl ⟨hm, fun hh => hD _ hh hb⟩⟩)
    · exact mem_upd.2 (.inr ⟨hz, hm⟩)
  by_cases ho : e ∈ H.abt
  · rcases K.aborted _ _ _ ho h2 hw with h4 | h4 | ⟨h4, h5 | h5⟩
    · exact .inl (up _ _ trivial h4)
    · exact .inr (.inl (up _ _ trivial h4))
    · exact .inr (.inr ⟨up _ _ trivial h4, .inl (up _ _ trivial h5)⟩)
    · exact .inr (.inr ⟨up _ _ trivial h4, .inr (up _ _ trivial h5)⟩)
  · obtain ⟨rfl, h4 | ⟨h4, h5⟩⟩ := hA _ _ _ h1 ho h2 hw
    · exact .inr (.inl (mem_upd.2 (.inl ⟨rfl, .inr h4⟩)))
    · exact .inr (.inr ⟨up _ _ trivial h4, .inr (mem_upd.2 (.inl ⟨rfl, .inr h5⟩))⟩)

/-- Atoms of other kinds may be added. -/
theorem Msgs.other (K : Msgs S c H) {c' : PConf Ag Atom Vol A} (hc : ∀ x b, ¬ b.Other → (b ∈ c' x ↔ b ∈ c x)) : Msgs S c' H := by
  have e3 := fun x k a g => hc x (.asked k a g) id
  have e4 := fun x e y => hc x (.sent e y) id
  have e6 := fun x μ => hc x (.recd μ) id
  have e7 := fun x μ y => hc x (.send μ y) id
  have e8 := fun x e g m => hc x (.line e g m) id
  have e9 := fun x e g b => hc x (.busy e g b) id
  have e10 := fun x e g => hc x (.voted e g) id
  clear hc
  constructor <;> (try simp only [e3, e4, e6, e7, e8, e9, e10])
  · exact K.send_once
  · exact K.att_once
  · exact K.line_once
  · exact K.voted_ok
  · exact K.att_sent
  · exact K.rec_sent
  · exact K.line_sent
  · exact K.voted_sent
  · exact K.opened
  · exact K.sent_before
  · exact K.no_rec
  · exact K.no_send
  · exact K.no_sent
  · exact K.votes
  · exact K.committed
  · exact K.aborted

set_option maxHeartbeats 0 in
theorem Msgs.communicate (K : Msgs S c H) (h : Inv S c H) {x y : Ag} (hxy : x ≠ y) {μ : Msg Ag A} (hs : .send μ y ∈ c x) :
    Msgs S (Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y))) H := by
  have dn : ∀ z (b : PAtom Ag Atom Vol A),
      b ∈ Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)) z → (z = y ∧ b = .recd μ) ∨ b ∈ c z := by
    intro z b hb
    rcases (mem_comm hxy).1 hb with ⟨rfl, hb | hb⟩ | ⟨rfl, hb, -⟩ | ⟨-, -, hb⟩
    exacts [.inl ⟨rfl, hb⟩, .inr hb, .inr hb, .inr hb]
  have up : ∀ z (b : PAtom Ag Atom Vol A), b ∈ c z → b ≠ .send μ y →
      b ∈ Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)) z := by
    intro z b hb hn
    refine (mem_comm hxy).2 ?_
    by_cases h1 : z = y
    · exact .inl ⟨h1, .inr (h1 ▸ hb)⟩
    · by_cases h2 : z = x
      · exact .inr (.inl ⟨h2, h2 ▸ hb, hn⟩)
      · exact .inr (.inr ⟨h2, h1, hb⟩)
  have mv : ∀ z (ν : Msg Ag A) y1, .send ν y1 ∈ c z →
      .send ν y1 ∈ Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)) z ∨
        .recd ν ∈ Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)) y1 := by
    intro z ν y1 hb
    by_cases h1 : (.send ν y1 : PAtom Ag Atom Vol A) = .send μ y
    · cases h1; exact .inr ((mem_comm hxy).2 (.inl ⟨rfl, .inl rfl⟩))
    · exact .inl (up _ _ hb h1)
  constructor
  case send_once =>
    have h0 := K.send_once; have h1 := h.atts_fun; have h2 := h.att_send; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case att_once =>
    have h0 := K.att_once; have h1 := K.send_once; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case line_once =>
    have h0 := K.line_once; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case voted_ok =>
    have h0 := K.voted_ok; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case att_sent =>
    have h0 := K.att_sent; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case rec_sent =>
    have h0 := K.rec_sent; have h1 := K.att_sent; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case line_sent =>
    have h0 := K.line_sent; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case voted_sent =>
    have h0 := K.voted_sent; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case opened =>
    have h0 := K.opened; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case sent_before =>
    have h0 := K.sent_before; clear h K; intros; (try simp only [mem_comm hxy] at *); grind (branches := 30)
  case no_rec =>
    intro x1 e y1 h1
    have h2 : x1 = e.by_ ∧ y1 ≠ e.by_ ∧ ∃ g, (e, g) ∈ H.atts ∧ y1 ∈ S.voters g ∧ (∀ g', .recd (.att e g') ∉ c y1) ∧
        (∀ g' m, .line e g' m ∉ c y1) ∧ ∀ z g', .send (.att e g') y1 ∉ c z := by
      rcases dn _ _ h1 with ⟨rfl, hq⟩ | h1
      · cases hq; exact K.no_send _ _ _ _ hs
      · exact K.no_rec _ _ _ h1
    obtain ⟨h3, h4, g, h5, h6, h7, h8, h9⟩ := h2
    refine ⟨h3, h4, g, h5, h6, fun g' hh => ?_, fun g' m hh => ?_, fun z g' hh => ?_⟩
    · rcases dn _ _ hh with ⟨rfl, hq⟩ | hh
      · cases hq; exact h9 _ _ hs
      · exact h7 _ hh
    · rcases dn _ _ hh with ⟨-, hh⟩ | hh
      · cases hh
      · exact h8 _ _ hh
    · rcases dn _ _ hh with ⟨-, hh⟩ | hh
      · cases hh
      · exact h9 _ _ hh
  case no_send =>
    intro x1 e y1 z1 h1
    rcases dn _ _ h1 with ⟨-, h1⟩ | h1
    · cases h1
    obtain ⟨h3, h4, g, h5, h6, h7, h8, h9⟩ := K.no_send _ _ _ _ h1
    refine ⟨h3, h4, g, h5, h6, fun g' hh => ?_, fun g' m hh => ?_, fun z g' hh => ?_⟩
    · rcases dn _ _ hh with ⟨rfl, hq⟩ | hh
      · cases hq; exact h9 _ _ hs
      · exact h7 _ hh
    · rcases dn _ _ hh with ⟨-, hh⟩ | hh
      · cases hh
      · exact h8 _ _ hh
    · rcases dn _ _ hh with ⟨-, hh⟩ | hh
      · cases hh
      · exact h9 _ _ hh
  case no_sent =>
    intro x1 e y1 h1
    have h2 : .recd (.no e y1) ∈ c x1 ∨ ∃ z z', .send (.no e y1) z ∈ c z' := by
      rcases h1 with h1 | ⟨z, h1⟩
      · rcases dn _ _ h1 with ⟨rfl, hq⟩ | h1
        · cases hq; exact .inr ⟨_, _, hs⟩
        · exact .inl h1
      · rcases dn _ _ h1 with ⟨-, h1⟩ | h1
        · cases h1
        · exact .inr ⟨_, _, h1⟩
    have h3 : .sent e y1 ∈ c e.by_ ∨ e ∈ H.com ∨ e ∈ H.abt := by
      rcases h2 with h2 | ⟨z, z', h2⟩
      · exact K.no_sent x1 _ _ (.inl h2)
      · exact K.no_sent z' _ _ (.inr ⟨z, h2⟩)
    exact h3.imp_left fun h => up _ _ h (by intro hh; cases hh)
  case votes =>
    intro x1 e y1 g h1 h2
    have h3 : .sent e y1 ∈ c x1 := (dn _ _ h1).resolve_left (by rintro ⟨-, hh⟩; cases hh)
    rcases K.votes _ _ _ _ h3 h2 with h4 | h4 | ⟨⟨m, h4⟩, h5⟩ | (h4 | h4) | h4 | h4
    · exact (mv _ _ _ h4).imp_right .inl
    · exact .inr (.inl (up _ _ h4 (by intro hh; cases hh)))
    · refine .inr (.inr (.inl ⟨⟨m, up _ _ h4 (by intro hh; cases hh)⟩, fun b hb => h5 b ?_⟩))
      exact (dn _ _ hb).resolve_left (by rintro ⟨-, hh⟩; cases hh)
    · exact .inr (.inr (.inr (.inl (.inl (up _ _ h4 (by intro hh; cases hh))))))
    · exact .inr (.inr (.inr (.inl (mv _ _ _ h4).symm)))
    · exact .inr (.inr (.inr (.inr (.inl (up _ _ h4 (by intro hh; cases hh))))))
    · exact .inr (.inr (.inr (.inr (mv _ _ _ h4).symm)))
  case committed =>
    intro e g y1 h1 h2 h3 h4
    rcases K.committed _ _ _ h1 h2 h3 h4 with h5 | h5 | ⟨h5, h6, h7⟩
    · exact .inl (up _ _ h5 (by intro hh; cases hh))
    · exact (mv _ _ _ h5).symm.imp_right .inl
    · refine .inr (.inr ⟨fun g' hh => ?_, fun g' m hh => ?_, fun z g' hh => ?_⟩)
      · rcases dn _ _ hh with ⟨rfl, hq⟩ | hh
        · cases hq; exact h7 _ _ hs
        · exact h5 _ hh
      · rcases dn _ _ hh with ⟨-, hh⟩ | hh
        · cases hh
        · exact h6 _ _ hh
      · rcases dn _ _ hh with ⟨-, hh⟩ | hh
        · cases hh
        · exact h7 _ _ hh
  case aborted =>
    intro e g y1 h1 h2 h3
    have h4 : With c e g y1 := by
      rcases h3 with ⟨z, hz⟩ | hz | ⟨m, hz⟩ | hz
      · exact .inl ⟨z, (dn _ _ hz).resolve_left (by rintro ⟨-, hh⟩; cases hh)⟩
      · rcases dn _ _ hz with ⟨rfl, hq⟩ | hz
        · cases hq; exact .inl ⟨_, hs⟩
        · exact .inr (.inl hz)
      · exact .inr (.inr (.inl ⟨m, (dn _ _ hz).resolve_left (by rintro ⟨-, hh⟩; cases hh)⟩))
      · exact .inr (.inr (.inr ((dn _ _ hz).resolve_left (by rintro ⟨-, hh⟩; cases hh))))
    rcases K.aborted _ _ _ h1 h2 h4 with h5 | h5 | ⟨h5, h6 | h6⟩
    · exact .inl (up _ _ h5 (by intro hh; cases hh))
    · exact (mv _ _ _ h5).symm.imp_right .inl
    · exact .inr (.inr ⟨up _ _ h5 (by intro hh; cases hh), .inl (up _ _ h6 (by intro hh; cases hh))⟩)
    · exact .inr (.inr ⟨up _ _ h5 (by intro hh; cases hh), (mv _ _ _ h6).symm⟩)

set_option maxHeartbeats 0 in
theorem Msgs.willing (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.willing i) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.willing i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.withdraw (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.withdraw i) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.withdraw i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.ask (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.ask g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.ask g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.consent (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.consent e g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.consent e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.lineUp (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.lineUp e) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.lineUp e)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.voteYes (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteYes e g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.voteYes e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.voteNo (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteNo e) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.voteNo e)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.commit (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.commit e g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.commit e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  have key := h.key x; have own := h.own x
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.closeAbort (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeAbort e) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.closeAbort e)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.closeCancel (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (p : Ag) (k : ℕ)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeCancel p k) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.closeCancel p k)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

set_option maxHeartbeats 0 in
theorem Msgs.clear (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (μ : Msg Ag A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.clear μ) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.clear μ)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts; clear wf
  cases hf <;> (try (simp only [sendTo]; split)) <;> (try simp only [IsAt, FirstVoter, NextVoter] at *) <;> msg_tac h K x w2

end Grassroots.IVMAT
