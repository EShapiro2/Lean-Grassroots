/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters):
Lemma (Invariants).
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Protocol

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

abbrev PConf (Ag Atom Vol A : Type) := Ag → PLoc Ag Atom Vol A

/-- What the run has done up to a state: the attempts, each with its act, the attempts that were
committed and the attempts that were aborted. -/
structure Hist (Ag A : Type) where
  atts : Set (Att Ag × A)
  com : Set (Att Ag)
  abt : Set (Att Ag)

/-- The invariants of the atoms of the protocol: items 1, 2 and 6 of Lemma (Invariants), with the
facts of the messages from which their proof has them. -/
structure Inv (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) (H : Hist Ag A) : Prop where
  count_unique : ∀ x k k', .count k ∈ c x → .count k' ∈ c x → k = k'
  prop_le : ∀ x k a g, .prop k a g ∈ c x → ∃ n, .count n ∈ c x ∧ k ≤ n
  prop_unique : ∀ x k a g a' g', .prop k a g ∈ c x → .prop k a' g' ∈ c x → a = a' ∧ g = g'
  prop_voter : ∀ x k a g, .prop k a g ∈ c x → x ∈ S.voters g
  prop_act : ∀ x k a k' a' g, .prop k a g ∈ c x → .prop k' a' g ∈ c x → k = k'
  atts_fun : ∀ r g g', (r, g) ∈ H.atts → (r, g') ∈ H.atts → g = g'
  atts_voter : ∀ r g, (r, g) ∈ H.atts → r.by_ ∈ S.voters g
  atts_le : ∀ r g, (r, g) ∈ H.atts → ∃ n, .count n ∈ c r.by_ ∧ r.num ≤ n
  atts_prop : ∀ r g a g', (r, g) ∈ H.atts → .prop r.num a g' ∈ c r.by_ → r.try_ ≤ a ∧ g' = g
  dec_atts : ∀ r, r ∈ H.com ∨ r ∈ H.abt → ∃ g, (r, g) ∈ H.atts
  dec_once : ∀ r, r ∈ H.com → r ∉ H.abt
  rec_att : ∀ x r g, .recd (.att r g) ∈ c x → (r, g) ∈ H.atts ∧ x ∈ S.voters g ∧
    (x = r.by_ → r ∉ H.com ∧ r ∉ H.abt)
  send_att : ∀ x r g y, .send (.att r g) y ∈ c x → (r, g) ∈ H.atts ∧ y ∈ S.voters g ∧ y ≠ r.by_
  busy_rec : ∀ x r, .busy r ∈ c x → ∃ g, .recd (.att r g) ∈ c x ∧
    (x ≠ r.by_ → .recd (.yes r g x) ∈ c x)
  busy_apart : ∀ x r r' g g', .busy r ∈ c x → .recd (.att r g) ∈ c x → .busy r' ∈ c x →
    .recd (.att r' g') ∈ c x → r ≠ r' → ¬ S.conflict g g' x
  yes_rec : ∀ x r g y, .recd (.yes r g y) ∈ c x → (r, g) ∈ H.atts ∧ y ∈ S.voters g ∧ y ≠ r.by_ ∧
    (x = y ∨ x = r.by_) ∧ (x = y → .busy r ∈ c y) ∧ (r ∈ H.com ∨ r ∈ H.abt ∨ .busy r ∈ c y)
  yes_send : ∀ x r g y z, .send (.yes r g y) z ∈ c x → (r, g) ∈ H.atts ∧ y ∈ S.voters g ∧
    y ≠ r.by_ ∧ z = r.by_ ∧ (r ∈ H.com ∨ r ∈ H.abt ∨ .busy r ∈ c y)
  commit_rec : ∀ x r g, .recd (.commit r g) ∈ c x → (r, g) ∈ H.atts ∧ r ∈ H.com ∧ x ∈ S.parts g ∧
    x ≠ r.by_ ∧ (x ∈ S.voters g → .busy r ∈ c x) ∧ ∀ y, .send (.commit r g) x ∉ c y
  commit_send : ∀ x r g y, .send (.commit r g) x ∈ c y → y = r.by_ ∧ (r, g) ∈ H.atts ∧
    r ∈ H.com ∧ x ∈ S.parts g ∧ x ≠ r.by_ ∧ (x ∈ S.voters g → .busy r ∈ c x)
  abort_rec : ∀ x r, .recd (.abort r) ∈ c x → r ∈ H.abt
  abort_send : ∀ x r y, .send (.abort r) x ∈ c y → r ∈ H.abt

/-- What the run has done after a transition. -/
def Hist.next (H : Hist Ag A) (N : PLoc Ag Atom Vol A) : Rule Ag Vol A → Hist Ag A
  | .attempt _ => { H with atts := H.atts ∪ {q | PAtom.recd (.att q.1 q.2) ∈ N} }
  | .commit r _ => { H with com := insert r H.com }
  | .abort r _ | .giveUp r _ => { H with abt := insert r H.abt }
  | _ => H

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem IsProposer.voter (wf : S.WF) {g : A} {p : Ag} (h : IsProposer S g p) : p ∈ S.voters g := by
  rcases h with h | ⟨h, h'⟩
  · exact wf.guards_voters g h
  · exact h' ▸ wf.proposer_voter g h


theorem mem_upd {x y : Ag} {D N : PLoc Ag Atom Vol A} {b : PAtom Ag Atom Vol A} :
    b ∈ Function.update c x ((c x \ D) ∪ N) y ↔
      (y = x ∧ (b ∈ c x ∧ b ∉ D ∨ b ∈ N)) ∨ (y ≠ x ∧ b ∈ c y) := by
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- The proof of each invariant after a transition, from the invariants that it needs. -/
macro "inv_tac" h:ident : tactic => `(tactic| (
  constructor
  case' count_unique =>
    have h1 := ($h).count_unique; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' prop_le =>
    have h1 := ($h).count_unique; have h2 := ($h).prop_le; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' prop_unique =>
    have h1 := ($h).count_unique; have h2 := ($h).prop_le; have h3 := ($h).prop_unique; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' prop_voter =>
    have h4 := ($h).prop_voter; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' prop_act =>
    have h5 := ($h).prop_act; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_fun =>
    have h6 := ($h).atts_fun; have h9 := ($h).atts_prop; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_voter =>
    have h7 := ($h).atts_voter; have h4 := ($h).prop_voter; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_le =>
    have h8 := ($h).atts_le; have h2 := ($h).prop_le; have h1 := ($h).count_unique; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' atts_prop =>
    have h9 := ($h).atts_prop; have h3 := ($h).prop_unique; have h8 := ($h).atts_le; have h1 := ($h).count_unique; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' dec_atts =>
    have h10 := ($h).dec_atts; have h12 := ($h).rec_att; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' dec_once =>
    have h11 := ($h).dec_once; have h12 := ($h).rec_att; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' rec_att =>
    have h12 := ($h).rec_att; have h9 := ($h).atts_prop; have h10 := ($h).dec_atts; have h6 := ($h).atts_fun; have h4 := ($h).prop_voter; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' send_att =>
    have h13 := ($h).send_att; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' busy_rec =>
    have h14 := ($h).busy_rec; have h15 := ($h).busy_apart; have h12 := ($h).rec_att; have h6 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' busy_apart =>
    have h15 := ($h).busy_apart; have h12 := ($h).rec_att; have h6 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' yes_rec =>
    have h16 := ($h).yes_rec; have h12 := ($h).rec_att; have h14 := ($h).busy_rec; have h15 := ($h).busy_apart; have h11 := ($h).dec_once; have h18 := ($h).commit_rec; have h20 := ($h).abort_rec; have h6 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' yes_send =>
    have h17 := ($h).yes_send; have h12 := ($h).rec_att; have h14 := ($h).busy_rec; have h15 := ($h).busy_apart; have h11 := ($h).dec_once; have h18 := ($h).commit_rec; have h20 := ($h).abort_rec; have h16 := ($h).yes_rec; have h6 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' commit_rec =>
    have h18 := ($h).commit_rec; have h19 := ($h).commit_send; have h15 := ($h).busy_apart; have h16 := ($h).yes_rec; have h12 := ($h).rec_att; have h11 := ($h).dec_once; have h20 := ($h).abort_rec; have h6 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' commit_send =>
    have h19 := ($h).commit_send; have h16 := ($h).yes_rec; have h12 := ($h).rec_att; have h18 := ($h).commit_rec; have h15 := ($h).busy_apart; have h11 := ($h).dec_once; have h20 := ($h).abort_rec; have h6 := ($h).atts_fun; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' abort_rec =>
    have h20 := ($h).abort_rec; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
  case' abort_send =>
    have h21 := ($h).abort_send; intros; (try simp only [Hist.next, mem_upd] at *); (try simp at *); first | done | grind (branches := 20) | skip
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

/-- An atom that the invariants are not of. -/
def PAtom.Other : PAtom Ag Atom Vol A → Prop
  | .joined | .willing _ | .met _ | .started _ | .maker _ => True
  | _ => False

/-- Atoms of other kinds may be added. -/
theorem Inv.other (h : Inv S c H) {c' : PConf Ag Atom Vol A}
    (hc : ∀ x b, ¬ b.Other → (b ∈ c' x ↔ b ∈ c x)) : Inv S c' H := by
  constructor <;> intros <;> try simp only [hc _ _ (fun h => h : ¬ PAtom.Other (.count _)),
    hc _ _ (fun h => h : ¬ PAtom.Other (.prop _ _ _)), hc _ _ (fun h => h : ¬ PAtom.Other (.recd _)),
    hc _ _ (fun h => h : ¬ PAtom.Other (.send _ _)),
    hc _ _ (fun h => h : ¬ PAtom.Other (.busy _))] at *
  · exact h.count_unique _ _ _ ‹_› ‹_›
  · exact h.prop_le _ _ _ _ ‹_›
  · exact h.prop_unique _ _ _ _ _ _ ‹_› ‹_›
  · exact h.prop_voter _ _ _ _ ‹_›
  · exact h.prop_act _ _ _ _ _ _ ‹_› ‹_›
  · exact h.atts_fun _ _ _ ‹_› ‹_›
  · exact h.atts_voter _ _ ‹_›
  · exact h.atts_le _ _ ‹_›
  · exact h.atts_prop _ _ _ _ ‹_› ‹_›
  · exact h.dec_atts _ ‹_›
  · exact h.dec_once _ ‹_›
  · exact h.rec_att _ _ _ ‹_›
  · exact h.send_att _ _ _ _ ‹_›
  · exact h.busy_rec _ _ ‹_›
  · rename_i x r r' g g' h5 h1 h2 h3 h4; exact h.busy_apart x r r' g g' h1 h2 h3 h4 h5
  · exact h.yes_rec _ _ _ _ ‹_›
  · exact h.yes_send _ _ _ _ _ ‹_›
  · exact h.commit_rec _ _ _ ‹_›
  · exact h.commit_send _ _ _ _ ‹_›
  · exact h.abort_rec _ _ ‹_›
  · exact h.abort_send _ _ _ ‹_›

set_option maxHeartbeats 0 in
theorem Inv.communicate (h : Inv S c H) {x y : Ag} (hxy : x ≠ y) {μ : Msg Ag A}
    (hs : .send μ y ∈ c x) :
    Inv S (Function.update (Function.update c x (c x \ {.send μ y})) y (insert (.recd μ) (c y)))
      H := by
  constructor
  case count_unique =>
    have h1 := h.count_unique; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case prop_le =>
    have h1 := h.count_unique; have h2 := h.prop_le; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case prop_unique =>
    have h1 := h.count_unique; have h2 := h.prop_le; have h3 := h.prop_unique; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case prop_voter =>
    have h4 := h.prop_voter; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case prop_act =>
    have h5 := h.prop_act; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case atts_fun =>
    have h6 := h.atts_fun; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case atts_voter =>
    have h7 := h.atts_voter; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case atts_le =>
    have h8 := h.atts_le; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case atts_prop =>
    have h9 := h.atts_prop; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case dec_atts =>
    have h10 := h.dec_atts; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case dec_once =>
    have h11 := h.dec_once; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case rec_att =>
    have h12 := h.rec_att; have h13 := h.send_att; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case send_att =>
    have h13 := h.send_att; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case busy_rec =>
    have h14 := h.busy_rec; have h12 := h.rec_att; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case busy_apart =>
    have h15 := h.busy_apart; have h14 := h.busy_rec; have h12 := h.rec_att; have h13 := h.send_att; have h6 := h.atts_fun; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case yes_rec =>
    have h16 := h.yes_rec; have h17 := h.yes_send; have h11 := h.dec_once; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case yes_send =>
    have h17 := h.yes_send; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case commit_rec =>
    have h18 := h.commit_rec; have h19 := h.commit_send; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case commit_send =>
    have h19 := h.commit_send; have h18 := h.commit_rec; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case abort_rec =>
    have h20 := h.abort_rec; have h21 := h.abort_send; clear h; intros; (try simp only [mem_comm hxy] at *); grind
  case abort_send =>
    have h21 := h.abort_send; clear h; intros; (try simp only [mem_comm hxy] at *); grind

set_option maxHeartbeats 0 in
theorem Inv.willing (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.willing i) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.willing i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.withdraw (wf : S.WF) (h : Inv S c H) {x : Ag} (i : Vol)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.withdraw i) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.withdraw i)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.propose (wf : S.WF) (h : Inv S c H) {x : Ag} (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.propose g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.propose g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf with
  | @propose g k hp hc hw hi hu hn hr hd =>
  have le1 : ∀ k' a g, .prop k' a g ∈ c x → k' ≤ k := fun k' a g hh => by
    obtain ⟨n, hn, hle⟩ := h.prop_le _ _ _ _ hh
    rcases hc with hc | ⟨-, hc⟩
    · exact h.count_unique _ _ _ hc hn ▸ hle
    · exact absurd hn (hc n)
  have le2 : ∀ r g, (r, g) ∈ H.atts → r.by_ = x → r.num ≤ k := fun r g hh hx => by
    obtain ⟨n, hn, hle⟩ := h.atts_le _ _ hh
    rw [hx] at hn
    rcases hc with hc | ⟨-, hc⟩
    · exact h.count_unique _ _ _ hc hn ▸ hle
    · exact absurd hn (hc n)
  have cnt : .count (k + 1) ∈ Function.update c x ((c x \ {.count k}) ∪ {.prop (k + 1) 0 g,
      .count (k + 1)}) x := by simp
  clear hw hi hu hr hd
  inv_tac h
  case prop_le =>
    rename_i y k' a g' hq
    rcases hq with ⟨rfl, hq | hq⟩ | ⟨hy, hq⟩
    · exact ⟨k + 1, .inl ⟨rfl, .inr rfl⟩, by have := le1 _ _ _ hq; omega⟩
    · exact ⟨k + 1, .inl ⟨rfl, .inr rfl⟩, by omega⟩
    · obtain ⟨n, hn, hle⟩ := h.prop_le _ _ _ _ hq
      exact ⟨n, .inr ⟨hy, hn⟩, hle⟩
  case atts_le =>
    rename_i r g' hq
    by_cases hy : r.by_ = x
    · exact ⟨k + 1, .inl ⟨hy, .inr rfl⟩, by have := le2 _ _ hq hy; omega⟩
    · obtain ⟨n, hn, hle⟩ := h.atts_le _ _ hq
      exact ⟨n, .inr ⟨hy, hn⟩, hle⟩

set_option maxHeartbeats 0 in
theorem Inv.attempt (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.attempt k) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.attempt k)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf with
  | attempt hp hw hc hfr hfi =>
  rename_i g a
  have new : ∀ g', ((⟨x, k, a + 1⟩ : Att Ag), g') ∉ H.atts := fun g' hh => by
    have := (h.atts_prop _ _ _ _ hh hp).1
    simp only at this
    omega
  clear hfi hc hw
  simp only [Free] at hfr
  inv_tac h
  rename_i y r hq
  rcases hq with ⟨rfl, hq | rfl⟩ | ⟨hy, hq⟩
  · obtain ⟨g', h1, h2⟩ := h.busy_rec _ _ hq
    exact ⟨g', .inl ⟨rfl, .inl h1⟩, fun hh => .inl ⟨rfl, h2 hh⟩⟩
  · exact ⟨g, .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩, fun hh => absurd rfl hh⟩
  · obtain ⟨g', h1, h2⟩ := h.busy_rec _ _ hq
    exact ⟨g', .inr ⟨hy, h1⟩, fun hh => .inr ⟨hy, h2 hh⟩⟩

set_option maxHeartbeats 0 in
theorem Inv.voteYes (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteYes r) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteYes r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.voteNo (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteNo r) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteNo r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.voteUnwilling (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.voteUnwilling r) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.voteUnwilling r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.commit (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.commit r g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.commit r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.abort (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.abort r g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.abort r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.giveUp (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.giveUp r g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.giveUp r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.closeCommit (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeCommit r g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.closeCommit r g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.closeAbort (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeAbort r) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.closeAbort r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.wound (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.wound r) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.wound r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.drop (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.drop k) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.drop k)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.dropGiveUp (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.dropGiveUp k g) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.dropGiveUp k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.retract (wf : S.WF) (h : Inv S c H) {x : Ag} (r : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.retract r) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.retract r)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

set_option maxHeartbeats 0 in
theorem Inv.clear (wf : S.WF) (h : Inv S c H) {x : Ag} (μ : Msg Ag A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.clear μ) D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N (.clear μ)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have w3 := fun g p => IsProposer.voter (S := S) wf (g := g) (p := p)
  have w4 := wf.conflict_symm; have w5 := fun g x => wf.conflict_refl (g := g) (x := x); clear wf
  cases hf <;> (try simp only [Free, First] at *) <;> inv_tac h

theorem Inv.initial : Inv S (fun _ => ∅) (⟨∅, ∅, ∅⟩ : Hist Ag A) := by
  constructor <;> simp

theorem Inv.loc (wf : S.WF) (h : Inv S c H) {x : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N) :
    Inv S (Function.update c x ((c x \ D) ∪ N)) (H.next N l) := by
  cases l
  case willing => exact h.willing wf _ hf
  case withdraw => exact h.withdraw wf _ hf
  case propose => exact h.propose wf _ hf
  case attempt => exact h.attempt wf _ hf
  case voteYes => exact h.voteYes wf _ hf
  case voteNo => exact h.voteNo wf _ hf
  case voteUnwilling => exact h.voteUnwilling wf _ hf
  case commit => exact h.commit wf _ _ hf
  case abort => exact h.abort wf _ _ hf
  case giveUp => exact h.giveUp wf _ _ hf
  case dropGiveUp => exact h.dropGiveUp wf _ _ hf
  case closeCommit => exact h.closeCommit wf _ _ hf
  case closeAbort => exact h.closeAbort wf _ hf
  case wound => exact h.wound wf _ hf
  case drop => exact h.drop wf _ hf
  case retract => exact h.retract wf _ hf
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
