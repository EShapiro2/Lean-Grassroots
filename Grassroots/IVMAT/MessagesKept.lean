/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the facts of
`Messages.lean` after each transition.
Source: EShapiro2/IVMAT, commit 59d396a, sections/cvgi-correct.tex.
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

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

set_option maxHeartbeats 0 in
theorem Msgs.cancel (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.cancel k g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.cancel k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have nl : Ag → True := fun _ => trivial; have nt := trivial
  have RR := K.aborted_upd (x := x) (D := D) (N := N) (abt := (H.next x (c x) N (.cancel k g)).abt)
    (by cases hf <;> rintro b hb <;> simp [clears] at hb <;> grind [PAtom.OfAbort])
    (by cases hf <;> rintro b hb <;> simp [toGuards, cancelHead] at hb <;> grind [PAtom.OfWith])
    (by
      rintro ⟨b1, n1, t1⟩ g1 y1 h1 h2 h3 h4
      rcases h1 with h1 | ⟨h5, h6, z, h7⟩
      · exact absurd h1 h2
      obtain rfl : b1 = x := h5
      obtain rfl : n1 = k := h6
      have h8 := (K.with_sent h4).resolve_right (fun hh => hh.elim (h.sent_ok _ _ _ h7).2.2.1 h2)
      have h9 := (K.with_atts h h4).2
      refine ⟨rfl, .inl ?_⟩
      cases hf with
      | @cancel g k a hp hn h12 h13 =>
        obtain ⟨-, ⟨g', h10, h11, -⟩, -⟩ := h.sent_ok _ _ _ h7
        obtain ⟨rfl, rfl⟩ := h.asked_unique _ _ _ _ _ _ h10 hp
        exact absurd h7 (h12 z)
      | @cancelWaits g k a y hp hn h12 h13 h14 h15 =>
        obtain ⟨-, ⟨g', h10, h11, -⟩, -⟩ := h.sent_ok _ _ _ h7
        obtain ⟨rfl, rfl⟩ := h.asked_unique _ _ _ _ _ _ h10 hp
        exact absurd h7 (h12 z)
      | @cancelAt g k a y hp hn ht =>
        obtain ⟨-, ⟨g', h10, h11, -⟩, -⟩ := h.sent_ok _ _ _ h7
        obtain ⟨rfl, rfl⟩ := h.asked_unique _ _ _ _ _ _ h10 hp
        have h12 := h.atts_fun _ _ _ (K.with_atts h h4).1 h11
        subst h12
        exact .inr ⟨y1, h9, h3, K.last wf h ht hp _ h8, rfl⟩
)
  cases hf with
  | @cancel g k a hp hn h1 h2 => clear wf; msg_tac2 h K x w2 nt nl RR
  | @cancelWaits g k a y hp hn h1 h2 h3 h4 => clear wf; msg_tac2 h K x w2 nt nl RR
  | @cancelAt g k a y hp hn ht =>
    have la := K.last wf h ht hp
    clear wf
    msg_tac2 h K x w2 nt la RR

set_option maxHeartbeats 0 in
theorem Msgs.giveUp (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.giveUp k g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.giveUp k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have nl : Ag → True := fun _ => trivial; have nt := trivial
  have RR := K.aborted_upd (x := x) (D := D) (N := N) (abt := (H.next x (c x) N (.giveUp k g)).abt)
    (by cases hf <;> rintro b hb <;> simp [clears] at hb <;> grind [PAtom.OfAbort])
    (by cases hf <;> rintro b hb <;> simp [toGuards, cancelHead] at hb <;> grind [PAtom.OfWith])
    (by
      rintro ⟨b1, n1, t1⟩ g1 y1 h1 h2 h3 h4
      rcases h1 with h1 | ⟨h5, h6, z, h7⟩
      · exact absurd h1 h2
      obtain rfl : b1 = x := h5
      obtain rfl : n1 = k := h6
      have h8 := (K.with_sent h4).resolve_right (fun hh => hh.elim (h.sent_ok _ _ _ h7).2.2.1 h2)
      have h9 := (K.with_atts h h4).2
      refine ⟨rfl, .inl ?_⟩
      cases hf with
      | @giveUp g k a y hp ht =>
        obtain ⟨-, ⟨g', h10, h11, -⟩, -⟩ := h.sent_ok _ _ _ h7
        obtain ⟨rfl, rfl⟩ := h.asked_unique _ _ _ _ _ _ h10 hp
        have h12 := h.atts_fun _ _ _ (K.with_atts h h4).1 h11
        subst h12
        exact .inr ⟨y1, h9, h3, K.last wf h ht hp _ h8, rfl⟩
)
  cases hf with
  | @giveUp g k a y hp ht =>
    have la := K.last wf h ht hp
    clear wf
    msg_tac2 h K x w2 nt la RR

set_option maxHeartbeats 0 in
theorem Msgs.attempt (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (k : ℕ) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.attempt k g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.attempt k g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have nl : Ag → True := fun _ => trivial; have nt := trivial
  have RR := trivial
  clear wf
  cases hf with
  | @attempt g k y hp hw hr hy =>
  have new : ∀ g', ((⟨x, k, 1⟩ : Att Ag), g') ∉ H.atts := fun g' hh => by
    have := (h.atts_asked _ _ _ _ hh hp).1
    simp only at this
    omega
  obtain ⟨hy, hym⟩ := hy
  have hym : ∀ z ∈ S.voters g, ¬ z < y := fun z hz => not_lt.2 (hym z hz)
  clear hw
  rcases eq_or_ne x y with rfl | hyx <;> [simp only [sendTo, ite_true]; (replace hyx := hyx.symm; simp only [sendTo, ite_eq_right hyx])] <;> msg_tac2 h K x w2 new nl RR
  | @attemptNext g k a y z hp hw _ hz hr hy =>
  have new : ∀ g', ((⟨x, k, a + 1⟩ : Att Ag), g') ∉ H.atts := fun g' hh => by
    have := (h.atts_asked _ _ _ _ hh hp).1
    simp only at this
    omega
  obtain ⟨hy, hym⟩ := hy
  have hym : ∀ z ∈ S.voters g, ¬ z < y := fun z hz => not_lt.2 (hym z hz)
  clear hw
  rcases eq_or_ne x y with rfl | hyx <;> [simp only [sendTo, ite_true]; (replace hyx := hyx.symm; simp only [sendTo, ite_eq_right hyx])] <;> msg_tac2 h K x w2 new nl RR
  | @attemptOn g k a y z hp hw _ hs hr hy hn =>
  obtain ⟨hy, hy1, hy2⟩ := hy
  clear hw
  rcases eq_or_ne x z with rfl | hyx <;> [simp only [sendTo, ite_true]; (replace hyx := hyx.symm; simp only [sendTo, ite_eq_right hyx])] <;> msg_tac2 h K x w2 nt nl RR

set_option maxHeartbeats 0 in
theorem Msgs.abort (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.abort e g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.abort e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have nl : Ag → True := fun _ => trivial; have nt := trivial
  have RR := K.aborted_upd (x := x) (D := D) (N := N) (abt := (H.next x (c x) N (.abort e g)).abt)
    (by cases hf <;> rintro b hb <;> simp [clears] at hb <;> grind [PAtom.OfAbort])
    (by cases hf <;> rintro b hb <;> simp [toGuards, cancelHead] at hb <;> grind [PAtom.OfWith])
    (by
      rintro e1 g1 y1 h1 h2 h3 h4
      cases hf with
      | @abort g k a y hp hy hyx hs hn =>
        obtain rfl : e1 = ⟨x, k, a⟩ := h1.resolve_right h2
        have h5 := h.sent_ok _ _ _ hs
        have h8 := (K.with_sent h4).resolve_right (fun hh => hh.elim h5.2.2.1 h2)
        obtain ⟨-, ⟨g', h10, h11, -⟩, -⟩ := h5
        obtain ⟨-, rfl⟩ := h.asked_unique _ _ _ _ _ _ h10 hp
        have h12 := h.atts_fun _ _ _ (K.with_atts h h4).1 h11
        subst h12
        refine ⟨rfl, ?_⟩
        rcases (K.last_no h hn hs _ h8).eq_or_lt with rfl | h13
        · obtain ⟨-, -, g'', -, -, h14, h15, h16⟩ := K.no_rec _ _ _ hn
          refine .inr ⟨?_, .inl (.inr rfl)⟩
          rcases h4 with ⟨z, hz⟩ | hz | ⟨m, hz⟩ | hz
          · exact absurd hz (h16 _ _)
          · exact absurd hz (h14 _)
          · exact absurd hz (h15 _ _)
          · exact hz
        · exact .inl (.inr ⟨y1, (K.with_atts h h4).2, h3, h13, rfl⟩))
  clear wf
  cases hf with
  | @abort g k a y hp hy hyx hs hn =>
    have la := K.last_no h hn hs
    msg_tac2 h K x w2 nt la RR

set_option maxHeartbeats 0 in
theorem Msgs.closeCommit (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag) (g : A)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeCommit e g) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.closeCommit e g)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have nl : Ag → True := fun _ => trivial; have nt := trivial
  have RR : ∀ e1 g1 y1, (e1, g1) ∈ H.atts → e1 ∈ H.com → y1 ∈ S.voters g1 → y1 ≠ e1.by_ →
      .recd (.commit e1 g1) ∈ Function.update c x ((c x \ D) ∪ N) y1 ∨ .send (.commit e1 g1) y1 ∈ Function.update c x ((c x \ D) ∪ N) e1.by_ ∨
        ((∀ g', .recd (.att e1 g') ∉ Function.update c x ((c x \ D) ∪ N) y1) ∧ (∀ g' m, .line e1 g' m ∉ Function.update c x ((c x \ D) ∪ N) y1) ∧ ∀ z g', .send (.att e1 g') y1 ∉ Function.update c x ((c x \ D) ∪ N) z) := by
    intro e1 g1 y1 h1 h2 h3 h4
    have hN : ∀ b ∈ N, ¬ b.OfWith := by cases hf <;> rintro b ⟨a, -, rfl⟩ <;> exact id
    have dn : ∀ z (b : PAtom Ag Atom Vol A), b ∈ Function.update c x ((c x \ D) ∪ N) z → b.OfWith → b ∈ c z ∧ (z = x → b ∉ D) := fun z b hm hb => by
      rcases mem_upd.1 hm with ⟨rfl, hm | hm⟩ | ⟨hh, hm⟩
      · exact ⟨hm.1, fun _ => hm.2⟩
      · exact absurd hb (hN _ hm)
      · exact ⟨hm, fun h => absurd h hh⟩
    have up : ∀ z (b : PAtom Ag Atom Vol A), b ∈ c z → (z = x → b ∉ D) → b ∈ Function.update c x ((c x \ D) ∪ N) z := fun z b hm hd => by
      by_cases hz : z = x
      · exact mem_upd.2 (.inl ⟨hz, .inl ⟨hz ▸ hm, hd hz⟩⟩)
      · exact mem_upd.2 (.inr ⟨hz, hm⟩)
    by_cases hv : y1 = x ∧ e1 = e
    · obtain ⟨rfl, rfl⟩ := hv
      cases hf with
      | @closeVoter _ _ m hm hm' hr hl hb hh =>
        have h5 := h.atts_fun _ _ _ h1 (h.commit_rec _ _ _ hr).1
        subst h5
        refine .inr (.inr ⟨fun g' hg => ?_, fun g' m' hg => ?_, fun z g' hg => ?_⟩)
        · exact (K.att_once _ _ _ (dn _ _ hg trivial).1).1 _ _ hl
        · obtain ⟨hg1, hg2⟩ := dn _ _ hg trivial
          have h6 := h.atts_fun _ _ _ h1 (h.line_ok _ _ _ _ hg1).1
          have h7 := (K.line_once _ _ _ _ hl).1 _ _ hg1
          subst h6 h7
          exact hg2 rfl (.inl (.inr (.inr (.inl rfl))))
        · exact (K.send_once _ _ _ _ (dn _ _ hg trivial).1).2.2.1 _ _ hl
      | @closeRecipient _ _ hm hm' hr =>
        have h5 := h.atts_fun _ _ _ h1 (h.commit_rec _ _ _ hr).1
        subst h5
        exact absurd h3 hm'
    · have hD : ∀ b ∈ D, (∀ μ y, b ≠ .send μ y) ∧ ∀ e' g', b = .recd (.commit e' g') → e' = e := by
        cases hf <;> rintro b hb <;> simp at hb <;> grind
      rcases K.committed _ _ _ h1 h2 h3 h4 with h5 | h5 | ⟨h5, h6, h7⟩
      · exact .inl (up _ _ h5 fun hx hh => hv ⟨hx, (hD _ hh).2 _ _ rfl⟩)
      · exact .inr (.inl (up _ _ h5 fun hx hh => (hD _ hh).1 _ _ rfl))
      · exact .inr (.inr ⟨fun g' hh => h5 _ (dn _ _ hh trivial).1, fun g' m hh => h6 _ _ (dn _ _ hh trivial).1,
          fun z g' hh => h7 _ _ (dn _ _ hh trivial).1⟩)
  clear wf
  cases hf <;> msg_tac2 h K x w2 nt nl RR

set_option maxHeartbeats 0 in
theorem Msgs.closeRetry (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} (e : Att Ag)
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) (.closeRetry e) D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N (.closeRetry e)) := by
  have w1 := wf.guards_voters; have w2 := wf.voters_parts
  have nl : Ag → True := fun _ => trivial; have nt := trivial
  have RR : ∀ e1 g1 y1, e1 ∈ H.abt → y1 ≠ e1.by_ → With (Function.update c x ((c x \ D) ∪ N)) e1 g1 y1 → .recd (.abort e1) ∈ Function.update c x ((c x \ D) ∪ N) y1 ∨ .send (.abort e1) y1 ∈ Function.update c x ((c x \ D) ∪ N) e1.by_ ∨ .voted e1 g1 ∈ Function.update c x ((c x \ D) ∪ N) y1 ∧ (.recd (.retry e1) ∈ Function.update c x ((c x \ D) ∪ N) y1 ∨ .send (.retry e1) y1 ∈ Function.update c x ((c x \ D) ∪ N) e1.by_) := by
    intro e1 g1 y1 h1 h2 h3
    have hN : ∀ b ∈ N, ¬ b.OfWith := by cases hf; rintro b rfl; exact id
    have hw := With.of_upd hN h3
    have h4 : y1 = x → e1 ≠ e := by
      rintro rfl rfl
      cases hf with
      | @closeRetry g _ hm hm' hr hv =>
      have hg := h.atts_fun _ _ _ (K.with_atts h hw).1 (K.voted_ok _ _ _ hv).1
      subst hg
      rcases h3 with ⟨z, hz⟩ | hz | ⟨m, hz⟩ | hz
      · rcases mem_upd.1 hz with ⟨-, hz | hz⟩ | ⟨-, hz⟩
        · exact (K.send_once _ _ _ _ hz.1).2.2.2 _ hv
        · cases hz
        · exact (K.send_once _ _ _ _ hz).2.2.2 _ hv
      · rcases mem_upd.1 hz with ⟨-, hz | hz⟩ | ⟨hh, -⟩
        · exact (K.att_once _ _ _ hz.1).2 _ hv
        · cases hz
        · exact hh rfl
      · rcases mem_upd.1 hz with ⟨-, hz | hz⟩ | ⟨hh, -⟩
        · exact (K.line_once _ _ _ _ hz.1).2 _ hv
        · cases hz
        · exact hh rfl
      · rcases mem_upd.1 hz with ⟨-, hz | hz⟩ | ⟨hh, -⟩
        · exact hz.2 (.inr rfl)
        · cases hz
        · exact hh rfl
    have up : ∀ z (b : PAtom Ag Atom Vol A), b ∈ c z → (z = x → b ∉ D) → b ∈ Function.update c x ((c x \ D) ∪ N) z := fun z b hm hd => by
      by_cases hz : z = x
      · exact mem_upd.2 (.inl ⟨hz, .inl ⟨hz ▸ hm, hd hz⟩⟩)
      · exact mem_upd.2 (.inr ⟨hz, hm⟩)
    have hD : ∀ b ∈ D, b = .recd (.retry e) ∨ ∃ g, b = .voted e g := by cases hf; rintro b (rfl | rfl); exacts [.inl rfl, .inr ⟨_, rfl⟩]
    rcases K.aborted _ _ _ h1 h2 hw with h5 | h5 | ⟨h5, h6 | h6⟩
    · exact .inl (up _ _ h5 fun _ hh => by rcases hD _ hh with hh | ⟨_, hh⟩ <;> cases hh)
    · exact .inr (.inl (up _ _ h5 fun _ hh => by rcases hD _ hh with hh | ⟨_, hh⟩ <;> cases hh))
    · refine .inr (.inr ⟨up _ _ h5 fun hx hh => ?_, .inl (up _ _ h6 fun hx hh => ?_)⟩) <;>
        rcases hD _ hh with hh | ⟨_, hh⟩ <;> cases hh <;> exact h4 hx rfl
    · refine .inr (.inr ⟨up _ _ h5 fun hx hh => ?_, .inr (up _ _ h6 fun hx hh => ?_)⟩) <;>
        rcases hD _ hh with hh | ⟨_, hh⟩ <;> cases hh <;> exact h4 hx rfl
  clear wf
  cases hf <;> msg_tac2 h K x w2 nt nl RR

theorem Msgs.loc (K : Msgs S c H) (wf : S.WF) (h : Inv S c H) {x : Ag} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hf : Fires S x (c x) l D N) :
    Msgs S (Function.update c x ((c x \ D) ∪ N)) (H.next x (c x) N l) := by
  cases l
  case willing => exact K.willing wf h _ hf
  case withdraw => exact K.withdraw wf h _ hf
  case ask => exact K.ask wf h _ hf
  case consent => exact K.consent wf h _ _ hf
  case cancel => exact K.cancel wf h _ _ hf
  case giveUp => exact K.giveUp wf h _ _ hf
  case attempt => exact K.attempt wf h _ _ hf
  case lineUp => exact K.lineUp wf h _ hf
  case voteYes => exact K.voteYes wf h _ _ hf
  case voteNo => exact K.voteNo wf h _ hf
  case commit => exact K.commit wf h _ _ hf
  case abort => exact K.abort wf h _ _ hf
  case closeCommit => exact K.closeCommit wf h _ _ hf
  case closeAbort => exact K.closeAbort wf h _ hf
  case closeRetry => exact K.closeRetry wf h _ hf
  case closeCancel => exact K.closeCancel wf h _ _ hf
  case clear => exact K.clear wf h _ hf

end Grassroots.IVMAT
