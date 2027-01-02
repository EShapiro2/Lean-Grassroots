/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the quiet states of the
proof of Proposition (Completeness), and what the transitions of one round keep.
Source: EShapiro2/IVMAT, commit 59d396a, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Paths

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {G : Set A} {s t u : PState Ag Atom Vol A}
  {L L' : Seg Ag Atom Vol A} {Δ : Ag → Set Atom}

theorem PReach.facts (wf : S.WF) (h : PReach S s) : ∃ H, Inv S s.conf H ∧ Msgs S s.conf H ∧ Reqs S s.conf H := by
  obtain ⟨r, n, rfl, -⟩ := h.run
  exact ⟨r.hist n, (r.facts wf n).1, (r.facts wf n).2, r.reqs wf n⟩

/-- A state in which no transition of a round may be taken, and no agent is willing. -/
structure Quiet (S : Sys Ag Atom Vol A) (s : PState Ag Atom Vol A) : Prop where
  reach : PReach S s
  wills : s.wills = ∅
  willing : ∀ x i, .willing i ∉ s.conf x
  still : Still S ∅ s

/-- No transaction is due. -/
def NoDue (c : PConf Ag Atom Vol A) : Prop := ∀ x e g, ¬ Due c x e g

section Still
variable (wf : S.WF) (M : Names S) (h : PReach S s) (hw : s.wills = ∅) (hs : Still S G s)
include wf M h hw hs

omit wf M h in
theorem Still.loc {x : Ag} {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hj : .joined ∈ s.conf x)
    (hf : Fires S x (s.conf x) l D N) (hl : (PLabel.loc x l).In S G s.conf) : False := by
  obtain ⟨c, w⟩ := s
  exact hs _ _ hl (.loc hj hf (by rw [hl.vol]; simp))

/-- Each message has arrived. -/
theorem Still.no_send (x : Ag) (μ : Msg Ag A) (y : Ag) : .send μ y ∉ s.conf x := by
  intro h1
  obtain ⟨r, n, hr, -, hl⟩ := h.run
  have hne : x ≠ y := by rintro rfl; exact r.send_ne wf n _ _ (by rw [PRun.at, hr]; exact h1)
  have J := r.joined wf M n
  rw [hr] at J
  obtain ⟨J1, J2⟩ := J _ _ h1
  obtain ⟨c, w⟩ := s
  exact hs (.communicate x μ y) _ trivial (.communicate hne J1 (J2 y (.inl rfl)) h1)

omit hw hs in
theorem PReach.joined : AllJoined M s.conf := by
  obtain ⟨r, n, rfl, -⟩ := h.run
  exact r.joined wf M n

variable (hΔ : S.HasDeliveries Δ) (hh : ∀ g x s, S.cond g x s → S.condHead g x s)
include hΔ hh

/-- No transaction is due. -/
theorem Still.no_due : NoDue s.conf := by
  rintro x e g (h1 | ⟨y, h1⟩)
  · obtain ⟨r, n, hr, -, hl⟩ := h.run
    have L : Live S M Δ r ∅ := ⟨wf, hΔ, hh, hs.near hw hr hl⟩
    obtain ⟨m, hm, h2, -⟩ := commit_closed L (y := x) id (by rw [PRun.at, hr]; exact h1)
    rw [(r.stopped hl m hm).1] at h2; exact absurd h2 (by simp)
  · exact hs.no_send wf M h hw _ _ _ h1

/-- No attempt is open, and none is in line. -/
theorem Still.no_attempt [Finite Ag] (x : Ag) (e : Att Ag) :
    (∀ y, .sent e y ∉ s.conf x) ∧ (∀ g m, .line e g m ∉ s.conf x) ∧ ∀ g b, .busy e g b ∉ s.conf x := by
  obtain ⟨r, n, hr, -, hl⟩ := h.run
  have L : Live S M Δ r ∅ := ⟨wf, hΔ, hh, hs.near hw hr hl⟩
  have I := r.inv L n
  have hc : ∀ m ≥ n, r.at m x = s.conf x := fun m hm => by rw [PRun.at, (r.stopped hl m hm).2, hr]
  have h1 : ∀ g m, .line e g m ∉ s.conf x := by
    intro g m h1
    have h2 := (I.line_ok x e g m (by rw [hr]; exact h1)).1
    exact (termination L h2 (not_holds_empty g)).1 x id ⟨n, fun k hk => ⟨m, by rw [hc k hk]; exact h1⟩⟩
  refine ⟨fun y h2 => ?_, h1, fun g b h2 => ?_⟩
  · obtain ⟨rfl, ⟨g, -, h3, -⟩, -⟩ := I.sent_ok x e y (by rw [hr]; exact h2)
    obtain ⟨N, h4⟩ := (termination L h3 (not_holds_empty g)).2 id
    exact h4 (max n N) (le_max_right _ _) y (by rw [hc _ (le_max_left _ _)]; exact h2)
  · obtain ⟨-, m, h3, -⟩ := I.busy_line x e g b (by rw [hr]; exact h2)
    exact h1 g m (by rw [hr] at h3; exact h3)

/-- The agent of each request is ready, since otherwise it cancels. -/
theorem Still.asked_ready [Finite Ag] {x : Ag} {k a : ℕ} {g : A} (h1 : .asked k a g ∈ s.conf x) :
    IsReady S g x (s.conf x) := by
  by_contra h2
  have hj := (h.joined wf M _ _ h1).1
  have h3 := (hs.no_attempt wf M h hw hΔ hh x ⟨x, k, a⟩).1
  by_cases h4 : ∃ y, .waits ⟨x, k, a⟩ y ∈ s.conf x
  · obtain ⟨y, h4⟩ := h4
    obtain ⟨H, I, K, R⟩ := h.facts wf
    obtain ⟨h5, h6, -⟩ := R.waits_at _ _ _ _ _ h4 h1
    exact hs.loc hw hj (.cancelWaits h1 h2 h3 h5 h6 h4) ⟨fun _ h => h, trivial⟩
  · push Not at h4
    exact hs.loc hw hj (.cancel h1 h2 h3 h4) ⟨fun _ h => h, trivial⟩

/-- No vote no is left: the abort has arrived, and its voter has taken Close. -/
theorem Still.no_voted [Finite Ag] (x : Ag) (e : Att Ag) (g : A) : .voted e g ∉ s.conf x := by
  intro h1
  obtain ⟨H, I, K, R⟩ := h.facts wf
  have hj := (h.joined wf M _ _ h1).1
  have hsd := hs.no_send wf M h hw
  obtain ⟨h2, h3, h4⟩ := K.voted_ok _ _ _ h1
  have h5 : e ∈ H.abt := ((K.voted_sent _ _ _ h1).resolve_left
    ((hs.no_attempt wf M h hw hΔ hh e.by_ e).1 x)).resolve_left (R.voted_com _ _ _ h1)
  rcases K.aborted e g x h5 h4 (.inr (.inr (.inr h1))) with h6 | h6 | ⟨-, h6 | h6⟩
  · exact hs.loc hw hj (.closeAbort h3 h4 h6 (.inr (.inr h1))) ⟨fun _ h => h, trivial⟩
  · exact hsd _ _ _ h6
  · exact hs.loc hw hj (.closeRetry h3 h4 h6 h1) ⟨fun _ h => h, trivial⟩
  · exact hsd _ _ _ h6

end Still

/-! ## The requests of the other acts -/

/-- In the round of `g` from a quiet state, the requests of the other acts wait.  The agent `p` is the only one with a
request of `g`, and only guards of `g` are willing, the volition of `g`. -/
structure Only (S : Sys Ag Atom Vol A) (g : A) (p : Ag) (c : PConf Ag Atom Vol A) : Prop where
  idle : ∀ h, h ≠ g → ∀ x k a, .asked k a h ∈ c x → S.guards h = ∅ ∧ a ≠ 0 ∧ (∀ y, .sent ⟨x, k, a⟩ y ∉ c x) ∧
    ∀ z, .waits ⟨x, k, a⟩ z ∈ c x → .recd (.ready ⟨x, k, a⟩ z) ∉ c x ∧ ∀ u w, .send (.ready ⟨x, k, a⟩ z) w ∉ c u
  one : ∀ x k a, .asked k a g ∈ c x → x = p
  vol : ∀ x i, .willing i ∈ c x → i = S.vol g ∧ x ∈ S.guards g

/-- A quiet state has no request of an act with a guard, and its requests wait for voters that are not ready. -/
theorem Quiet.only [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (Q : Quiet S s) {g : A} {p : Ag} (hp : IsProposer S g p) :
    Only S g p s.conf ∧ (∀ x k a g, .asked k a g ∈ s.conf x → S.guards g = ∅) := by
  obtain ⟨H, I, K, R⟩ := Q.reach.facts wf
  have hu : ∀ x k a g, .asked k a g ∈ s.conf x → S.guards g = ∅ := by
    intro x k a g h1
    by_contra h2
    have h3 := (Q.still.asked_ready wf M Q.reach Q.wills hΔ hh h1).2
      (((I.asked_proposer _ _ _ _ h1).resolve_right fun h => h2 h.1).1)
    rcases h3 with h3 | ⟨e, g', h3⟩
    · exact Q.willing _ _ h3
    · exact (Q.still.no_attempt wf M Q.reach Q.wills hΔ hh x e).2.2 _ _ h3
  refine ⟨⟨fun h _ x k a h1 => ?_, fun x k a h1 => ?_, fun x i h1 => absurd h1 (Q.willing _ _)⟩, hu⟩
  · have hg := hu _ _ _ _ h1
    have hr := Q.still.asked_ready wf M Q.reach Q.wills hΔ hh h1
    have hj := (Q.reach.joined wf M _ _ h1).1
    obtain ⟨y, hy⟩ := first_voter wf (I.asked_voter _ _ _ _ h1)
    refine ⟨hg, ?_, (Q.still.no_attempt wf M Q.reach Q.wills hΔ hh x _).1, fun z h2 => ⟨fun h3 => ?_, fun u w =>
      Q.still.no_send wf M Q.reach Q.wills _ _ _⟩⟩
    · rintro rfl
      exact Q.still.loc Q.wills hj (.attempt h1 hr (by rw [hg]; simp) hy) ⟨fun _ h => h, trivial⟩
    · exact Q.still.loc Q.wills hj (.attemptNext h1 hr (R.waits_at _ _ _ _ _ h2 h1).1 h2 h3 hy) ⟨fun _ h => h, trivial⟩
  · have hg := hu _ _ _ _ h1
    rw [((I.asked_proposer _ _ _ _ h1).resolve_left (by rw [hg]; simp)).2]
    exact (hp.resolve_left (by rw [hg]; simp)).2.symm

/-- The transitions of the round of `g` by `p`: those of `PLabel.In`, the Ask of `p`, and those by which a guard of `g`
becomes willing. -/
def PLabel.Of (S : Sys Ag Atom Vol A) (g : A) (p : Ag) (c : PConf Ag Atom Vol A) : PLabel Ag Vol A → Prop
  | .will _ _ | .meet _ _ => True
  | .create g' => g' = g
  | .loc x (.willing i) => i = S.vol g ∧ x ∈ S.guards g
  | .loc x (.ask h) => h = g ∧ x = p
  | l => l.In S {g} c

theorem PLabel.In.of {g : A} {p : Ag} {c : PConf Ag Atom Vol A} {l : PLabel Ag Vol A} (h : l.In S {g} c) :
    l.Of S g p c := by
  cases l with
  | loc x l => cases l <;> first | exact h | exact h.2.elim
  | communicate => exact h
  | _ => exact h.elim

theorem Only.step (wf : S.WF) (h : PReach S s) {g : A} {p : Ag} (O : Only S g p s.conf) {l : PLabel Ag Vol A}
    (hl : l.Of S g p s.conf) (hs : PStep S s l t) : Only S g p t.conf := by
  obtain ⟨H, I, K, R⟩ := h.facts wf
  have new : ∀ x k a h, .asked k a h ∈ t.conf x → .asked k a h ∉ s.conf x → h = g ∧ x = p := by
    intro x k a h h1 h0
    rcases hs.gained h0 h1 id with ⟨μ, w, -, e', -⟩ | ⟨l', D, N', rfl, hf, hN⟩
    · exact absurd e' (by simp)
    · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
      case ask => obtain ⟨-, -, rfl⟩ := hN; exact hl
      case attempt h2 _ _ _ =>
        obtain ⟨rfl, rfl, rfl⟩ := hN
        by_cases e : h = g
        · subst e; exact ⟨rfl, O.one _ _ _ h2⟩
        · exact absurd rfl (O.idle h e _ _ _ h2).2.1
      case attemptNext h2 _ _ h3 h4 _ =>
        obtain ⟨rfl, rfl, rfl⟩ := hN
        by_cases e : h = g
        · subst e; exact ⟨rfl, O.one _ _ _ h2⟩
        · exact absurd h4 ((O.idle h e _ _ _ h2).2.2.2 _ h3).1
  refine ⟨fun h hne x k a h1 => ?_, fun x k a h1 => ?_, fun x i h1 => ?_⟩
  · have h0 : .asked k a h ∈ s.conf x := by_contra fun h0 => hne (new _ _ _ _ h1 h0).1
    obtain ⟨o1, o2, o3, o4⟩ := O.idle h hne _ _ _ h0
    have o3' : ∀ y, .sent ⟨x, k, a⟩ y ∉ t.conf x := by
      intro y h2
      rcases hs.gained (o3 y) h2 id with ⟨μ, w, -, e', -⟩ | ⟨l', D, N', rfl, hf, hN⟩
      · exact absurd e' (by simp)
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
        case attempt h3 _ _ _ =>
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hN
          exact absurd (I.asked_unique _ _ _ _ _ _ h3 h0).1 (by simp)
        case attemptNext h3 _ _ _ _ _ =>
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hN
          exact absurd (I.asked_unique _ _ _ _ _ _ h3 h0).1 (by simp)
        case attemptOn h3 _ _ _ =>
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hN
          exact o3 _ h3
    have hw : ∀ z, .waits ⟨x, k, a⟩ z ∈ t.conf x → .waits ⟨x, k, a⟩ z ∈ s.conf x := by
      intro z h2
      by_contra h3
      rcases hs.gained h3 h2 id with ⟨μ, w, -, e', -⟩ | ⟨l', D, N', rfl, hf, hN⟩
      · exact absurd e' (by simp)
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
        case abort h4 _ =>
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hN
          exact o3 _ h4
    have ready : ∀ u l' D N' z, l = .loc u l' → Fires S u (s.conf u) l' D N' →
        (∃ w, .send (.ready ⟨x, k, a⟩ z) w ∈ N') ∨ .recd (.ready ⟨x, k, a⟩ z) ∈ N' → False := by
      rintro u l' D N' z rfl hf hN
      cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
      case consent => exact o2 hN.1.2.2
      case consentAgain h3 _ =>
        obtain ⟨rfl, rfl⟩ := hN
        have h4 := (I.atts_asked _ _ _ _ (R.again_ok _ _ _ h3).1 h0).2
        subst h4
        rcases hl.2 with h5 | h5
        · exact hne h5
        · exact h5 o1
    refine ⟨o1, o2, o3', fun z h2 => ?_⟩
    obtain ⟨o5, o6⟩ := o4 z (hw z h2)
    refine ⟨fun h3 => ?_, fun u w h3 => ?_⟩
    · rcases hs.gained o5 h3 id with ⟨μ, w, -, e', h4⟩ | ⟨l', D, N', e, hf, hN⟩
      · simp only [PAtom.recd.injEq] at e'; subst e'; exact o6 _ _ h4
      · exact ready _ _ _ _ _ e hf (.inr hN)
    · rcases hs.gained (o6 u w) h3 id with ⟨μ, w, -, e', h4⟩ | ⟨l', D, N', e, hf, hN⟩
      · exact absurd e' (by simp)
      · exact ready _ _ _ _ _ e hf (.inl ⟨_, hN⟩)
  · by_cases h0 : .asked k a g ∈ s.conf x
    · exact O.one _ _ _ h0
    · exact (new _ _ _ _ h1 h0).2
  · by_cases h0 : .willing i ∈ s.conf x
    · exact O.vol _ _ h0
    · cases hs with
      | will => exact absurd h1 h0
      | unwill => exact absurd h1 h0
      | join => exact hl.elim
      | meet => simp only [Function.update_apply] at h1; split at h1 <;> simp_all
      | create h3 h4 => simp at h1 h0; simp [PLabel.Of] at hl; grind
      | communicate hxy => simp only [mem_comm hxy] at h1; grind
      | loc _ hf =>
        simp only [mem_upd] at h1
        rcases h1 with ⟨rfl, h1 | h1⟩ | ⟨-, h1⟩
        · exact absurd h1.1 h0
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at h1 <;> subst h1 <;> exact hl
        · exact absurd h1 h0

end Grassroots.IVMAT
