/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the round of an act from a
quiet state, for the proof of Proposition (Completeness).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Starts

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {s t u : PState Ag Atom Vol A}
  {L L' : Seg Ag Atom Vol A} {Δ : Ag → Set Atom} {g : A} {p : Ag} {c : Ag → Set Atom}

/-- What holds of the state before each stage; `c` is the configuration of the value of `σ`. -/
structure Stage (S : Sys Ag Atom Vol A) (s : PState Ag Atom Vol A) (c : Ag → Set Atom) : Prop where
  quiet : Quiet S s
  app : ∀ x, (s.conf x).app = c x
  person : ∀ x, S.person x → .joined ∈ s.conf x
  from_ : ∀ x, .joined ∈ s.conf x → S.person x ∨ (c x).Nonempty

theorem Stage.joined (wf : S.WF) (M : Names S) (h : Stage S s c) {x : Ag} (hx : S.person x ∨ (c x).Nonempty) :
    .joined ∈ s.conf x := by
  rcases hx with hx | ⟨a, ha⟩
  · exact h.person x hx
  · rw [← h.app] at ha; exact (h.quiet.reach.joined wf M x _ ha).1

theorem Stage.empty (wf : S.WF) (M : Names S) (h : Stage S s c) {x : Ag} (hx : ¬ S.person x) (hc : c x = ∅) :
    s.conf x = ∅ := by
  ext b
  refine ⟨fun hb => ?_, fun hb => hb.elim⟩
  rcases h.from_ x (h.quiet.reach.joined wf M x _ hb).1 with h1 | h1
  · exact hx h1
  · rw [hc] at h1; exact Set.not_nonempty_empty h1

/-- In a quiet state no agent has a request of an act that has a guard. -/
theorem Quiet.fresh [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (Q : Quiet S s) (hu : S.guards g ≠ ∅) (hp : IsProposer S g p) :
    Fresh g s.conf := by
  have hf : Free g s.conf := fun x k a h => hu ((Q.only wf M hΔ hh hp).2 x k a g h)
  have hs := fun x μ y => Q.still.no_send wf M Q.reach Q.wills (x := x) (μ := μ) (y := y)
  refine ⟨hf, fun x q k h1 => ?_, fun x q k y => hs _ _ _⟩
  obtain ⟨H, I, K, R⟩ := Q.reach.facts wf
  rcases R.ended q k g x (.inr h1) with ⟨a, h2⟩ | h2 | h2 | ⟨-, a, h2 | h2⟩
  · exact hf _ _ _ h2
  · exact hs _ _ _ h2
  · obtain ⟨h3, h4, -⟩ := R.rec_ok _ _ _ _ h1
    exact Q.still.loc Q.wills (Q.reach.joined wf M _ _ h1).1 (.closeCancel (wf.guards_voters g h3) h4 h2
      (fun a g' => Q.still.no_voted wf M Q.reach Q.wills hΔ hh x _ g') fun _ => h1) ⟨fun _ h => h, trivial⟩
  · exact hs _ _ _ h2
  · exact Q.still.no_due wf M Q.reach Q.wills hΔ hh x _ g (.inl h2)

theorem Willed.present (W : Willed S c g) (happ : ∀ x, (s.conf x).app = c x) {y : Ag} (hy : y ∈ S.guards g) :
    (S.person y ∨ S.operated y) ∧ (S.person y ∨ ∃ a, S.undertaking a ∧ a ∈ (s.conf y).app) := by
  refine ⟨(W.guards y hy).imp id And.left, ?_⟩
  by_cases hp : S.person y
  · exact .inl hp
  · obtain ⟨a, h1, h2⟩ := W.undertook y hp ((W.guards y hy).resolve_left hp).2
    exact .inr ⟨a, h2, by rw [happ]; exact h1⟩

/-- The act `g` is ready in `c` at each of its voters. -/
def Sys.AtVoters (S : Sys Ag Atom Vol A) (c : Ag → Set Atom) (g : A) : Prop := ∀ m ∈ S.voters g, S.cond g m (c m)

/-- "The round of an act" that has a guard starts: its proposer meets each guard that it does not name, is willing, and
asks, and each other guard is willing by the request. -/
theorem start [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (F : Firsts S) (h : Stage S s c)
    (hu : S.guards g ≠ ∅) (hg : S.firstTerm g) (W : Willed S c g) (hcd : S.AtVoters c g) :
    ∃ p L t, Started S g p s L t := by
  obtain ⟨y, hy, hi, hstart, hun⟩ := F.first g hu
  have hp : IsProposer S g y := .inl ⟨hy, hi⟩
  have hv := wf.guards_voters g
  have hjg : ∀ z ∈ S.guards g, .joined ∈ s.conf z := fun z hz => h.joined wf M ((W.guards z hz).imp id And.right)
  have hcr : ∀ z ∈ S.created g, ¬ S.person z ∧ s.conf z = ∅ := by
    intro z hz
    obtain ⟨h1, h2⟩ := F.created g z _ hz (hcd z (by
      rw [wf.creating g (Set.ne_empty_iff_nonempty.2 ⟨z, hz⟩)]; exact ha.created_parts g hz))
    refine ⟨h1, h.empty wf M h1 ?_⟩
    by_contra h3
    obtain ⟨a, h4, h5⟩ := W.undertook z h1 (Set.ne_empty_iff_nonempty.1 h3)
    exact h2 a h4 h5
  have hyc : y ∉ S.created g := by
    intro hz
    have h1 := hjg y hy
    rw [(hcr y hz).2] at h1; exact h1
  have O := (h.quiet.only wf M hΔ hh hp).1
  have nd := h.quiet.still.no_due wf M h.quiet.reach h.quiet.wills hΔ hh
  obtain ⟨L₁, t₁, P₁, F₁, hm, hsame⟩ := meets wf h.quiet.reach h.quiet.wills O nd (h.quiet.fresh wf M hΔ hh hu hp)
    (hjg y hy) (S.unnamed g y) (fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hun z hz
      obtain ⟨_, hw⟩ := W.reach
      obtain ⟨h4, h5⟩ := h3 _ hw (hcd y (hv hy)) (hcd z (hv h2))
      exact ⟨h1, h4, h5, h.person z h5⟩)
  have hk : Knows S g y (t₁.conf y) := ⟨by rw [P₁.app, h.app]; exact F.other g y _ (hcd y (hv hy)), hm⟩
  have pres : ∀ {t : PState Ag Atom Vol A} {L}, Pre S g y s L t → ∀ z ∈ S.guards g, Present S z (t.conf z) := by
    intro t L P z hz
    exact (W.present h.app hz).2.imp id fun ⟨a, h1, h2⟩ => ⟨a, h1, by rw [← P.app] at h2; exact h2⟩
  have hjy := P₁.keep y _ (by simp) (by simp) (hjg y hy)
  have hop := (W.present h.app hy).1
  -- the proposer is willing
  obtain ⟨L₂, c₂, P₂, hw₂, F₂⟩ : ∃ L c', Pre S g y t₁ L ⟨c', ∅⟩ ∧ .willing (S.vol g) ∈ c' y ∧ Fresh g c' := by
    have P1 := P₁
    obtain ⟨c₁, w⟩ := t₁
    obtain rfl : w = ∅ := P₁.wills
    by_cases hcg : S.created g = ∅
    · obtain ⟨L, c', k1, k2, k3⟩ := wills_by wf P1.reach P1.only P1.due hy hjy hop
        (.willing hy hcg hk (pres P1 y hy) (no_req wf P1.only hu (F₁.free y)))
      exact ⟨L, c', k1, k2, k3 F₁⟩
    · have hz1 : ∀ z ∈ S.created g, ¬ S.person z ∧ c₁ z = ∅ := by
        intro z hz
        refine ⟨(hcr z hz).1, ?_⟩
        have := hsame z (by rintro rfl; exact hyc hz)
        exact this.trans (hcr z hz).2
      have s2 := PStep.create (S := S) (c := c₁) (w := insert (y, .create y (S.vol g) (S.created g)) ∅) (hstart hcg) hy
        (Set.ne_empty_iff_nonempty.1 hcg) hk (pres P1 y hy) hjy hyc hz1 (.inl rfl)
      have F0 : Fresh g c₁ := F₁
      have F3 := Fresh.step (s := ⟨c₁, _⟩) F0 (l := .create g) (by simp) s2
      refine ⟨_, _, Pre.of (g := g) (p := y) wf P1.reach P1.only P1.due
        (will_exec (.create (hstart hcg) hy (Set.ne_empty_iff_nonempty.1 hcg)) (hop.imp id fun h => ⟨h, _, hjy⟩) id) rfl
        s2 ?_ rfl rfl (happ := ?_) (keep := ?_) (join := ?_), ?_, ?_⟩
      · ext z; simp; rintro rfl; rfl
      · intro x a; simp
      · intro x b _ _ hb; exact .inl (.inl hb)
      · rintro x ((hb | ⟨-, hb | ⟨z, -, hb⟩⟩) | ⟨hb, -⟩)
        · exact .inl hb
        · simp at hb
        · simp at hb
        · exact .inr hb
      · exact .inl (.inr ⟨rfl, .inl rfl⟩)
      · exact F3
  have P12 := P₁.trans P₂
  -- it asks
  have hr2 : IsReady S g y (c₂ y) := ⟨by
    have := P12.app y
    simp only at this
    rw [this, h.app]; exact hcd y (hv hy), fun _ => .inl hw₂⟩
  obtain ⟨t₃, -, P₃, hq⟩ := asks wf P₂.reach P₂.only P₂.due hg hp (P₂.keep _ _ (by simp) (by simp) hjy) hr2
    (F₂.free y) (F₂.recd y)
  have P13 := P12.trans P₃
  -- each other guard is willing
  obtain ⟨L₄, t₄, P₄, hw₄⟩ := others_will wf M P13.reach P13.wills P13.only P13.due hq
    (P₃.keep _ _ (by simp) (by simp) hw₂) (S.guards g \ {y}) (fun z hz => by
      refine ⟨hz.2, hz.1, P13.keep _ _ (by simp) (by simp) (hjg z hz.1), (W.present h.app hz.1).1, ?_⟩
      exact (W.present h.app hz.1).2.imp id fun ⟨a, h1, h2⟩ => ⟨a, h1, by rw [P13.app]; exact h2⟩)
  refine ⟨y, _, t₄, P13.trans P₄, hp, ?_, fun v hv => ?_⟩
  · obtain ⟨k, a, hq⟩ := hq
    exact ⟨k, a, P₄.keep _ _ (by simp) (by simp) hq⟩
  · by_cases e : v = y
    · subst e; exact P₄.keep _ _ (by simp) (by simp) (P₃.keep _ _ (by simp) (by simp) hw₂)
    · exact hw₄ v ⟨hv, e⟩

/-! ## The state after a round -/

theorem Still.mono {G G' : Set A} (h : Still S G s) (hG : G' ⊆ G) : Still S G' s := by
  intro l t hl
  refine h l t ?_
  cases l with
  | loc x l =>
    refine ⟨hl.1, ?_⟩
    have h2 := hl.2
    cases l <;> first | exact h2 | exact h2.imp (fun h => hG h) id
  | communicate => trivial
  | _ => exact hl.elim

theorem Path.joined {G : Set A} (wf : S.WF) (M : Names S) (P : Path S G s L t) (h : PReach S s) (x : Ag) :
    .joined ∈ t.conf x ↔ .joined ∈ s.conf x := by
  induction P with
  | nil => exact .rfl
  | @cons s l t L s' h1 h2 P ih =>
    refine (ih (.step h h1)).trans ⟨fun h3 => ?_, fun h3 => ?_⟩
    · cases h1 with
      | communicate hxy => simp only [mem_comm hxy] at h3; grind
      | loc _ hf =>
        simp only [mem_upd] at h3
        rcases h3 with ⟨rfl, h3 | h3⟩ | ⟨-, h3⟩
        · exact h3.1
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at h3
        · exact h3
      | _ => exact h2.elim
    · by_contra h4
      rcases h1.lost h3 h4 with ⟨μ, y, -, e⟩ | ⟨l', D, N', rfl, hf, hD⟩
      · exact absurd e (by simp)
      · exact (fires_agents wf (h.joined wf M) h3 hf).1 hD

/-- An agent asks for an act only in its first term. -/
theorem PReach.asked_first (h : PReach S s) : ∀ x k a g, .asked k a g ∈ s.conf x → S.firstTerm g := by
  induction h with
  | init => exact fun _ _ _ _ h => h.elim
  | @step s l t _ hs ih =>
    intro x k a g h1
    by_cases h0 : .asked k a g ∈ s.conf x
    · exact ih _ _ _ _ h0
    · rcases hs.gained h0 h1 id with ⟨μ, w, -, e', -⟩ | ⟨l', D, N', rfl, hf, hN⟩
      · exact absurd e' (by simp)
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
        case ask h2 _ _ _ _ => obtain ⟨-, -, rfl⟩ := hN; exact h2
        case attempt h2 _ _ _ => obtain ⟨-, -, rfl⟩ := hN; exact ih _ _ _ _ h2
        case attemptNext h2 _ _ _ _ _ => obtain ⟨-, -, rfl⟩ := hN; exact ih _ _ _ _ h2

/-- The act `g` is taken from a state in which no transaction is due, and the local states are those of `c`. -/
def Commits (S : Sys Ag Atom Vol A) (c : Ag → Set Atom) (g : A) : Prop :=
  ∃ s t x e, PReach S s ∧ PStep S s (.loc x (.commit e g)) t ∧ (sigma S s).conf = c

theorem Commits.atVoters (wf : S.WF) (hΔ : S.HasDeliveries Δ) (h : Commits S c g) : S.AtVoters c g := by
  obtain ⟨s, t, x, e, h1, h2, rfl⟩ := h
  exact (((h1.good wf hΔ).step wf hΔ h2).2.2 _ _ _ rfl).2.1

/-- After a round the state is quiet again, and the value of `σ` is as before, or is the next one by `g`. -/
theorem Stage.after (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ) (F : Firsts S)
    (h : Stage S s c) (hc : ∀ x, ¬ S.person x → (c x).Nonempty → ∃ a ∈ c x, S.undertaking a)
    (P : Pre S g p s L t) (D : Did S g p t L' u)
    (h0 : Seg.takes L' = [] → (∀ x i, .willing i ∉ t.conf x) ∧ S.created g = ∅) :
    (Seg.takes L' = [] ∧ Stage S u c) ∨
      Seg.takes L' = [g] ∧ S.firstTerm g ∧ Commits S c g ∧ Stage S u (S.produce c g) := by
  have happ : ∀ x, (t.conf x).app = c x := fun x => (P.app x).trans (h.app x)
  have hps : ∀ x, S.person x → .joined ∈ u.conf x := fun x hx =>
    (D.path.joined wf M P.reach x).2 (P.keep x _ (by simp) (by simp) (h.person x hx))
  have hq : (∀ x i, .willing i ∉ u.conf x) → Quiet S u := fun h1 => ⟨D.reach, D.wills, h1, D.still.mono (by simp)⟩
  rcases D.takes with ⟨h1, h2, h3⟩ | ⟨h1, h2, a, b, e, k1, k2, k3, k4, k5⟩
  · obtain ⟨h4, h5⟩ := h0 h1
    refine .inl ⟨h1, hq fun x i hi => h4 x i (h3 x i hi), fun x => (h2 x).trans (happ x), hps, fun x hx => ?_⟩
    rcases P.join x ((D.path.joined wf M P.reach x).1 hx) with h6 | h6
    · exact h.from_ x h6
    · rw [h5] at h6; exact h6.elim
  · have e1 : (fun x => (t.conf x).app) = c := funext happ
    have hr : Commits S c g := ⟨a, b, p, e, k1, k4, by
      funext x; rw [← happ x, ← k3 x]; exact sigma_quiet k2 x⟩
    have hf : S.firstTerm g := by
      cases k4 with
      | loc _ hf => cases hf with
        | commit h6 => exact k1.asked_first _ _ _ _ h6
    refine .inr ⟨h1, hf, hr, hq h2, fun x => (k5 x).trans (by rw [e1]), hps, fun x hx => ?_⟩
    by_cases hp : S.person x
    · exact .inl hp
    · right
      rcases P.join x ((D.path.joined wf M P.reach x).1 hx) with h6 | h6
      · obtain ⟨a, h7, h8⟩ := hc x hp ((h.from_ x h6).resolve_left hp)
        exact ⟨a, .inl ⟨h7, fun hd => wf.permanent g x _ a hd h8⟩⟩
      · obtain ⟨a, h7, -⟩ := F.creates g x h6 (c x)
        exact ⟨a, .inr h7⟩

/-- The round of an act that has a guard, and is ready, takes it. -/
theorem guarded_round [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (F : Firsts S) (h : Stage S s c)
    (hu : S.guards g ≠ ∅) (hg : S.firstTerm g) (W : Willed S c g) (hr : S.AtVoters c g) :
    ∃ L t, Exec S s L t ∧ Seg.takes L = [g] ∧ Commits S c g ∧ Stage S t (S.produce c g) := by
  obtain ⟨p, L, t, B⟩ := start wf M hΔ hh ha F h hu hg W hr
  obtain ⟨L', u, D⟩ := round wf M hΔ hh B.pre.reach B.pre.wills B.pre.only B.pre.due
  have h1 := D.commits wf M hΔ hh ha hg B.pre.reach B.proposer B.pre.due B.asked fun v hv =>
    ⟨by rw [B.pre.app, h.app]; exact hr v hv, B.willing v⟩
  rcases h.after wf M hΔ F W.undertook B.pre D (fun h2 => by rw [h1] at h2; exact absurd h2 (by simp)) with
    ⟨h2, -⟩ | ⟨-, -, h3, h2⟩
  · rw [h1] at h2; exact absurd h2 (by simp)
  · exact ⟨_, u, B.pre.exec.append D.path.exec, by
      rw [Seg.takes, List.flatMap_append]; exact congrArg₂ (· ++ ·) B.pre.takes h1, h3, h2⟩

/-! ## Fairness -/

/-- In one of the states of a sequence the class is not enabled, or a transition of the sequence is of the class. -/
def Fair (S : Sys Ag Atom Vol A) (κ : Cls Ag Vol A) (s : PState Ag Atom Vol A) (L : Seg Ag Atom Vol A) : Prop :=
  ¬ EnabledApart S ∅ κ s ∨ ∃ x ∈ L, ¬ EnabledApart S ∅ κ x.2 ∨ x.1.cls S = some κ

theorem Exec.last (h : Exec S s L t) : t = s ∨ ∃ x ∈ L, x.2 = t := by
  induction L generalizing s with
  | nil => exact .inl h.symm
  | cons a L ih =>
    rcases ih h.2 with h1 | ⟨x, h1, h2⟩
    · exact .inr ⟨a, by simp, h1.symm⟩
    · exact .inr ⟨x, by simp [h1], h2⟩

theorem Fair.left {κ : Cls Ag Vol A} (h : Fair S κ s L) : Fair S κ s (L ++ L') :=
  h.imp id fun ⟨x, h1, h2⟩ => ⟨x, List.mem_append_left _ h1, h2⟩

theorem Fair.right {κ : Cls Ag Vol A} (E : Exec S s L t) (h : Fair S κ t L') : Fair S κ s (L ++ L') := by
  rcases h with h | ⟨x, h1, h2⟩
  · rcases E.last with rfl | ⟨x, h1, rfl⟩
    · exact .inl h
    · exact .inr ⟨x, List.mem_append_left _ h1, .inl h⟩
  · exact .inr ⟨x, List.mem_append_right _ h1, h2⟩

theorem enabled_ask {x : Ag} (h : EnabledApart S ∅ (.ask x g) s) :
    ∃ t, PStep S s (.loc x (.ask g)) t := by
  obtain ⟨l, t, ⟨h1, -⟩, h2, -⟩ := h
  cases l with
  | loc y l =>
    cases l <;> simp [PLabel.cls, Rule.cls] at h1
    case ask => obtain ⟨rfl, rfl⟩ := h1; exact ⟨t, h2⟩
    all_goals split at h1 <;> simp at h1
  | _ => simp [PLabel.cls] at h1

/-- The round of an act with no guard, from a quiet state: its proposer asks if it may.  It takes the act exactly if the
act is ready at each voter, and each liveness class of the act is not enabled in one of its states, or has a transition in it. -/
theorem free_round [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (F : Firsts S) (h : Stage S s c)
    (hc : ∀ x, ¬ S.person x → (c x).Nonempty → ∃ a ∈ c x, S.undertaking a) (hu : S.guards g = ∅) :
    ∃ L t, Exec S s L t ∧ (Seg.takes L = [] ∧ Stage S t c ∧ (S.firstTerm g → ¬ S.AtVoters c g) ∨
        Seg.takes L = [g] ∧ S.firstTerm g ∧ Commits S c g ∧ Stage S t (S.produce c g)) ∧
      ∀ κ : Cls Ag Vol A, (∃ x, κ = .ask x g) ∨ (∃ x e, κ = .consent x e g) → Fair S κ s L := by
  obtain ⟨p, hp⟩ : ∃ p, p = S.proposer g := ⟨_, rfl⟩
  have hP : IsProposer S g p := .inr ⟨hu, hp⟩
  have hu' : ∀ x, x ∉ S.guards g := by rw [hu]; exact fun _ => id
  have O := (h.quiet.only wf M hΔ hh hP).1
  have nd := h.quiet.still.no_due wf M h.quiet.reach h.quiet.wills hΔ hh
  have hcr := F.guarded g hu
  have hnr : ∀ q k, .recd (.req q k g) ∉ s.conf p := by
    intro q k h1
    obtain ⟨H, I, K, R⟩ := h.quiet.reach.facts wf
    exact hu' _ (R.rec_ok _ _ _ _ h1).1
  have hQ := h.quiet
  -- the proposer asks if it may
  obtain ⟨L, t, P, hw, hask, hq⟩ : ∃ L t, Pre S g p s L t ∧ (∀ x i, .willing i ∉ t.conf x) ∧
      ((∀ t, ¬ PStep S s (.loc p (.ask g)) t) ∨ ∃ x ∈ L, x.1.cls S = some (.ask p g)) ∧
      (S.firstTerm g → S.AtVoters c g → ∃ k a, .asked k a g ∈ t.conf p) := by
    by_cases hA : ∃ t, PStep S s (.loc p (.ask g)) t
    · obtain ⟨t₀, hA⟩ := hA
      have hwills := hQ.wills
      have happ := h.app
      obtain ⟨c₀, w⟩ := s
      obtain rfl : w = ∅ := hwills
      cases hA with
      | loc hj hf =>
        cases hf with
        | ask _ h2 _ h3 h4 h5 =>
          obtain ⟨t, -, k1, k2⟩ := asks wf hQ.reach O nd h2 hP hj h3 h4 h5
          refine ⟨_, t, k1, fun x i hi => ?_, .inr ⟨_, List.mem_singleton.2 rfl, rfl⟩, fun _ _ => k2⟩
          exact hu' x ((k1.only.vol x i hi).2)
    · refine ⟨[], s, .refl hQ.reach hQ.wills O nd, hQ.willing, .inl fun t ht => hA ⟨t, ht⟩, fun h1 h2 => ?_⟩
      by_contra h3
      push Not at h3
      have h4 : S.cond g p (c p) := h2 p (hp ▸ wf.proposer_voter g hu)
      have h5 : .joined ∈ s.conf p := h.joined wf M (.inr (ha.undertaken g p _ hu (hp ▸ wf.proposer g hu) h4))
      have hwills := hQ.wills
      have happ := h.app p
      obtain ⟨c₀, w⟩ := s
      obtain rfl : w = ∅ := hwills
      obtain ⟨t, k1, -⟩ := asks wf hQ.reach O nd h1 hP h5
        ⟨by rw [show (c₀ p).app = c p from happ]; exact h4, fun h6 => absurd h6 (hu' p)⟩ h3 hnr
      exact hA ⟨t, k1⟩
  obtain ⟨L', u, D⟩ := round wf M hΔ hh P.reach P.wills P.only P.due
  refine ⟨L ++ L', u, P.exec.append D.path.exec, ?_, ?_⟩
  · have e1 : Seg.takes (L ++ L') = Seg.takes L' := by
      rw [Seg.takes, List.flatMap_append]; exact congrArg (· ++ _) P.takes
    rw [e1]
    refine (h.after wf M hΔ F hc P D fun _ => ⟨hw, hcr⟩).imp (fun ⟨h1, h2⟩ => ⟨h1, h2, fun h3 h4 => ?_⟩) id
    have := D.commits wf M hΔ hh ha h3 P.reach hP P.due (hq h3 h4) fun v hv =>
      ⟨by rw [P.app, h.app]; exact h4 v hv, fun h5 => absurd h5 (hu' v)⟩
    rw [h1] at this; exact absurd this (by simp)
  · rintro κ (⟨x, rfl⟩ | ⟨x, e, rfl⟩)
    · refine Fair.left ?_
      by_cases h1 : EnabledApart S ∅ (.ask x g) s
      · obtain ⟨t', h2⟩ := enabled_ask h1
        have h3 : x = p := by
          cases h2 with
          | loc _ hf => cases hf with
            | ask h3 => exact ((h3.resolve_left fun h3 => hu' _ h3.1).2).trans hp.symm
        subst h3
        rcases hask with h3 | ⟨y, h3, h4⟩
        · exact absurd h2 (h3 _)
        · exact .inr ⟨y, h3, .inr h4⟩
      · exact .inl h1
    · refine Fair.right P.exec (?_ : Fair S _ t L')
      have h1 : ¬ EnabledApart S ∅ (.consent x e g) u := by
        intro h1
        rcases D.still.enabled D.wills h1 with ⟨_, _, h2⟩ | ⟨_, _, _, h2, h3, -⟩
        · simp at h2
        · simp at h2; exact h3 h2.2.2.symm
      have := Fair.right (L' := []) D.path.exec (.inl h1)
      rwa [List.append_nil] at this

end Grassroots.IVMAT
