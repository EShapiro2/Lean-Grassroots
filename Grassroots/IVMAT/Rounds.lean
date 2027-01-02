/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the round of an act, for
the proof of Proposition (Completeness).
Source: EShapiro2/IVMAT, commit 59d396a, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Quiet

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {s t u : PState Ag Atom Vol A}
  {L L' : Seg Ag Atom Vol A} {Δ : Ag → Set Atom} {g : A} {p : Ag}

theorem Path.only (wf : S.WF) (P : Path S {g} s L t) (h : PReach S s) (O : Only S g p s.conf) : Only S g p t.conf := by
  induction P with
  | nil => exact O
  | cons h1 h2 _ ih => exact ih (.step h h1) (O.step wf h h2.of h1)

/-! ## The commit -/

/-- No agent has a request of `g`. -/
def Free (g : A) (c : PConf Ag Atom Vol A) : Prop := ∀ x k a, .asked k a g ∉ c x

/-- A commit in the round of `g` by `p` is of `g` and of `p`, and ends the request. -/
theorem Only.commit (wf : S.WF) (h : PReach S s) (O : Only S g p s.conf) {x : Ag} {e : Att Ag} {g' : A}
    (hs : PStep S s (.loc x (.commit e g')) t) :
    g' = g ∧ x = p ∧ Free g t.conf ∧ ∀ y, y ≠ x → ∀ μ, .recd μ ∈ s.conf y → .recd μ ∈ t.conf y := by
  obtain ⟨H, I, -, -⟩ := h.facts wf
  cases hs with
  | loc hj hf _ =>
    cases hf with
    | @commit _ k a h1 _ h2 =>
      obtain ⟨h3, -⟩ := I.own _ _ _ _ h2 rfl
      obtain rfl : g' = g := by_contra fun hne => (O.idle _ hne _ _ _ h1).2.2.1 _ h3
      obtain rfl := O.one _ _ _ h1
      refine ⟨rfl, rfl, fun y k' a' h4 => ?_, fun y hy μ h4 => by simp [mem_upd, hy, h4]⟩
      simp only [mem_upd] at h4
      rcases h4 with ⟨rfl, h4 | h4⟩ | ⟨h4, h5⟩
      · obtain rfl := I.asked_act _ _ _ _ _ _ h1 h4.1
        obtain ⟨rfl, -⟩ := I.asked_unique _ _ _ _ _ _ h1 h4.1
        exact h4.2 (by simp)
      · simp at h4
      · exact h4 (O.one _ _ _ h5)

theorem Free.step (F : Free g s.conf) {l : PLabel Ag Vol A} (hl : ∀ x h, l ≠ .loc x (.ask h)) (hs : PStep S s l t) :
    Free g t.conf := by
  intro x k a h1
  rcases hs.gained (F x k a) h1 id with ⟨μ, w, -, e', -⟩ | ⟨l', D, N', rfl, hf, hN⟩
  · exact absurd e' (by simp)
  · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
    case ask => exact hl _ _ rfl
    case attempt h2 _ _ _ => obtain ⟨-, -, rfl⟩ := hN; exact F _ _ _ h2
    case attemptNext h2 _ _ _ _ _ => obtain ⟨-, -, rfl⟩ := hN; exact F _ _ _ h2

theorem PLabel.In.no_ask {G : Set A} {c : PConf Ag Atom Vol A} {l : PLabel Ag Vol A} (h : l.In S G c) :
    ∀ x h, l ≠ .loc x (.ask h) := by
  rintro x h rfl; exact h.2

theorem takes_cons (x : PLabel Ag Vol A × PState Ag Atom Vol A) : Seg.takes (x :: L) = x.1.takes ++ Seg.takes L := by
  simp [Seg.takes]

theorem takes_cases (l : PLabel Ag Vol A) : l.takes = [] ∨ ∃ x e g, l = .loc x (.commit e g) := by
  cases l with
  | loc x l => cases l <;> first | exact .inl rfl | exact .inr ⟨_, _, _, rfl⟩
  | _ => exact .inl rfl

theorem Path.free (wf : S.WF) (P : Path S {g} s L t) (h : PReach S s) (O : Only S g p s.conf) (F : Free g s.conf) :
    Seg.takes L = [] ∧ Free g t.conf := by
  induction P with
  | nil => exact ⟨rfl, F⟩
  | @cons s l t L s' h1 h2 _ ih =>
    obtain ⟨h3, h4⟩ := ih (.step h h1) (O.step wf h h2.of h1) (F.step h2.no_ask h1)
    refine ⟨?_, h4⟩
    rw [takes_cons, h3, List.append_nil]
    rcases takes_cases l with h5 | ⟨x, e, g', rfl⟩
    · exact h5
    · obtain ⟨rfl, rfl, -⟩ := O.commit wf h h1
      cases h1 with
      | loc _ hf => cases hf with
        | commit h6 => exact absurd h6 (F _ _ _)

/-- A round takes no act, or it takes `g` once. -/
theorem Path.split (wf : S.WF) (P : Path S {g} s L t) (h : PReach S s) (O : Only S g p s.conf) :
    Seg.takes L = [] ∨ Seg.takes L = [g] ∧ ∃ L₁ e a b L₂, Path S {g} s L₁ a ∧ Seg.takes L₁ = [] ∧
      PStep S a (.loc p (.commit e g)) b ∧ Path S {g} b L₂ t ∧ Seg.takes L₂ = [] ∧ Free g t.conf := by
  induction P with
  | nil => exact .inl rfl
  | @cons s l t L s' h1 h2 P ih =>
    rw [takes_cons]
    rcases takes_cases l with h5 | ⟨x, e, g', rfl⟩
    · rw [h5]
      rcases ih (.step h h1) (O.step wf h h2.of h1) with h3 | ⟨h3, L₁, e, a, b, L₂, k1, k2, k3⟩
      · exact .inl h3
      · exact .inr ⟨h3, (l, t) :: L₁, e, a, b, L₂, .cons h1 h2 k1, by rw [takes_cons, h5, k2]; rfl, k3⟩
    · obtain ⟨rfl, rfl, F, -⟩ := O.commit wf h h1
      obtain ⟨h3, h4⟩ := P.free wf (.step h h1) (O.step wf h h2.of h1) F
      refine .inr ⟨by rw [h3]; rfl, [], e, s, t, L, .nil, rfl, h1, P, h3, h4⟩

/-! ## The local states -/

theorem due_gained {l : PLabel Ag Vol A} (hs : PStep S s l t) (hl : l.takes = []) {x : Ag} {e : Att Ag} {h : A}
    (hd : Due t.conf x e h) : Due s.conf x e h := by
  rcases hd with hd | ⟨y, hd⟩
  · by_cases h0 : .recd (.commit e h) ∈ s.conf x
    · exact .inl h0
    · rcases hs.gained h0 hd id with ⟨μ, w, -, e', h1⟩ | ⟨l', D, N', rfl, hf, hN⟩
      · simp only [PAtom.recd.injEq] at e'; subst e'; exact .inr ⟨w, h1⟩
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
  · by_cases h0 : .send (.commit e h) x ∈ s.conf y
    · exact .inr ⟨y, h0⟩
    · rcases hs.gained h0 hd id with ⟨μ, w, -, e', h1⟩ | ⟨l', D, N', rfl, hf, hN⟩
      · exact absurd e' (by simp)
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
        case commit => simp [PLabel.takes] at hl

/-- With no commit and no transaction due, no local state changes, and no agent stops being willing. -/
theorem same_step {G : Set A} (nd : NoDue s.conf) {l : PLabel Ag Vol A} (hl : l.In S G s.conf) (ht : l.takes = [])
    (hs : PStep S s l t) : (∀ x a, .app a ∈ t.conf x ↔ .app a ∈ s.conf x) ∧
      (∀ x i, .willing i ∈ t.conf x ↔ .willing i ∈ s.conf x) ∧ NoDue t.conf := by
  refine ⟨?_, ?_, fun x e h hd => nd x e h (due_gained hs ht hd)⟩ <;>
  · intro x a
    cases hs with
    | communicate hxy => simp only [mem_comm hxy]; grind
    | loc _ hf =>
      simp only [mem_upd]
      cases hf
      case commit => simp [PLabel.takes] at ht
      case closeVoter h1 _ _ _ _ => exact absurd (.inl h1) (nd _ _ _)
      case closeRecipient h1 _ => exact absurd (.inl h1) (nd _ _ _)
      case willing => exact hl.2.elim
      case willingReq => exact hl.2.elim
      case willingAgain => exact hl.2.elim
      case withdraw => exact hl.2.elim
      all_goals simp [clears, toGuards, cancelHead, eq_sendTo]
      all_goals grind
    | _ => exact hl.elim

theorem Path.same {G : Set A} (P : Path S G s L t) (ht : Seg.takes L = []) (nd : NoDue s.conf) :
    (∀ x, (t.conf x).app = (s.conf x).app) ∧ (∀ x i, .willing i ∈ t.conf x ↔ .willing i ∈ s.conf x) ∧
      NoDue t.conf := by
  induction P with
  | nil => exact ⟨fun _ => rfl, fun _ _ => .rfl, nd⟩
  | cons h1 h2 _ ih =>
    rw [takes_cons, List.append_eq_nil_iff] at ht
    obtain ⟨h3, h4, h5⟩ := same_step nd h2 ht.1 h1
    obtain ⟨h6, h7, h8⟩ := ih ht.2 h5
    exact ⟨fun x => (h6 x).trans (Set.ext fun a => h3 x a), fun x i => (h7 x i).trans (h4 x i), h8⟩

/-- After the commit each guard of `g` is willing only as long as the transaction is due at it. -/
theorem Path.closed (wf : S.WF) (P : Path S {g} s L t) (h : PReach S s) (O : Only S g p s.conf) (ht : Seg.takes L = [])
    (W : ∀ x i, .willing i ∈ s.conf x → ∃ e, Due s.conf x e g) :
    ∀ x i, .willing i ∈ t.conf x → ∃ e, Due t.conf x e g := by
  induction P with
  | nil => exact W
  | @cons s l t L s' h1 h2 P ih =>
    rw [takes_cons, List.append_eq_nil_iff] at ht
    refine ih (.step h h1) (O.step wf h h2.of h1) ht.2 fun x i hi => ?_
    have h0 : .willing i ∈ s.conf x := by
      by_contra h0
      cases h1 with
      | communicate hxy => simp only [mem_comm hxy] at hi; grind
      | loc _ hf =>
        simp only [mem_upd] at hi
        rcases hi with ⟨rfl, hi | hi⟩ | ⟨-, hi⟩
        · exact h0 hi.1
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hi <;> exact h2.2
        · exact h0 hi
      | _ => exact h2.elim
    obtain ⟨e, hd⟩ := W x i h0
    obtain ⟨rfl, hg⟩ := O.vol _ _ h0
    refine ⟨e, ?_⟩
    rcases hd with hd | ⟨y, hd⟩
    · by_cases h3 : .recd (.commit e g) ∈ t.conf x
      · exact .inl h3
      · rcases h1.lost hd h3 with ⟨μ, y, rfl, e'⟩ | ⟨l', D, N', rfl, hf, hD⟩
        · exact absurd e' (by simp)
        · exfalso
          cases h1 with
          | loc _ hf' =>
            simp only [mem_upd] at hi h3
            cases hf' <;> simp [clears] at hi h3
            case closeVoter => grind
            case closeRecipient h4 h5 => grind [wf.guards_voters g hg]
            all_goals grind
    · by_cases h3 : .send (.commit e g) x ∈ t.conf y
      · exact .inr ⟨y, h3⟩
      · rcases h1.lost hd h3 with ⟨μ, z, rfl, e'⟩ | ⟨l', D, N', rfl, hf, hD⟩
        · simp only [PAtom.send.injEq] at e'
          obtain ⟨rfl, rfl⟩ := e'
          cases h1 with
          | communicate hxy => left; simp only [mem_comm hxy]; simp
        · exact absurd hD (send_not_removed hf _ _)

/-- "Each other transition of the round keeps the value" of the local states. -/
theorem Path.sigma_conf {G : Set A} (wf : S.WF) (hΔ : S.HasDeliveries Δ) (P : Path S G s L t)
    (h : PReach S s) (ht : Seg.takes L = []) : (sigma S t).conf = (sigma S s).conf := by
  induction P with
  | nil => rfl
  | @cons s l t L s' h1 h2 P ih =>
    rw [takes_cons, List.append_eq_nil_iff] at ht
    rw [ih (.step h h1) ht.2]
    have hn : ∀ x r g, l ≠ .loc x (.commit r g) := by
      rintro x r g rfl; simp [PLabel.takes] at ht
    rcases ((h.good wf hΔ).step wf hΔ h1).2.1 hn with e | ⟨l', h3, h4⟩
    · rw [e]
    · cases h3 with
      | willing => exact h2.2.elim
      | create => exact h2.elim
      | commit => exact absurd rfl (hn _ _ _)
      | withdraw => exact h2.2.elim
      | close => generalize sigma S s = a at *; generalize sigma S t = b at *; cases h4; rfl

theorem sigma_quiet {c : PConf Ag Atom Vol A} (nd : NoDue c) (x : Ag) : sigmaConf S c x = (c x).app := by
  ext a; simp [sigmaConf, nd x]

/-! ## The round -/

/-- What a round of `g` by `p` from `s` to `t`, with the transitions `L`, has done. -/
structure Did (S : Sys Ag Atom Vol A) (g : A) (p : Ag) (s : PState Ag Atom Vol A) (L : Seg Ag Atom Vol A)
    (t : PState Ag Atom Vol A) : Prop where
  path : Path S {g} s L t
  still : Still S {g} t
  reach : PReach S t
  wills : t.wills = ∅
  only : Only S g p t.conf
  due : NoDue t.conf
  takes : (Seg.takes L = [] ∧ (∀ x, (t.conf x).app = (s.conf x).app) ∧
      ∀ x i, .willing i ∈ t.conf x → .willing i ∈ s.conf x) ∨
    Seg.takes L = [g] ∧ (∀ x i, .willing i ∉ t.conf x) ∧ ∃ a b e, PReach S a ∧ NoDue a.conf ∧
      (∀ x, (a.conf x).app = (s.conf x).app) ∧ PStep S a (.loc p (.commit e g)) b ∧
      ∀ x, (t.conf x).app = S.produce (fun x => (s.conf x).app) g x

theorem round [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (h : PReach S s) (hw : s.wills = ∅) (O : Only S g p s.conf)
    (nd : NoDue s.conf) : ∃ L t, Did S g p s L t := by
  obtain ⟨L, t, P, hs⟩ := exhaust wf h hw {g}
  have h1 := P.reach h
  have h2 := P.wills hw
  have h3 := hs.no_due wf M h1 h2 hΔ hh
  refine ⟨L, t, P, hs, h1, h2, P.only wf h O, h3, ?_⟩
  rcases P.split wf h O with h4 | ⟨h4, L₁, e, a, b, L₂, P₁, k1, k2, P₂, k3, -⟩
  · obtain ⟨h5, h6, -⟩ := P.same h4 nd
    exact .inl ⟨h4, h5, fun x i => (h6 x i).1⟩
  · obtain ⟨h5, h6, h7⟩ := P₁.same k1 nd
    have ha := P₁.reach h
    have Oa := P₁.only wf h O
    have hb : PReach S b := .step ha k2
    have Ob : Only S g p b.conf := Oa.step wf ha (l := .loc p (.commit e g)) ⟨fun _ h => h, trivial⟩ k2
    have hW := P₂.closed wf hb Ob k3 (by
      intro x i hi
      obtain ⟨rfl, hg⟩ := Ob.vol _ _ hi
      have hxp := wf.voters_parts g (wf.guards_voters g hg)
      cases k2 with
      | loc _ hf =>
        cases hf with
        | commit =>
          simp only [mem_upd] at hi
          have hne : x ≠ p := by
            rintro rfl
            simp [hg] at hi
          simp only [Due, mem_upd]
          exact ⟨_, .inr ⟨p, .inl ⟨rfl, .inr (.inr ⟨x, hxp, hne, rfl⟩)⟩⟩⟩)
    refine .inr ⟨h4, fun x i hi => ?_, a, b, e, ha, h7, h5, k2, fun x => ?_⟩
    · obtain ⟨e, hd⟩ := hW x i hi; exact h3 _ _ _ hd
    · have e1 := P₂.sigma_conf wf hΔ hb k3
      have e2 := (((ha.good wf hΔ).step wf hΔ k2).2.2 _ _ _ rfl).2.2
      have e3 : (sigma S b).conf = S.produce (sigma S a).conf g := by
        rw [e2]
      have e4 : (sigma S a).conf = fun x => (s.conf x).app := by
        funext x; rw [← h5 x]; exact sigma_quiet h7 x
      have e5 : (t.conf x).app = (sigma S t).conf x := (sigma_quiet h3 x).symm
      rw [e5, e1, e3, e4]

/-- "In both cases the attempt runs to the last voter, and each voter votes yes": a round takes the act `g` if `p` has a
request of `g` and each voter of `g` is ready.  This is by Proposition (Liveness). -/
theorem Did.commits [Finite Ag] (wf : S.WF) (M : Names S) (hΔ : S.HasDeliveries Δ)
    (hh : ∀ g x s, S.cond g x s → S.condHead g x s) (ha : Acts S) (D : Did S g p s L t)
    (h : PReach S s) (hp : IsProposer S g p) (nd : NoDue s.conf) (hq : ∃ k a, .asked k a g ∈ s.conf p)
    (hr : ∀ v ∈ S.voters g, S.cond g v (s.conf v).app ∧ (v ∈ S.guards g → .willing (S.vol g) ∈ s.conf v)) : Seg.takes L = [g] := by
  refine ((D.takes.imp And.left And.left).resolve_left fun h0 => ?_)
  obtain ⟨r, n₀, n₁, h01, e0, e1, -, hl, hr'⟩ := D.path.run h
  have LL : Live S M Δ r ∅ := ⟨wf, hΔ, hh, D.still.near D.wills e1 hl⟩
  have none_ : ∀ i ≥ n₀, ∃ L₁ L₂, Path S {g} s L₁ (r.state i) ∧ Seg.takes L₁ = [] ∧ Seg.takes L₂ = [] ∧
      Path S {g} (r.state i) L₂ t ∧ ∀ l, r.label i = some l → ∃ t' L₃, L₂ = (l, t') :: L₃ := by
    intro i hi
    obtain ⟨L₁, L₂, rfl, k1, k2, k3⟩ := hr' i hi
    rw [Seg.takes, List.flatMap_append, List.append_eq_nil_iff] at h0
    exact ⟨L₁, L₂, k1, h0.1, h0.2, k2, k3⟩
  have hin : ∀ i ≥ n₀, ∀ l, r.label i = some l → l.In S {g} (r.state i).conf ∧ l.takes = [] := by
    intro i hi l hli
    obtain ⟨L₁, L₂, k1, k2, k3, k4, k5⟩ := none_ i hi
    obtain ⟨t', L₃, rfl⟩ := k5 l hli
    rw [takes_cons, List.append_eq_nil_iff] at k3
    cases k4 with
    | cons _ k6 _ => exact ⟨k6, k3.1⟩
  have U : Undone r ∅ g n₀ := by
    refine ⟨fun i hi v hv => ?_, fun i hi l hli => (hin i hi l hli).1.keeps g, fun i hi x e hli => ?_, fun _ _ h => h,
      not_holds_empty g⟩
    · obtain ⟨L₁, L₂, k1, k2, -⟩ := none_ i hi
      obtain ⟨h5, h6, -⟩ := k1.same k2 nd
      obtain ⟨h7, h8⟩ := hr v hv
      refine ⟨by rw [PRun.at, h5]; exact h7, fun hvg => .inl ((h6 _ _).2 (h8 hvg))⟩
    · have := (hin i hi _ hli).2
      simp [PLabel.takes] at this
  obtain ⟨k, a, hq⟩ := hq
  have hqt := U.asked_stays LL le_rfl h01 (p := p) (k := k) (a := a) (by rw [PRun.at, e0]; exact hq)
  rw [PRun.at, e1] at hqt
  obtain ⟨H, I, -, R⟩ := D.reach.facts wf
  refine U.contra LL (fun κ N h1 h1' h2 h3 => ?_) ha
  exfalso
  have h4 := h2 (max n₁ N) (le_max_right _ _)
  rw [(r.stopped hl _ (le_max_left _ _)).2, e1] at h4
  rcases D.still.enabled D.wills h4 with ⟨x, g', rfl⟩ | ⟨x, e, g', rfl, h5, -⟩
  · have e5 := h1 g' rfl
    obtain ⟨l, t', c1, c3, -⟩ := h4
    unfold InCls at c1
    cases c3 with
    | @loc _ _ y l _ _ _ hf _ =>
      cases l <;> simp [PLabel.cls, Rule.cls] at c1
      case ask =>
        obtain ⟨-, e6⟩ := c1
        rw [e6, e5] at hf
        cases hf with
        | ask h6 _ _ h7 h8 =>
          by_cases hyp : y = p
          · subst hyp; exact h7 _ _ hqt
          · have hy : y ∈ S.guards g := by
              rcases h6 with h6 | ⟨h6, rfl⟩
              · exact h6.1
              · exact absurd (hp.resolve_left (by rw [h6]; simp)).2.symm hyp
            rcases R.asked_req _ _ _ _ _ hqt hy hyp with h9 | ⟨-, h9, -⟩
            · exact h8 _ _ h9
            · exact D.still.no_send wf M D.reach D.wills _ _ _ h9
      all_goals split at c1 <;> simp at c1
    | _ => simp [PLabel.cls] at c1
  · exact h5 (h1' _ _ g' rfl)

end Grassroots.IVMAT
