/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): how a round of an act
starts, for the proof of Proposition (Completeness).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Rounds

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {s t u : PState Ag Atom Vol A}
  {L L' : Seg Ag Atom Vol A} {Δ : Ag → Set Atom} {g : A} {p : Ag}

/-- What the Calculus, the paragraph The agents that a proposer records and W7 have of the acts, as the proof uses them.
Difference: representation.  Decision 127. -/
structure Firsts (S : Sys Ag Atom Vol A) : Prop where
  /-- "By W7 each implication `C` of `𝒢` has a proposer", and one of two holds of each other agent `z`: "the conditions on
  `y` name `z`; or `z` is a guard of `C` and …, so `y` and `z` meet".  "If `C` creates an agent, then `y` is also the
  guard whose Willing creates it." -/
  first : ∀ g, S.guards g ≠ ∅ → ∃ y ∈ S.guards g, y ∈ S.initiators g ∧
    (S.created g ≠ ∅ → y = S.starter g) ∧ ∀ z ∈ S.unnamed g y, z ≠ y ∧ z ∈ S.guards g ∧
      ∀ s, S.Reach s → S.cond g y (s.conf y) → S.cond g z (s.conf z) → S.person y ∧ S.person z
  /-- `B°_x` has primitive atoms of `B_x`. -/
  other : ∀ g x s, S.cond g x s → S.condOther g x s
  /-- R3: an agent that an act creates is not a person, and has undertaken no contract. -/
  created : ∀ g z s, z ∈ S.created g → S.cond g z s → ¬ S.person z ∧ ∀ a ∈ s, ¬ S.undertaking a
  /-- An act that creates an agent has a guard, which starts it. -/
  guarded : ∀ g, S.guards g = ∅ → S.created g = ∅
  creates : ∀ g z, z ∈ S.created g → ∀ s, ∃ a ∈ S.add g z s, S.undertaking a
  /-- R2 and R4: "Each participant of `g` that `g` does not create has undertaken a contract of `𝒢` in `c′`, …, or
  guards `g`." -/
  part : ∀ g x s, x ∈ S.parts g → S.cond g x s →
    x ∈ S.created g ∨ x ∈ S.guards g ∨ ∃ a ∈ s, S.undertaking a

/-- The hypotheses of the round of `g` on the state of `𝒢` before it: "Let each guard of `g` be a person, or operated
with a local state that is not empty", and an agent that is not a person and has a local state that is not empty has
undertaken a contract. -/
structure Willed (S : Sys Ag Atom Vol A) (c : Ag → Set Atom) (g : A) : Prop where
  guards : ∀ y ∈ S.guards g, S.person y ∨ S.operated y ∧ (c y).Nonempty
  undertook : ∀ x, ¬ S.person x → (c x).Nonempty → ∃ a ∈ c x, S.undertaking a
  reach : ∃ w, S.Reach ⟨c, w⟩

/-- No agent has a request of `g`, or has received or sent one. -/
structure Fresh (g : A) (c : PConf Ag Atom Vol A) : Prop where
  free : Free g c
  recd : ∀ x q k, .recd (.req q k g) ∉ c x
  send : ∀ x q k y, .send (.req q k g) y ∉ c x

theorem Fresh.step (F : Fresh g s.conf) {l : PLabel Ag Vol A} (hl : ∀ x h, l ≠ .loc x (.ask h)) (hs : PStep S s l t) :
    Fresh g t.conf := by
  refine ⟨F.free.step hl hs, fun x q k h1 => ?_, fun x q k y h1 => ?_⟩
  · rcases hs.gained (F.recd x q k) h1 id with ⟨μ, w, -, e', h2⟩ | ⟨l', D, N', rfl, hf, hN⟩
    · simp only [PAtom.recd.injEq] at e'; subst e'
      exact F.send _ _ _ _ h2
    · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
      all_goals exact hl _ _ rfl
  · rcases hs.gained (F.send x q k y) h1 id with ⟨μ, w, -, e', -⟩ | ⟨l', D, N', rfl, hf, hN⟩
    · exact absurd e' (by simp)
    · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
      all_goals exact hl _ _ rfl

/-- From `s` to `t` the round of `g` by `p` starts: no act is taken, and no atom but a message to send and a count is
removed. -/
structure Pre (S : Sys Ag Atom Vol A) (g : A) (p : Ag) (s : PState Ag Atom Vol A) (L : Seg Ag Atom Vol A)
    (t : PState Ag Atom Vol A) : Prop where
  exec : Exec S s L t
  takes : Seg.takes L = []
  reach : PReach S t
  wills : t.wills = ∅
  only : Only S g p t.conf
  due : NoDue t.conf
  app : ∀ x, (t.conf x).app = (s.conf x).app
  keep : ∀ x b, (∀ μ y, b ≠ .send μ y) → (∀ k, b ≠ .count k) → b ∈ s.conf x → b ∈ t.conf x
  join : ∀ x, .joined ∈ t.conf x → .joined ∈ s.conf x ∨ x ∈ S.created g

theorem Pre.refl (h : PReach S s) (hw : s.wills = ∅) (O : Only S g p s.conf) (nd : NoDue s.conf) : Pre S g p s [] s :=
  ⟨rfl, rfl, h, hw, O, nd, fun _ => rfl, fun _ _ _ _ h => h, fun _ h => .inl h⟩

theorem Pre.trans (P : Pre S g p s L t) (P' : Pre S g p t L' u) : Pre S g p s (L ++ L') u :=
  ⟨P.exec.append P'.exec, by rw [Seg.takes, List.flatMap_append]; exact congrArg₂ (· ++ ·) P.takes P'.takes, P'.reach, P'.wills, P'.only,
    P'.due, fun x => (P'.app x).trans (P.app x), fun x b h1 h2 h => P'.keep x b h1 h2 (P.keep x b h1 h2 h),
    fun x h => (P'.join x h).elim (P.join x) .inr⟩

/-- One transition by Act, after those by Will that it needs. -/
theorem Pre.of {c c' : PConf Ag Atom Vol A} {w : Set (Ag × PVol Ag Vol A)} {l : PLabel Ag Vol A} (wf : S.WF)
    (h : PReach S ⟨c, ∅⟩) (O : Only S g p c) (nd : NoDue c) (E : Exec S ⟨c, ∅⟩ L ⟨c, w⟩) (hL : Seg.takes L = [])
    {w' : Set (Ag × PVol Ag Vol A)} (hs : PStep S ⟨c, w⟩ l ⟨c', w'⟩) (hw : w' = ∅) (hl : l.Of S g p c)
    (ht : l.takes = []) (hk : ∀ g, ¬ GivesUp S c g l := by exact fun _ => id)
    (happ : ∀ x a, .app a ∈ c' x ↔ .app a ∈ c x := by simp)
    (keep : ∀ x b, (∀ μ y, b ≠ .send μ y) → (∀ k, b ≠ .count k) → b ∈ c x → b ∈ c' x)
    (join : ∀ x, .joined ∈ c' x → .joined ∈ c x ∨ x ∈ S.created g) :
    Pre S g p ⟨c, ∅⟩ (L ++ [(l, ⟨c', ∅⟩)]) ⟨c', ∅⟩ := by
  subst hw
  have h1 := E.reach h
  exact ⟨E.append ⟨⟨hs, hk⟩, rfl⟩, by
    rw [Seg.takes, List.flatMap_append]; exact congrArg₂ (· ++ ·) hL (by simpa using ht), .step h1 hs, rfl, Only.step wf h1 O hl hs,
    fun x e h hd => nd x e h (due_gained hs ht hd), fun x => Set.ext fun a => happ x a, keep, join⟩

theorem will_exec {c : PConf Ag Atom Vol A} {w : Set (Ag × PVol Ag Vol A)} {x : Ag} {v : PVol Ag Vol A} (hv : v.Of S x)
    (hx : S.person x ∨ S.operated x ∧ (c x).Nonempty) (hw : (x, v) ∉ w) :
    Exec S ⟨c, w⟩ [(.will x v, ⟨c, insert (x, v) w⟩)] ⟨c, insert (x, v) w⟩ :=
  ⟨⟨.will hv hx hw, fun _ => id⟩, rfl⟩

/-- "The agent `p` meets each guard `z` of `g` with `met(z)` in `B°_p`". -/
theorem meets [Finite Ag] (wf : S.WF) (h : PReach S s) (hw : s.wills = ∅) (O : Only S g p s.conf) (nd : NoDue s.conf)
    (F : Fresh g s.conf) (hj : .joined ∈ s.conf p) (Y : Set Ag)
    (hY : ∀ z ∈ Y, z ≠ p ∧ S.person p ∧ S.person z ∧ .joined ∈ s.conf z) :
    ∃ L t, Pre S g p s L t ∧ Fresh g t.conf ∧ (∀ z ∈ Y, .met z ∈ t.conf p) ∧ ∀ x ≠ p, t.conf x = s.conf x := by
  induction Y, Set.toFinite Y using Set.Finite.induction_on with
  | empty => exact ⟨[], s, .refl h hw O nd, F, by simp, fun _ _ => rfl⟩
  | @insert z Y _ _ ih =>
    obtain ⟨L, t, P, F', h1, h2⟩ := ih fun z hz => hY z (.inr hz)
    obtain ⟨h3, h4, h5, h6⟩ := hY z (.inl rfl)
    have h7 := P.keep p _ (by simp) (by simp) hj
    have h8 := P.keep z _ (by simp) (by simp) h6
    have P1 := P
    obtain ⟨c, w⟩ := t
    obtain rfl : w = ∅ := P.wills
    have E := (will_exec (S := S) (c := c) (w := ∅) (x := p) (v := .meet p z) (.meet h3.symm) (.inl h4) id).append
      (will_exec (S := S) (x := z) (v := .meet p z) (.met h3) (.inl h5)
        (by rintro (h | h); exacts [h3 (congrArg Prod.fst h), h]))
    have s3 := PStep.meet (S := S) (c := c) (w := insert (z, .meet p z) (insert (p, .meet p z) ∅))
      h4 h5 h3.symm h7 h8 (.inr (.inl rfl)) (.inl rfl)
    have P' := Pre.of (g := g) (p := p) wf P1.reach P1.only P1.due E rfl s3
      (by ext v; simp; rintro (rfl | rfl) <;> rfl) trivial rfl
      (happ := fun x a => by simp only [Function.update_apply]; split <;> simp_all)
      (keep := fun x b _ _ hb => by simp only [Function.update_apply]; split <;> simp_all)
      (join := fun x hb => .inl (by simp only [Function.update_apply] at hb; split at hb <;> simp_all))
    have F1 : Fresh g c := F'
    have F2 := Fresh.step (s := ⟨c, _⟩) F1 (l := .meet p z) (by simp) s3
    refine ⟨_, _, P.trans P', F2, ?_, fun x hx => ?_⟩
    · rintro z' (rfl | hz')
      · simp
      · simp [h1 z' hz']
    · simp only [Function.update_apply, hx, ite_false]; exact h2 x hx

/-- "So `p` wills the volition of Willing, and Willing is taken." -/
theorem wills_by {c : PConf Ag Atom Vol A} (wf : S.WF) (h : PReach S ⟨c, ∅⟩) (O : Only S g p c) (nd : NoDue c) {x : Ag}
    (hx : x ∈ S.guards g) (hj : .joined ∈ c x) (ho : S.person x ∨ S.operated x)
    (hf : Fires S x (c x) (.willing (S.vol g)) ∅ {.willing (S.vol g)}) :
    ∃ L c', Pre S g p ⟨c, ∅⟩ L ⟨c', ∅⟩ ∧ .willing (S.vol g) ∈ c' x ∧ (Fresh g c → Fresh g c') := by
  have s1 := PStep.loc (S := S) (w := insert (x, .willing x (S.vol g)) ∅) hj hf (by
    intro v hv; simp only [Rule.vol, Option.some.injEq] at hv; subst hv; exact .inl rfl)
  refine ⟨_, Function.update c x (c x \ ∅ ∪ {.willing (S.vol g)}), Pre.of (g := g) (p := p) wf h O nd
    (will_exec (.willing hx) (ho.imp id fun h => ⟨h, _, hj⟩) id) rfl s1 ?_ (l := .loc x (.willing _)) (by exact ⟨rfl, hx⟩) rfl (happ := ?_) (keep := ?_) (join := ?_), by simp,
    fun F => Fresh.step (s := ⟨c, _⟩) F (l := .loc x (.willing _)) (by simp) s1⟩
  · ext z; simp [Rule.vol]; rintro rfl; rfl
  · intro x a; simp [mem_upd]; grind
  · intro x b _ _ hb; simp [mem_upd]; grind
  · intro x hb; simp [mem_upd] at hb; grind

theorem no_req (wf : S.WF) (O : Only S g p s.conf) (hg : S.guards g ≠ ∅) {x : Ag}
    (hx : ∀ k a, .asked k a g ∉ s.conf x) : NoReq S (S.vol g) (s.conf x) := by
  intro k a h h1 h2
  by_cases e : h = g
  · subst e; exact hx _ _ h1
  · exact hg (wf.vol_guards h g h2 (O.idle h e _ _ _ h1).1)

/-- What holds of the state from which the round of `g` by `p` runs. -/
structure Started (S : Sys Ag Atom Vol A) (g : A) (p : Ag) (s : PState Ag Atom Vol A) (L : Seg Ag Atom Vol A)
    (t : PState Ag Atom Vol A) : Prop where
  pre : Pre S g p s L t
  proposer : IsProposer S g p
  asked : ∃ k a, .asked k a g ∈ t.conf p
  willing : ∀ v ∈ S.guards g, .willing (S.vol g) ∈ t.conf v

/-- A proposer that is ready asks. -/
theorem asks {c : PConf Ag Atom Vol A} (wf : S.WF) (h : PReach S ⟨c, ∅⟩) (O : Only S g p c) (nd : NoDue c)
    (hg : S.firstTerm g) (hp : IsProposer S g p) (hj : .joined ∈ c p) (hr : IsReady S g p (c p))
    (F : ∀ k a, .asked k a g ∉ c p) (hn : ∀ q k, .recd (.req q k g) ∉ c p) :
    ∃ t, PStep S ⟨c, ∅⟩ (.loc p (.ask g)) t ∧ Pre S g p ⟨c, ∅⟩ [(.loc p (.ask g), t)] t ∧
      ∃ k a, .asked k a g ∈ t.conf p := by
  obtain ⟨k, hk⟩ : ∃ k, .count k ∈ c p ∨ k = 0 ∧ ∀ k', .count k' ∉ c p := by
    by_cases h : ∃ k, .count k ∈ c p
    · obtain ⟨k, h⟩ := h; exact ⟨k, .inl h⟩
    · exact ⟨0, .inr ⟨rfl, fun k' h' => h ⟨k', h'⟩⟩⟩
  have s1 := PStep.loc (S := S) (w := ∅) hj (.ask hp hg hk hr F hn) (by simp [Rule.vol])
  have e : ({z ∈ (∅ : Set (Ag × PVol Ag Vol A)) | some z.2 ≠ (Rule.ask g : Rule Ag Vol A).vol p} : Set _) = ∅ := by
    ext; simp
  rw [e] at s1
  refine ⟨_, s1, Pre.of (g := g) (p := p) (L := []) wf h O nd rfl rfl s1 rfl ⟨rfl, rfl⟩ rfl (happ := ?_) (keep := ?_) (join := ?_), k + 1, 0,
    by simp [mem_upd]⟩
  · intro x a; simp [mem_upd, toGuards]; grind
  · intro x b _ h2 hb; simp [mem_upd]; grind
  · intro x hb; simp [mem_upd, toGuards] at hb; grind

/-- "Each of them has the request in its record, wills the volition of Willing, and takes Willing by its second
implication." -/
theorem others_will [Finite Ag] (wf : S.WF) (M : Names S) (h : PReach S s) (hw : s.wills = ∅) (O : Only S g p s.conf)
    (nd : NoDue s.conf) (ha : ∃ k a, .asked k a g ∈ s.conf p) (hp : .willing (S.vol g) ∈ s.conf p) (Y : Set Ag)
    (hY : ∀ z ∈ Y, z ≠ p ∧ z ∈ S.guards g ∧ .joined ∈ s.conf z ∧ (S.person z ∨ S.operated z) ∧
      (S.person z ∨ ∃ a, S.undertaking a ∧ a ∈ (s.conf z).app)) :
    ∃ L t, Pre S g p s L t ∧ ∀ z ∈ Y, .willing (S.vol g) ∈ t.conf z := by
  obtain ⟨k, a, ha⟩ := ha
  induction Y, Set.toFinite Y using Set.Finite.induction_on with
  | empty => exact ⟨[], s, .refl h hw O nd, by simp⟩
  | @insert z Y _ _ ih =>
    obtain ⟨L, t, P, h1⟩ := ih fun z hz => hY z (.inr hz)
    obtain ⟨h3, h4, h5, h6, h7⟩ := hY z (.inl rfl)
    have hzj := P.keep z _ (by simp) (by simp) h5
    have hat := P.keep p _ (by simp) (by simp) ha
    have hpj := (P.reach.joined wf M _ _ hat).1
    obtain ⟨H, I, -, R⟩ := P.reach.facts wf
    -- the request arrives
    obtain ⟨L₁, t₁, P₁, h8⟩ : ∃ L₁ t₁, Pre S g p t L₁ t₁ ∧ .recd (.req p k g) ∈ t₁.conf z := by
      rcases R.asked_req _ _ _ _ _ hat h4 h3 with h8 | ⟨-, h8, -⟩
      · exact ⟨[], t, .refl P.reach P.wills P.only P.due, h8⟩
      · have P1 := P
        obtain ⟨c, w⟩ := t
        obtain rfl : w = ∅ := P.wills
        refine ⟨_, _, Pre.of (g := g) (p := p) (L := []) wf P1.reach P1.only P1.due rfl rfl
          (.communicate h3.symm hpj hzj h8) rfl trivial rfl (happ := ?_) (keep := ?_) (join := ?_), by simp⟩
        · intro x a; simp [mem_comm h3.symm]; grind
        · intro x b h9 _ hb; rw [mem_comm h3.symm]; simp [h9]; grind
        · intro x hb; rw [mem_comm h3.symm] at hb; simp at hb; grind
    have P2 := P.trans P₁
    have hpr : Present S z (t₁.conf z) := h7.imp id fun ⟨a, h9, h10⟩ => ⟨a, h9, by
      have := P2.app z; rw [← this] at h10; exact h10⟩
    have hnr := no_req wf P₁.only (fun e => by rw [e] at h4; exact h4) (x := z)
      fun k a h9 => h3 (P₁.only.one _ _ _ h9)
    have hzj' := P₁.keep z _ (by simp) (by simp) hzj
    have P3 := P₁
    obtain ⟨c, w⟩ := t₁
    obtain rfl : w = ∅ := P₁.wills
    obtain ⟨L₂, c', P₂, h9, -⟩ := wills_by wf P3.reach P3.only P3.due h4 hzj' h6 (.willingReq h4 h8 hpr hnr)
    refine ⟨_, _, P2.trans P₂, ?_⟩
    rintro z' (rfl | hz')
    · exact h9
    · exact P₂.keep _ _ (by simp) (by simp) (P₁.keep _ _ (by simp) (by simp) (h1 z' hz'))

end Grassroots.IVMAT
