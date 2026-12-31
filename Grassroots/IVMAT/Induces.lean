/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 9 (The Compilation is
Correct): Theorem (Compilation), item 1.
Source: EShapiro2/IVMAT, commit 48e5add, sections/compilation-correct.tex.
-/
import Grassroots.IVMAT.Compiled

set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A}

/-- No local rule changes an atom of the undertaking, of a meeting or of a start. -/
theorem Fires.keeps {x : Ag} {s D N : PLoc Ag Atom Vol A} {l : Rule Ag Vol A}
    (h : Fires S x s l D N) : .joined ∉ D ∧ .joined ∉ N ∧ (∀ y, .met y ∉ D ∧ .met y ∉ N) ∧
      (∀ y, .started y ∉ D ∧ .started y ∉ N) ∧ (∀ y, .maker y ∉ D ∧ .maker y ∉ N) ∧
      ∀ μ y, .send μ y ∉ D := by
  cases h <;> simp

/-- "Each literal of `send` of a local implication is in its head." -/
theorem Fires.congr {x : Ag} {s s' D N : PLoc Ag Atom Vol A} {l : Rule Ag Vol A}
    (h : Fires S x s l D N) (e : ∀ b, ¬ b.IsSend → (b ∈ s' ↔ b ∈ s)) : Fires S x s' l D N := by
  have e0 : ∀ a, PAtom.app a ∈ s ↔ PAtom.app a ∈ s' := fun a => (e (.app a) id).symm
  have e1 : ∀ μ, PAtom.recd μ ∈ s ↔ PAtom.recd μ ∈ s' := fun μ => (e (.recd μ) id).symm
  have e2 : ∀ r, PAtom.busy r ∈ s ↔ PAtom.busy r ∈ s' := fun r => (e (.busy r) id).symm
  have e3 : ∀ r, PAtom.voted r ∈ s ↔ PAtom.voted r ∈ s' := fun r => (e (.voted r) id).symm
  have e4 : ∀ k a g, PAtom.prop k a g ∈ s ↔ PAtom.prop k a g ∈ s' := fun k a g => (e (.prop k a g) id).symm
  have e5 : ∀ k, PAtom.count k ∈ s ↔ PAtom.count k ∈ s' := fun k => (e (.count k) id).symm
  have e6 : ∀ r g, PAtom.heard r g ∈ s ↔ PAtom.heard r g ∈ s' := fun r g => (e (.heard r g) id).symm
  have e7 : ∀ g r y, PAtom.refused g r y ∈ s ↔ PAtom.refused g r y ∈ s' := fun g r y => (e (.refused g r y) id).symm
  have e8 : ∀ g r y, PAtom.declined g r y ∈ s ↔ PAtom.declined g r y ∈ s' := fun g r y => (e (.declined g r y) id).symm
  have e9 : ∀ i, PAtom.willing i ∈ s ↔ PAtom.willing i ∈ s' := fun i => (e (.willing i) id).symm
  have e10 : ∀ i, PAtom.met i ∈ s ↔ PAtom.met i ∈ s' := fun i => (e (.met i) id).symm
  have e11 : ∀ i, PAtom.started i ∈ s ↔ PAtom.started i ∈ s' := fun i => (e (.started i) id).symm
  have e12 : ∀ r, PAtom.unchanged r ∈ s ↔ PAtom.unchanged r ∈ s' := fun r => (e (.unchanged r) id).symm
  have ea : s.app = s'.app := by ext a; exact e0 a
  clear e
  cases h <;> simp only [First, Free, Present, Knows, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, ea] at * <;>
    first
    | (apply Fires.willing <;> assumption)
    | (apply Fires.willingAtt <;> assumption)
    | (apply Fires.willingHeard <;> assumption)
    | (apply Fires.willingAgain <;> assumption)
    | (apply Fires.withdraw <;> assumption)
    | (apply Fires.propose <;> assumption)
    | (apply Fires.attempt <;> assumption)
    | (apply Fires.voteYes <;> assumption)
    | (apply Fires.voteNo <;> assumption)
    | (apply Fires.voteUnwilling <;> assumption)
    | (apply Fires.commit <;> assumption)
    | (apply Fires.abortNo <;> assumption)
    | (apply Fires.abortUnwilling <;> assumption)
    | (apply Fires.abortWithdrawal <;> assumption)
    | (apply Fires.abortWound <;> assumption)
    | (apply Fires.giveUp <;> assumption)
    | (apply Fires.dropGiveUp <;> assumption)
    | (apply Fires.closeVoter <;> assumption)
    | (apply Fires.closeRecipient <;> assumption)
    | (apply Fires.closeAbort <;> assumption)
    | (apply Fires.closeAbortFree <;> assumption)
    | (apply Fires.closeAbortVoted <;> assumption)
    | (apply Fires.wound <;> assumption)
    | (apply Fires.dropUnwilling <;> assumption)
    | (apply Fires.dropNo <;> assumption)
    | (apply Fires.retract <;> assumption)
    | (apply Fires.retracted <;> assumption)
    | (apply Fires.retractOwn <;> assumption)
    | (apply Fires.retractDecline <;> assumption)
    | (apply Fires.clear <;> assumption)
variable {P : Dispatch S} {c : CConf Ag Atom Vol A}

/-- "each transition of `r` keeps the value of `τ` or changes it by a transition of `𝒢^P` over
`P`": it is kept if there is no label. -/
def Moves (s : PState Ag Atom Vol A) (o : Option (PLabel Ag Vol A)) (s' : PState Ag Atom Vol A) :
    Prop := (o = none ∧ s' = s) ∨ ∃ l, o = some l ∧ PStep S s l s'

theorem tau_ext {c' : CConf Ag Atom Vol A} (h1 : ∀ x b, b ∈ tauConf c' x ↔ b ∈ tauConf c x)
    (h2 : ∀ x v, (x, v) ∈ tauWills P c' ↔ (x, v) ∈ tauWills P c) : tau P c' = tau P c := by
  unfold tau
  congr 1
  · funext x; ext b; exact h1 x b
  · ext ⟨x, v⟩; exact h2 x v

theorem PStep.upto {s s' s'' : PState Ag Atom Vol A} {l : PLabel Ag Vol A} (h : PStep S s l s')
    (e : s' = s'') : PStep S s l s'' := e ▸ h

/-- What the agent goal has in its state is in the local state that `τ` gives. -/
theorem st_tau {x : Ag} {b : PAtom Ag Atom Vol A} (h : b ∈ (c x).st) : b ∈ tauConf c x := .inl h

theorem not_starts (I : CInv S c) {x : Ag} (h : .joined ∈ (c x).st ∨ S.person x) (y : Ag) :
    ¬ Starts c y x := fun h' => h.elim (I.starts _ _ h').1 (I.starts _ _ h').2

/-- "A Reduce by which the agent goal of `x` reads an answer." -/
theorem follows_readAns (I : CInv S c) {x : Ag} {a : Ans Ag Vol A} (hp : (c x).pend = none) :
    Moves (S := S) (tau P c)
      (((P.take x (c x).st (c x).sent a).bind (Take.wills S x)).map (.will x))
      (tau P (Function.update c x { c x with pend := some (.ans a) })) := by
  have hc : ∀ y b, b ∈ tauConf (Function.update c x { c x with pend := some (.ans a) }) y ↔
      b ∈ tauConf c y := by
    intro y b
    simp only [tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq]
    grind
  have hw : ∀ y v, (y, v) ∈ tauWills P (Function.update c x { c x with pend := some (.ans a) }) ↔
      (y, v) ∈ tauWills P c ∨ y = x ∧ ∃ t, P.take x (c x).st (c x).sent a = some t ∧
        (t.vol S x = some v ∨ ∃ q, t = .hello q ∧ v = .meet x q ∧ .met q ∉ (c x).st) := by
    intro y v
    simp only [tauWills, Function.update_apply, Set.mem_ofPred_eq]
    grind
  cases ht : P.take x (c x).st (c x).sent a with
  | none => exact .inl ⟨rfl, tau_ext hc (by intro y v; rw [hw, ht]; simp)⟩
  | some t =>
    right
    have hm := P.may _ _ _ _ _ ht
    have key : ∀ v, t.wills S x = some v → (t.vol S x = some v ∨ ∃ q, t = .hello q ∧ v = .meet x q) → v.Of S x →
        (x, v) ∉ tauWills P c → (S.person x ∨ S.operated x ∧ .joined ∈ (c x).st) →
        ∃ l, ((some t).bind (Take.wills S x)).map (.will x) = some l ∧
          PStep S (tau P c) l (tau P (Function.update c x { c x with pend := some (.ans a) })) := by
      intro v h0 h1 h2 h3 h4
      refine ⟨.will x v, by simp [h0], ?_⟩
      have e : tau P (Function.update c x { c x with pend := some (.ans a) }) =
          ⟨tauConf c, insert (x, v) (tauWills P c)⟩ := by
        unfold tau
        congr 1
        · funext y; ext b; exact hc y b
        · ext ⟨y, w⟩
          rw [hw, ht]
          simp only [Set.mem_insert_iff, Prod.mk.injEq]
          constructor
          · rintro (h | ⟨rfl, t', h5, h6⟩)
            · exact .inr h
            · left
              cases h5
              refine ⟨rfl, ?_⟩
              rcases h1 with h1 | ⟨q, rfl, rfl⟩ <;> rcases h6 with h6 | ⟨q', h6, h7, -⟩ <;>
                simp_all [Take.vol]
          · rintro (⟨rfl, rfl⟩ | h)
            · refine .inr ⟨rfl, t, rfl, ?_⟩
              rcases h1 with h1 | ⟨q, rfl, rfl⟩
              · exact .inl h1
              · refine .inr ⟨q, rfl, rfl, fun h => ?_⟩
                have := (I.met _ _ h).1
                cases hm <;> contradiction
            · exact .inl h
      rw [e]
      exact .will h2 (h4.imp id fun h => ⟨h.1, ⟨_, st_tau h.2⟩⟩) h3
    have nw : ∀ v, (x, v) ∈ tauWills P c → (∃ q, v = .meet x q ∧ q ∈ (c x).sent) ∨
        ∃ q, v = .meet q x ∧ q ≠ x := by
      intro v h
      simp only [tauWills, Set.mem_ofPred_eq, hp] at h
      have := fun q => (I.sent x q)
      grind
    cases hm with
    | undertake h =>
      exact key (.join x) rfl (.inl rfl) .join (fun h => by simpa using nw _ h) (.inl h)
    | @request i D N h h1 h2 =>
      refine key (.willing x i) rfl (.inl rfl) ?_ (fun h => by simpa using nw _ h) (h.imp id (⟨·, h1⟩))
      cases h2 <;> exact .willing ‹_›
    | @yes r g D N h h1 _ h2 h3 =>
      exact key (.willing x _) rfl (.inl rfl) (.willing h2) (fun h => by simpa using nw _ h)
        (h.imp id (⟨·, h1⟩))
    | @cancel i D N h h1 h2 =>
      refine key (.withdraw x i) rfl (.inl rfl) ?_ (fun h => by simpa using nw _ h) (h.imp id (⟨·, h1⟩))
      cases h2; exact .withdraw ‹_›
    | @create g h h1 h2 h3 h4 =>
      exact key (.create x _ _) rfl (.inl rfl) (.create h2 h3 h4) (fun h => by simpa using nw _ h)
        (h.imp id (⟨·, h1⟩))
    | @meet q h h1 h2 h3 =>
      refine key (.meet x q) rfl (.inr ⟨q, rfl, rfl⟩) (.meet h2.symm) (fun h => ?_) (.inl h)
      have := nw _ h; simp at this; grind
    | @yesHello q h h1 h2 h3 =>
      refine key (.meet x q) rfl (.inr ⟨q, rfl, rfl⟩) (.meet h2.symm) (fun h => ?_) (.inl h)
      have := nw _ h; simp at this; grind

/-- "A Reduce by which the agent goal of `x` reads a message."  The message is not on the stream
after it, since the agent goal of `q` sent it once (`PReach.send_new`). -/
theorem follows_readMsg (wf : S.WF) (M : Names S) (I : CInv S c) (R : PReach S (tau P c)) {x q : Ag}
    {m : NMsg Ag A} {L₁ L₂ : List (NMsg Ag A × Ag)} (hp : (c x).pend = none)
    (ho : (c q).out = L₁ ++ (m, x) :: L₂) :
    Moves (S := S) (tau P c)
      (match (generalizing := false) m with | .proto μ => some (.communicate q μ x) | _ => none)
      (tau P (fun y => { c y with
        pend := if y = x then some (.msg q m) else (c y).pend
        out := if y = q then L₁ ++ L₂ else (c y).out })) := by
  have hqx : x ≠ q := I.out_ne q m x (by simp [ho])
  have hnd : (m, x) ∉ L₁ ++ L₂ := by
    have := I.nodup q
    rw [ho, List.nodup_middle, List.nodup_cons] at this
    exact this.1
  have hmem : ∀ y p, p ∈ (if y = q then L₁ ++ L₂ else (c y).out) ↔
      p ∈ (c y).out ∧ ¬ (y = q ∧ p = (m, x)) := by
    intro y p
    by_cases hy : y = q
    · subst hy
      simp only [ite_true, ho, true_and]
      constructor
      · intro h; exact ⟨by simp at h ⊢; tauto, fun h' => hnd (h' ▸ h)⟩
      · rintro ⟨h, h'⟩; simp at h ⊢; tauto
    · simp [hy]
  have hw : ∀ y v, (y, v) ∈ tauWills P (fun y => { c y with
        pend := if y = x then some (.msg q m) else (c y).pend
        out := if y = q then L₁ ++ L₂ else (c y).out }) ↔ (y, v) ∈ tauWills P c := by
    intro y v
    simp only [tauWills, Set.mem_ofPred_eq]
    grind
  have hin : (m, x) ∈ (c q).out := by simp [ho]
  cases m with
  | hello =>
    refine .inl ⟨rfl, tau_ext ?_ hw⟩
    intro y b
    simp only [tauConf, Starts, Set.mem_ofPred_eq, hmem]
    grind
  | started =>
    refine .inl ⟨rfl, tau_ext ?_ hw⟩
    intro y b
    simp only [tauConf, Starts, Set.mem_ofPred_eq, hmem]
    grind
  | proto μ =>
    right
    have h1 : .send μ x ∈ tauConf c q := .inr (.inl ⟨μ, x, rfl, hin⟩)
    have J := R.joined wf M q _ h1
    refine ⟨.communicate q μ x, rfl, ((PStep.communicate (S := S) (c := tauConf c) (w := tauWills P c)
      hqx.symm J.1 (J.2 x (.inr rfl)) h1).upto ?_)⟩
    refine PState.ext ?_ (by ext ⟨y, v⟩; exact (hw y v).symm)
    funext y; ext b
    refine (mem_comm hqx.symm).trans ?_
    simp only [tau, tauConf, Starts, Set.mem_ofPred_eq, hmem]
    have := I.no_send
    grind

/-- "Each other Reduce of a dispatch clause keeps the value." -/
theorem tau_idle {x : Ag} {a : AGoal Ag Atom Vol A} (h1 : a.st = (c x).st) (h2 : a.sent = (c x).sent)
    (h3 : a.out = (c x).out)
    (h4 : ∀ y m, a.pend = some (.msg y m) ↔ (c x).pend = some (.msg y m))
    (h5 : ∀ b, a.pend ≠ some (.ans b))
    (h6 : ∀ b, (c x).pend = some (.ans b) → P.take x (c x).st (c x).sent b = none) :
    tau P (Function.update c x a) = tau P c := by
  refine tau_ext ?_ ?_
  · intro y b
    simp only [tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq]
    grind
  · intro y v
    simp only [tauWills, Function.update_apply, Set.mem_ofPred_eq]
    grind

/-- "`x` has `rec(μ)`" from the reading of `μ`. -/
theorem tau_dispProto {x q : Ag} {μ : Msg Ag A} {R : Set (Att Ag × A)}
    (hp : (c x).pend = some (.msg q (.proto μ))) :
    tau P (Function.update c x { c x with
      pend := none, st := insert (.recd μ) (c x).st, refd := R }) = tau P c := by
  refine tau_ext ?_ ?_
  · intro y b
    simp only [tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq]
    grind
  · intro y v
    simp only [tauWills, Function.update_apply, Set.mem_ofPred_eq]
    grind

theorem tau_dispHello {x q : Ag} (hp : (c x).pend = some (.msg q .hello)) :
    tau P (Function.update c x { c x with pend := none, got := insert q (c x).got }) = tau P c := by
  refine tau_ext ?_ ?_
  · intro y b
    simp only [tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq]
    grind
  · intro y v
    simp only [tauWills, Function.update_apply, Set.mem_ofPred_eq]
    grind

/-- "a created agent has the atoms of the Willing that created it in its induced local state since
that Willing" -/
theorem tau_dispStarted (I : CInv S c) {x q : Ag} (hp : (c x).pend = some (.msg q .started)) :
    tau P (Function.update c x { c x with
      pend := none, st := (c x).st ∪ {b | b = .joined ∨ b = .maker q} }) = tau P c := by
  have h1 := I.starts_one
  have h2 := I.starts_once
  refine tau_ext ?_ ?_
  · intro y b
    simp only [tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq] at h1 h2 ⊢
    by_cases hy : y = x
    · subst hy; simp [hp]; grind
    · simp [hy]; grind
  · intro y v
    simp only [tauWills, Function.update_apply, Set.mem_ofPred_eq]
    grind

theorem vol_agent {x y : Ag} {t t' : Take Ag Atom Vol A} {v : PVol Ag Vol A}
    (h : t.vol S x = some v) (h' : t'.vol S y = some v) : x = y := by
  have f : ∀ {z} {t : Take Ag Atom Vol A}, t.vol S z = some v →
      v = .join z ∨ (∃ i, v = .willing z i) ∨ (∃ i, v = .withdraw z i) ∨ ∃ i Z, v = .create z i Z := by
    intro z t ht
    cases t with
    | join => simp [Take.vol] at ht; simp [← ht]
    | create => simp [Take.vol] at ht; simp [← ht]
    | hello => simp [Take.vol] at ht
    | loc l => cases l <;> simp [Take.vol, Rule.vol] at ht <;> simp [← ht]
  have := f h; have := f h'
  grind

theorem vol_meet {x y z : Ag} {t : Take Ag Atom Vol A} : t.vol S x ≠ some (.meet y z) := by
  cases t <;> simp [Take.vol]
  case loc l _ _ => cases l <;> simp [Rule.vol]

/-- "The pair of `x` leaves `W′`, the answer being dispatched.  No other pair of `W′` has the
volition of `g`." -/
theorem wills_taken {x : Ag} {a : Ans Ag Vol A} {t : Take Ag Atom Vol A} {v : PVol Ag Vol A}
    {a' : AGoal Ag Atom Vol A} (hp : (c x).pend = some (.ans a))
    (ht : P.take x (c x).st (c x).sent a = some t) (hv : t.vol S x = some v)
    (h1 : a'.pend = none) (h2 : a'.sent = (c x).sent) (h3 : ∀ y, .met y ∈ a'.st ↔ .met y ∈ (c x).st) :
    tauWills P (Function.update c x a') = {z ∈ tauWills P c | z.2 ≠ v} := by
  have k1 : ∀ y z, v ≠ .meet y z := fun y z h => vol_meet (h ▸ hv)
  have k2 : ∀ y (t' : Take Ag Atom Vol A), t'.vol S y = some v → y = x := fun y t' h => vol_agent h hv
  have k3 : ∀ q, t ≠ .hello q := by rintro q rfl; simp [Take.vol] at hv
  ext ⟨y, w⟩
  simp only [tauWills, Function.update_apply, Set.mem_ofPred_eq]
  by_cases hy : y = x
  · subst hy; simp only [ite_true, h1, h2, h3, hp]; grind
  · simp only [hy, ite_false]; grind

/-- "After the reduction the induced local states are those that the head of `g` produces from
`c′`." -/
theorem conf_make (I : CInv S c) {x : Ag} {D N : PLoc Ag Atom Vol A} {L : List (NMsg Ag A × Ag)}
    (hj : .joined ∈ (c x).st) (hp : ∀ q m, (c x).pend ≠ some (.msg q m))
    (hD : ∀ μ y, .send μ y ∉ D) (hL : Sends N L) :
    tauConf (Function.update c x ((c x).make D N L)) =
      Function.update (tauConf c) x ((tauConf c x \ D) ∪ N) := by
  have hns := not_starts I (.inl hj)
  have hL' := hL.mem
  funext y; ext b
  by_cases hy : y = x
  · subst hy
    simp only [Function.update_self]
    have hns' : ∀ z, ¬ Starts (Function.update c y ((c y).make D N L)) z y := by
      intro z h
      simp only [Starts, Function.update_apply] at h
      split at h
      · subst_vars
        simp only [AGoal.make, List.mem_append] at h
        have := hns z; simp only [Starts] at this
        grind
      · have := hns z; simp only [Starts] at this
        simp only [AGoal.make, ite_true] at h; grind
    simp only [tauConf, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, hns, hns', Function.update_self,
      hp, false_and, exists_false, or_false]
    simp only [AGoal.make, reduceCtorEq, false_and, exists_false, or_false, List.mem_append,
      Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    cases b with
    | send μ z =>
      have := I.no_send y μ z; have := hD μ z
      simp only [PAtom.IsSend, not_true_eq_false, and_false, or_false, PAtom.send.injEq]
      constructor
      · rintro (h | ⟨μ', z', ⟨rfl, rfl⟩, h | h⟩)
        · exact absurd h.1 ‹_›
        · exact .inl ⟨.inr ⟨_, _, ⟨rfl, rfl⟩, h⟩, ‹_›⟩
        · obtain ⟨μ'', h1, h2⟩ := (hL' _ _).1 h
          cases h1; exact .inr h2
      · rintro (⟨h | ⟨μ', z', ⟨rfl, rfl⟩, h⟩, -⟩ | h)
        · exact absurd h ‹_›
        · exact .inr ⟨_, _, ⟨rfl, rfl⟩, .inl h⟩
        · exact .inr ⟨_, _, ⟨rfl, rfl⟩, .inr ((hL' _ _).2 ⟨_, rfl, h⟩)⟩
    | _ => simp [PAtom.IsSend]
  · have e : ∀ z, Starts (Function.update c x ((c x).make D N L)) z y ↔ Starts c z y := by
      intro z
      simp only [Starts, Function.update_apply, hy, ite_false]
      split
      · subst_vars; simp only [AGoal.make, List.mem_append]; grind
      · rfl
    simp only [Function.update_apply, hy, ite_false, tauConf, e]

/-- An act of a local implication is ready in `c′` if it is ready at its agent in the agent state
(Lemma Ready, item 1). -/
theorem ready_at (I : CInv S c) {x : Ag} {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A}
    (hj : .joined ∈ (c x).st) (hp : ∀ q m, (c x).pend ≠ some (.msg q m))
    (hf : Fires S x (c x).st l D N) : Fires S x (tauConf c x) l D N := by
  have hns := not_starts I (.inl hj)
  refine hf.congr fun b hb => ?_
  simp only [tauConf, Set.mem_ofPred_eq, hns, hp, false_and, exists_false, or_false]
  constructor
  · rintro (h | ⟨μ, y, rfl, -⟩)
    · exact h
    · exact absurd trivial hb
  · exact .inl

/-- "A Reduce of a dispatch clause of `x` that takes an act `g` of a local implication", an own
act. -/
theorem step_own (I : CInv S c) {x : Ag} {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A}
    {L : List (NMsg Ag A × Ag)} (hp : (c x).pend = none) (hj : .joined ∈ (c x).st)
    (hv : l.vol x = none) (hf : Fires S x (c x).st l D N) (hL : Sends N L) :
    PStep S (tau P c) (.loc x l) (tau P (Function.update c x ((c x).make D N L))) := by
  have hp' : ∀ q m, (c x).pend ≠ some (.msg q m) := by simp [hp]
  refine (PStep.loc (S := S) (c := tauConf c) (w := tauWills P c) (st_tau hj)
    (ready_at I hj hp' hf) (by simp [hv])).upto ?_
  refine PState.ext (conf_make I hj hp' hf.keeps.2.2.2.2.2 hL).symm ?_
  have hm := hf.keeps.2.2.1
  ext ⟨y, v⟩
  simp only [tau, tauWills, hv, Function.update_apply, Set.mem_ofPred_eq, AGoal.make]
  by_cases hy : y = x
  · subst hy; simp [hp, PAtom.IsSend, hm]; grind
  · simp only [hy, ite_false]
    have : ∀ q, (.met y ∈ (if q = x then (⟨((c x).st \ D) ∪ {b ∈ N | ¬ b.IsSend}, (c x).sent,
        (c x).got, (c x).refd, (c x).found, none, (c x).out ++ L⟩ : AGoal Ag Atom Vol A) else c q).st) ↔
        .met y ∈ (c q).st := by
      intro q; split
      · subst_vars; simp [hm]
      · rfl
    simp [this]

theorem willing_quiet {x : Ag} {i : Vol} {s D N : PLoc Ag Atom Vol A}
    (h : Fires S x s (.willing i) D N) : ∀ μ y, .send μ y ∉ N := by
  cases h <;> simp

/-- The same, of a Willing that creates no agent and of a Withdraw. -/
theorem step_loc (I : CInv S c) {x : Ag} {a : Ans Ag Vol A} {l : Rule Ag Vol A}
    {D N : PLoc Ag Atom Vol A} (hp : (c x).pend = some (.ans a))
    (ht : P.take x (c x).st (c x).sent a = some (.loc l D N)) :
    PStep S (tau P c) (.loc x l) (tau P (Function.update c x ((c x).make D N []))) := by
  have hp' : ∀ q m, (c x).pend ≠ some (.msg q m) := by simp [hp]
  have key : .joined ∈ (c x).st ∧ Fires S x (c x).st l D N ∧ (∃ v, l.vol x = some v) ∧
      ∀ μ y, .send μ y ∉ N := by
    have := P.may _ _ _ _ _ ht
    cases this with
    | request _ h1 h2 => exact ⟨h1, h2, ⟨_, rfl⟩, by cases h2 <;> simp⟩
    | cancel _ h1 h2 => exact ⟨h1, h2, ⟨_, rfl⟩, by cases h2 <;> simp⟩
    | yes _ h1 _ _ h2 => exact ⟨h1, h2, ⟨_, rfl⟩, willing_quiet h2⟩
  obtain ⟨hj, hf, ⟨v, hv⟩, hN⟩ := key
  have hL : Sends N ([] : List (NMsg Ag A × Ag)) := ⟨List.nodup_nil, by simp [hN]⟩
  have hm := hf.keeps.2.2.1
  refine (PStep.loc (S := S) (c := tauConf c) (w := tauWills P c) (st_tau hj)
    (ready_at I hj hp' hf) ?_).upto ?_
  · intro v' h; exact .inl ⟨a, _, hp, ht, h⟩
  · refine PState.ext (conf_make I hj hp' hf.keeps.2.2.2.2.2 hL).symm ?_
    simp only [tau]
    rw [wills_taken (a' := (c x).make D N []) hp ht hv rfl rfl
      (by simp [AGoal.make, hm, PAtom.IsSend])]
    ext ⟨y, w⟩; simp [hv]

theorem step_join (I : CInv S c) {x : Ag} {a : Ans Ag Vol A} (hp : (c x).pend = some (.ans a))
    (ht : P.take x (c x).st (c x).sent a = some .join) :
    PStep S (tau P c) (.join x)
      (tau P (Function.update c x { c x with pend := none, st := insert .joined (c x).st })) := by
  have hx : S.person x := by cases P.may _ _ _ _ _ ht; assumption
  have hns := not_starts I (.inr hx)
  refine (PStep.join (S := S) (c := tauConf c) (w := tauWills P c) hx
    (.inl ⟨a, _, hp, ht, rfl⟩)).upto ?_
  refine PState.ext ?_ ?_
  · funext y; ext b
    simp only [Function.update_apply, tau, tauConf, Set.mem_ofPred_eq]
    by_cases hy : y = x
    · subst hy
      simp only [Starts] at hns
      simp [Starts, Function.update_apply, hp]
      grind
    · simp only [Starts, Function.update_apply, hy, ite_false, Set.mem_ofPred_eq]; grind
  · refine Eq.symm (wills_taken hp ht (v := .join x) rfl ?_ ?_ ?_)
    · rfl
    · rfl
    · simp

/-- "Let it be by a Willing that creates an agent `z`." -/
theorem step_create (I : CInv S c) {x : Ag} {a : Ans Ag Vol A} {g : A} {L : List (NMsg Ag A × Ag)}
    (hp : (c x).pend = some (.ans a)) (ht : P.take x (c x).st (c x).sent a = some (.create g))
    (hL : ∀ m y, (m, y) ∈ L ↔ m = .started ∧ y ∈ S.created g)
    (hnew : ∀ z ∈ S.created g, ¬ S.person z ∧ tauConf c z = ∅) :
    PStep S (tau P c) (.create g) (tau P (Function.update c x { c x with
        pend := none
        st := (c x).st ∪ {b | b = .willing (S.vol g) ∨ ∃ z ∈ S.created g, b = .started z}
        out := (c x).out ++ L })) := by
  have hm := P.may _ _ _ _ _ ht
  cases hm with
  | create _ hj h1 h2 h3 h4 h5 =>
  have hns := not_starts I (.inl hj)
  have hxc : x ∉ S.created g := fun h => by
    have := (hnew x h).2; exact (this ▸ st_tau hj : (.joined : PAtom Ag Atom Vol A) ∈ (∅ : Set _))
  have happ : (tauConf c x).app = (c x).st.app := by
    ext b; simp [PLoc.app, tauConf]
  refine (PStep.create (S := S) (c := tauConf c) (w := tauWills P c) h1 h2 h3
    ⟨by rw [happ]; exact h4.1, fun z hz => st_tau (h4.2 z hz)⟩
    (h5.imp id fun ⟨b, h, h'⟩ => ⟨b, h, st_tau h'⟩) (st_tau hj) hxc hnew
    (.inl ⟨_, _, hp, ht, rfl⟩)).upto ?_
  refine PState.ext ?_ ?_
  · funext y; ext b
    simp only [tau, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hy : y = x
    · subst hy
      simp only [tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq, ite_true,
        List.mem_append, hL, hxc, hp] at hns ⊢
      grind
    · have hz : ∀ b, b ∉ tauConf c y ∨ y ∉ S.created g := by
        intro b; by_cases h : y ∈ S.created g
        · left; rw [(hnew y h).2]; exact id
        · exact .inr h
      simp only [tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq, hy, ite_false,
        List.mem_append] at hz ⊢
      have : ∀ z, ((NMsg.started, y) ∈ (if z = x then (⟨(c x).st ∪ {b | b = .willing (S.vol g) ∨
          ∃ z ∈ S.created g, b = .started z}, (c x).sent, (c x).got, (c x).refd, (c x).found, none,
          (c x).out ++ L⟩ : AGoal Ag Atom Vol A) else c z).out) ↔
          (NMsg.started, y) ∈ (c z).out ∨ z = x ∧ y ∈ S.created g := by
        intro z; split
        · subst_vars; simp [hL]
        · simp_all
      simp only [this]
      grind
  · refine Eq.symm (wills_taken hp ht (v := .create x _ _) rfl ?_ ?_ ?_)
    · rfl
    · rfl
    · simp

/-- "A Reduce of a dispatch clause of `x` that sends an agent `q` of `P` a `hello`." -/
theorem step_hello (I : CInv S c) {x q : Ag} {a : Ans Ag Vol A} (hp : (c x).pend = some (.ans a))
    (ht : P.take x (c x).st (c x).sent a = some (.hello q)) :
    PStep S (tau P c) (.will x (.meet q x)) (tau P (Function.update c x { c x with
        pend := none, sent := insert q (c x).sent, out := (c x).out ++ [(.hello, q)] })) := by
  have hm : S.person x ∧ q ≠ x ∧ q ∉ (c x).sent := by
    cases P.may _ _ _ _ _ ht <;> exact ⟨‹_›, ‹_›, ‹_›⟩
  obtain ⟨h1, h2, h3⟩ := hm
  have h4 : .met x ∉ (c q).st := fun h => h3 (I.met _ _ h).2
  have h5 : .met q ∉ (c x).st := fun h => h3 (I.met _ _ h).1
  have h6 := fun t y z => vol_meet (S := S) (x := x) (y := y) (z := z) (t := t)
  refine (PStep.will (S := S) (c := tauConf c) (w := tauWills P c) (.met h2.symm) (.inl h1) ?_).upto ?_
  · simp only [tauWills, Set.mem_ofPred_eq]; grind
  · refine PState.ext ?_ ?_
    · funext y; ext b
      simp only [tau, tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq]
      by_cases hy : y = x
      · subst hy; simp [hp]; grind
      · simp only [hy, ite_false]; grind
    · ext ⟨y, w⟩
      simp only [tau, tauWills, Function.update_apply, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Prod.mk.injEq]
      by_cases hy : y = x
      · subst hy
        simp only [ite_true, hp, ht, true_and]
        have k : ∀ v, Take.vol S y (.hello q : Take Ag Atom Vol A) ≠ some v := by simp [Take.vol]
        grind
      · simp only [hy, ite_false]; grind

/-- "A Reduce of a dispatch clause of `x` that takes Meet". -/
theorem step_meet (I : CInv S c) {x q : Ag} (hp : (c x).pend = none) (h1 : q ∈ (c x).sent)
    (h2 : q ∈ (c x).got) (h3 : .met q ∉ (c x).st) :
    PStep S (tau P c) (.meet x q)
      (tau P (Function.update c x { c x with st := insert (.met q) (c x).st })) := by
  obtain ⟨p1, j1, n1⟩ := I.sent _ _ h1
  have h4 := I.got _ _ h2
  obtain ⟨p2, j2, n2⟩ := I.sent _ _ h4
  refine (PStep.meet (S := S) (c := tauConf c) (w := tauWills P c) p1 p2 n2 (st_tau j1) (st_tau j2)
    (.inr (.inl ⟨q, rfl, h3, .inl h1⟩)) (.inr (.inr ⟨x, rfl, h4, h3⟩))).upto ?_
  refine PState.ext ?_ ?_
  · funext y; ext b
    simp only [tau, tauConf, Starts, Function.update_apply, Set.mem_ofPred_eq]
    by_cases hy : y = x
    · subst hy; simp; grind
    · simp only [hy, ite_false, Set.mem_ofPred_eq]; grind
  · have h6 := fun t y y' z => vol_meet (S := S) (x := y') (y := y) (z := z) (t := t)
    ext ⟨y, w⟩
    simp only [tau, tauWills, Function.update_apply, Set.mem_ofPred_eq]
    by_cases hy : y = x
    · subst hy; simp [hp]; grind
    · simp only [hy, ite_false]
      have : ∀ z, (.met y ∈ (if z = x then { c x with st := insert (.met q) (c x).st } else c z).st) ↔
          (.met y ∈ (c z).st ∨ z = x ∧ y = q) := by
        intro z; split
        · subst_vars; simp; tauto
        · simp_all
      simp only [this]
      grind

/-! ## What the agent goals keep -/

theorem CInv.initial : CInv S (CConf.initial : CConf Ag Atom Vol A) := by
  constructor <;> simp [CConf.initial, Starts]

set_option maxHeartbeats 0 in
theorem CInv.step (wf : S.WF) (I : CInv S c) (R : PReach S (tau P c))
    {c' : CConf Ag Atom Vol A} {o : Option (PLabel Ag Vol A)} (hs : CStep P c o c')
    (hnew : ∀ x a g, (c x).pend = some (.ans a) → P.take x (c x).st (c x).sent a = some (.create g) →
      (c' x).pend = none → ∀ z ∈ S.created g, ¬ S.person z ∧ tauConf c z = ∅) : CInv S c' := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := id I
  cases hs with
  | quiet => exact I
  | readAns hp =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | readOwn hp =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | ownInput hp =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | drop _ hp =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | report hp =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | dispProto _ hp =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | dispHello hp =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | dispStarted hp =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | join hp ht =>
    have := P.may _ _ _ _ _ ht
    cases this
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | meet hp h1 h2 h3 =>
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | @hello x a q hp ht =>
    have hm : S.person x ∧ .joined ∈ (c x).st ∧ q ≠ x ∧ q ∉ (c x).sent := by
      cases P.may _ _ _ _ _ ht <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    have hn : (c x).out ++ [(NMsg.hello, q)] |>.Nodup := by
      rw [List.nodup_append]; refine ⟨i2 x, by simp, ?_⟩
      rintro p h1 p' h2 rfl; simp at h2; subst h2; exact hm.2.2.2 (i4 _ _ h1)
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | @readMsg x q m L₁ L₂ hp ho =>
    have hnd := i2 q
    rw [ho, List.nodup_middle, List.nodup_cons] at hnd
    have hmem : ∀ p, p ∈ (c q).out ↔ p = (m, x) ∨ p ∈ L₁ ++ L₂ := by
      intro p; rw [ho]; simp; tauto
    constructor <;> simp only [Starts] at * <;> grind
  | @create x a g L hp ht hL1 hL2 =>
    have hnew := hnew x a g hp ht (by simp)
    have hj : .joined ∈ (c x).st := by cases P.may _ _ _ _ _ ht; assumption
    have hxc : x ∉ S.created g := fun h => by
      have := (hnew x h).2; exact (this ▸ st_tau hj : (.joined : PAtom Ag Atom Vol A) ∈ (∅ : Set _))
    have k1 : ∀ z ∈ S.created g, .joined ∉ (c z).st := fun z hz h => by
      have := (hnew z hz).2; exact (this ▸ st_tau h : (.joined : PAtom Ag Atom Vol A) ∈ (∅ : Set _))
    have k2 : ∀ z ∈ S.created g, ∀ y, ¬ Starts c y z := fun z hz y h => by
      have := (hnew z hz).2
      exact (this ▸ (.inr (.inr (.inr ⟨y, h, .inl rfl⟩)) : (.joined : PAtom Ag Atom Vol A) ∈
        tauConf c z) : (.joined : PAtom Ag Atom Vol A) ∈ (∅ : Set _))
    have k3 := fun z hz => (hnew z hz).1
    have hn : ((c x).out ++ L).Nodup := by
      rw [List.nodup_append]; refine ⟨i2 x, hL1, ?_⟩
      rintro ⟨m, z⟩ h1 p' h2 rfl
      obtain ⟨rfl, h3⟩ := (hL2 _ _).1 h2
      exact k2 z h3 x (.inl h1)
    constructor <;> simp only [Starts, Function.update_apply] at * <;> grind
  | @loc x a l D N hp ht =>
    have hf : Fires S x (c x).st l D N ∧ ∀ μ y, .send μ y ∉ N := by
      cases P.may _ _ _ _ _ ht with
      | request _ _ h2 => exact ⟨h2, by cases h2 <;> simp⟩
      | cancel _ _ h2 => exact ⟨h2, by cases h2 <;> simp⟩
      | yes _ _ _ _ h2 => exact ⟨h2, willing_quiet h2⟩
    have k := hf.1.keeps
    constructor <;> simp only [Starts, AGoal.make, Function.update_apply] at * <;> grind [PAtom.IsSend]
  | @own x l D N L hp hj hv hf hu hL =>
    have k := hf.keeps
    have hs' := step_own (P := P) I hp hj hv hf hL
    have hf' := ready_at I hj (by simp [hp]) hf
    have hne : ∀ m y, (m, y) ∈ L → y ≠ x := by
      rintro m y h rfl
      obtain ⟨μ, rfl, h'⟩ := (hL.mem _ _).1 h
      obtain ⟨r, n, hr, -⟩ := (PReach.step R hs').run
      refine r.send_ne wf n y μ ?_
      rw [PRun.at, hr]
      exact .inr (.inl ⟨μ, y, rfl, by simp [AGoal.make, h]⟩)
    have hn : ((c x).out ++ L).Nodup := by
      rw [List.nodup_append]; refine ⟨i2 x, hL.nodup, ?_⟩
      rintro ⟨m, z⟩ h1 p' h2 rfl
      obtain ⟨μ, rfl, h'⟩ := (hL.mem _ _).1 h2
      exact R.send_new wf hf' h' (.inr (.inl ⟨μ, z, rfl, h1⟩))
    have hq : ∀ y, (NMsg.hello, y) ∉ L := fun y h => by simpa using (hL.mem _ _).1 h
    have hq' : ∀ y, (NMsg.started, y) ∉ L := fun y h => by simpa using (hL.mem _ _).1 h
    constructor <;> simp only [Starts, AGoal.make, Function.update_apply] at * <;> grind [PAtom.IsSend]

/-- Each transition of the compiled program keeps the value of `τ` or changes it by its transition
of `𝒢^P`. -/
theorem CStep.moves (wf : S.WF) (M : Names S) (I : CInv S c) (R : PReach S (tau P c))
    {c' : CConf Ag Atom Vol A} {o : Option (PLabel Ag Vol A)} (hs : CStep P c o c')
    (hnew : ∀ x a g, (c x).pend = some (.ans a) → P.take x (c x).st (c x).sent a = some (.create g) →
      (c' x).pend = none → ∀ z ∈ S.created g, ¬ S.person z ∧ tauConf c z = ∅) :
    Moves (S := S) (tau P c) o (tau P c') := by
  cases hs with
  | quiet => exact .inl ⟨rfl, rfl⟩
  | readAns hp => exact follows_readAns I hp
  | @readMsg x q m L₁ L₂ hp ho => exact follows_readMsg wf M I R hp ho
  | readOwn hp => exact .inl ⟨rfl, tau_idle rfl rfl rfl (by simp [hp]) (by simp) (by simp [hp])⟩
  | ownInput hp => exact .inl ⟨rfl, tau_idle rfl rfl rfl (by simp [hp]) (by simp) (by simp [hp])⟩
  | drop _ hp _ ht =>
    refine .inl ⟨rfl, tau_idle rfl rfl rfl (by simp [hp]) (by simp) ?_⟩
    intro b h; rw [hp] at h; cases h; exact ht
  | @report x F hp =>
    refine .inl ⟨rfl, tau_idle rfl rfl rfl (by simp [hp]) (by simp) ?_⟩
    intro b h; rw [hp] at h; cases h
    cases ht : P.take x (c x).st (c x).sent .report with
    | none => rfl
    | some t => cases P.may _ _ _ _ _ ht
  | dispProto _ hp => exact .inl ⟨rfl, tau_dispProto hp⟩
  | dispHello hp => exact .inl ⟨rfl, tau_dispHello hp⟩
  | dispStarted hp => exact .inl ⟨rfl, tau_dispStarted I hp⟩
  | join hp ht => exact .inr ⟨_, rfl, step_join I hp ht⟩
  | loc hp ht => exact .inr ⟨_, rfl, step_loc I hp ht⟩
  | @create x a g L hp ht hL1 hL2 =>
    exact .inr ⟨_, rfl, step_create I hp ht hL2 (hnew x a g hp ht (by simp))⟩
  | hello hp ht => exact .inr ⟨_, rfl, step_hello I hp ht⟩
  | own hp hj hv hf _ hL => exact .inr ⟨_, rfl, step_own I hp hj hv hf hL⟩
  | meet hp h1 h2 h3 => exact .inr ⟨_, rfl, step_meet I hp h1 h2 h3⟩

/-! ## The induced run -/

/-- A run of the compiled program, by the transitions of its agent goals.  A finite run repeats its
last configuration, by `quiet`. -/
structure CRun (P : Dispatch S) where
  state : ℕ → CConf Ag Atom Vol A
  label : ℕ → Option (PLabel Ag Vol A)
  init : state 0 = .initial
  step : ∀ n, CStep P (state n) (label n) (state (n + 1))

/-- "The run `r` creates new agents if the following holds of each reduction of `r` that takes a
Willing that creates an agent `z`.  The agent `z` is an agent of `P` that is not a person, and the
configuration before the reduction induces the empty local state at `z`."
Difference: none. -/
def CRun.CreatesNew (r : CRun P) : Prop :=
  ∀ n x a g, (r.state n x).pend = some (.ans a) →
    P.take x (r.state n x).st (r.state n x).sent a = some (.create g) →
    (r.state (n + 1) x).pend = none →
    ∀ z ∈ S.created g, ¬ S.person z ∧ tauConf (r.state n) z = ∅

theorem tau_initial : tau P (CConf.initial : CConf Ag Atom Vol A) = .initial := by
  unfold tau PState.initial
  congr 1
  · funext x; ext b; simp [tauConf, CConf.initial, Starts]
  · ext ⟨x, v⟩; simp [tauWills, CConf.initial]

theorem CRun.facts (wf : S.WF) (M : Names S) (r : CRun P) (hn : r.CreatesNew) (n : ℕ) :
    CInv S (r.state n) ∧ PReach S (tau P (r.state n)) := by
  induction n with
  | zero => rw [r.init, tau_initial]; exact ⟨CInv.initial, .init⟩
  | succ n ih =>
    obtain ⟨I, R⟩ := ih
    refine ⟨I.step wf R (r.step n) (hn n), ?_⟩
    rcases (r.step n).moves wf M I R (hn n) with ⟨-, h⟩ | ⟨l, -, h⟩
    · rw [h]; exact R
    · exact .step R h

theorem CRun.moves (wf : S.WF) (M : Names S) (r : CRun P) (hn : r.CreatesNew) (n : ℕ) :
    Moves (S := S) (tau P (r.state n)) (r.label n) (tau P (r.state (n + 1))) :=
  (r.step n).moves wf M (r.facts wf M hn n).1 (r.facts wf M hn n).2 (hn n)

end Grassroots.IVMAT
