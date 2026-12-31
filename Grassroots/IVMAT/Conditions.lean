/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): (e) of
the proof of Proposition (Liveness in a Run with Stopped Agents): "The run `r₀` has a suffix `r₁` in which `B_q`
holds in the local state of each voter `q` of `g`, with the values of `g`, in each state in which `q` is free for
`g`", and that the atoms by which a proposer has the variables of its act come to be true at it.
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Delivery

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {X : Set A}

/-- "a vote tests" the deliveries "only for their presence".  The conditions `B_q` have finitely
many primitive atoms, each given here by the set of its instances.  Let `B_q` hold in a local state
`s ∪ D`, for deliveries `D`, and let each primitive atom of `B_q` that has an instance in `s ∪ D` have one in
`s`.  Then `B_q` holds in `s`.
Difference: representation.  Decision 123. -/
structure Tests (S : Sys Ag Atom Vol A) (Δ : Ag → Set Atom) where
  atoms : A → Ag → Set (Set Atom)
  finite : ∀ g q, (atoms g q).Finite
  tests : ∀ g q, q ∈ S.voters g → ∀ s D, D ⊆ Δ q → S.isLocal (s ∪ D) → S.cond g q (s ∪ D) →
    (∀ a ∈ atoms g q, (∃ d ∈ a, d ∈ s ∪ D) → ∃ d ∈ a, d ∈ s) → S.cond g q s
  /-- An act that changes an instance of an atom that `g` requires at `q` conflicts with `g` there, by Definition
  (Conflict). -/
  conflict : ∀ g q, q ∈ S.voters g → ∀ a ∈ atoms g q, ∀ g' s, q ∈ S.parts g' → ∀ d ∈ a, d ∈ S.changes g' q s →
    S.conflict g' g q

/-- "the atoms of `B_p` by which `p` has the variables of `t` that are not in `i` (W7 of the Calculus)", for a voter
`p` that is an initiator.  A primitive atom is here the set `a` of the atoms that make it true, and a computable atom
the set `K` of the atoms that its algorithm is given, with its truth `F`.
Difference: representation.  Decision 217. -/
structure Inits (S : Sys Ag Atom Vol A) (Δ : Ag → Set Atom) where
  prims : A → Ag → Set (Set Atom)
  comps : A → Ag → Set (Set Atom × (Set Atom → Prop))
  prims_finite : ∀ g p, (prims g p).Finite
  comps_finite : ∀ g p, (comps g p).Finite
  of_all : ∀ g p s, p ∈ S.voters g → p ∈ S.initiators g → (∀ a ∈ prims g p, ∃ d ∈ a, d ∈ s) →
    (∀ c ∈ comps g p, c.2 s) → S.condInit g p s
  of_cond : ∀ g p s, p ∈ S.voters g → p ∈ S.initiators g → S.cond g p s →
    (∀ a ∈ prims g p, ∃ d ∈ a, d ∈ s) ∧ ∀ c ∈ comps g p, c.2 s
  /-- An act that changes an instance of such an atom at `p` conflicts there with `g`, by Definition (Conflict). -/
  prim_conflict : ∀ g p, p ∈ S.voters g → ∀ a ∈ prims g p, ∀ g₁ s, p ∈ S.parts g₁ → ∀ d ∈ a,
    d ∈ S.changes g₁ p s → S.conflict g₁ g p
  comp_conflict : ∀ g p, p ∈ S.voters g → ∀ c ∈ comps g p, ∀ g₁ s, p ∈ S.parts g₁ → ∀ d ∈ c.1,
    d ∈ S.changes g₁ p s → S.conflict g₁ g p
  /-- "We assume that two acts conflict at `p` if one removes an instance of a primitive atom among these and the
  other changes one": here `g₁` removes each instance that the local state has.  "Or if each changes an atom of a predicate that one computable atom among these depends on." -/
  prim_apart : ∀ g p, p ∈ S.voters g → ∀ a ∈ prims g p, ∀ g₁ g₂ s s', p ∈ S.voters g₁ → p ∈ S.voters g₂ →
    (∃ d ∈ a, d ∈ s) → (∀ d ∈ a, d ∉ (s \ S.del g₁ p s) ∪ S.add g₁ p s) → ∀ d' ∈ a, d' ∈ S.changes g₂ p s' →
      S.conflict g₂ g₁ p
  comp_apart : ∀ g p, p ∈ S.voters g → ∀ c ∈ comps g p, ∀ g₁ g₂ s s', p ∈ S.voters g₁ → p ∈ S.voters g₂ →
    ∀ d ∈ c.1, d ∈ S.changes g₁ p s → ∀ d' ∈ c.1, d' ∈ S.changes g₂ p s' → S.conflict g₂ g₁ p
  comp_only : ∀ g p, ∀ c ∈ comps g p, ∀ s s', (∀ d ∈ c.1, d ∈ s ↔ d ∈ s') → (c.2 s ↔ c.2 s')
  /-- Item 2 of Definition (Deliveries), of the literals of the computable predicates. -/
  comp_delivery : ∀ g p, p ∈ S.voters g → ∀ c ∈ comps g p, ∀ s, S.isLocal s → ∀ d ∈ Δ p,
    (c.2 (s ∪ {d}) ↔ c.2 s)

/-- What a transition does to the atoms of the contracts at an agent. -/
theorem app_step (L : Live S M Δ r T) (n : ℕ) (q : Ag) :
    (r.at (n + 1) q).app = (r.at n q).app ∨
    ∃ r₁ g, (r.at (n + 1) q).app = ((r.at n q).app \ S.del g q (r.at n q).app) ∪
        S.add g q (r.at n q).app ∧
      ((q ∈ S.voters g ∧ .busy r₁ ∈ r.at n q ∧ .recd (.att r₁ g) ∈ r.at n q ∧ .busy r₁ ∉ r.at (n + 1) q ∧
          ∀ r₂ g₂, .busy r₂ ∈ r.at (n + 1) q → .recd (.att r₂ g₂) ∈ r.at (n + 1) q →
            .busy r₂ ∈ r.at n q ∧ .recd (.att r₂ g₂) ∈ r.at n q) ∨
        (q ∉ S.voters g ∧ q ∈ S.parts g)) := by
  by_cases happ : (r.at (n + 1) q).app = (r.at n q).app
  · exact .inl happ
  right
  have hex : ∃ a, ¬ (PAtom.app a ∈ r.at (n + 1) q ↔ PAtom.app a ∈ r.at n q) := by
    by_contra hno
    push Not at hno
    exact happ (Set.ext hno)
  have hloc : ∃ l D N, r.label n = some (.loc q l) ∧ Fires S q (r.at n q) l D N ∧
      ∃ a, PAtom.app a ∈ D ∨ PAtom.app a ∈ N := by
    obtain ⟨a, ha⟩ := hex
    by_cases h1 : PAtom.app a ∈ r.at n q
    · have h2 : PAtom.app a ∉ r.at (n + 1) q := fun h2 => ha ⟨fun _ => h1, fun _ => h2⟩
      rcases r.lost h1 h2 with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
      · exact absurd e (by simp)
      · exact ⟨l, D, N, hl, hf, a, .inl hD⟩
    · have h2 : PAtom.app a ∈ r.at (n + 1) q := by_contra fun h2 =>
        ha ⟨fun h => absurd h h2, fun h => absurd h h1⟩
      rcases r.gained h1 h2 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · exact ⟨l, D, N, hl, hf, a, .inr hN⟩
  obtain ⟨l, D₀, N₀, hl, hf₀, a, ha⟩ := hloc
  obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
  have I := r.inv L n
  have hrule : (∃ r₁ g, l = .commit r₁ g) ∨ ∃ r₁ g, l = .closeCommit r₁ g := by
    cases hf₀ <;> simp at ha <;> simp
  rcases hrule with ⟨r₁, g, rfl⟩ | ⟨r₁, g, rfl⟩
  · cases hf with
    | commit h1 h2 h3 =>
      refine ⟨r₁, g, ?_, .inl ⟨h1 ▸ I.atts_voter _ _ (I.rec_att _ _ _ h2).1, h3, h2, fun h => ?_, fun r₂ g₂ h h' => ?_⟩⟩
      · ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp
      · rw [PRun.at, he, mem_upd] at h
        simp at h
      · rw [PRun.at, he, mem_upd] at h h'
        simp at h h'
        exact ⟨h.1, h'.1⟩
  · cases hf with
    | closeVoter h1 h2 h3 h4 h5 h6 =>
      refine ⟨r₁, g, ?_, .inl ⟨h1, h6, h4, fun h => ?_, fun r₂ g₂ h h' => ?_⟩⟩
      · ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp
      · rw [PRun.at, he, mem_upd] at h
        simp at h
      · rw [PRun.at, he, mem_upd] at h h'
        simp at h h'
        exact ⟨h.1, h'.1⟩
    | closeRecipient h1 h2 h3 =>
      refine ⟨r₁, g, ?_, .inr ⟨h2, h1⟩⟩
      ext b; simp only [PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp

/-- Lemma (Invariants), the first sentence of item 4: "If `x` agreed to `e`, then the act of `e` is ready at `x`
in the local state of `x`."
Difference: narrower.  Its hypothesis `hl` is that the atoms of `𝒢` of `x` are a local state, which the Calculus has of
each run of contracts, and Lean has `𝒢^P` as rules.  Decision 220. -/
theorem agreed_ready (L : Live S M Δ r T) (x : Ag) (hl : ∀ n, S.isLocal (r.at n x).app) (n : ℕ) :
    ∀ r₁ g, .busy r₁ ∈ r.at n x → .recd (.att r₁ g) ∈ r.at n x → S.cond g x (r.at n x).app := by
  induction n with
  | zero =>
    have h0 : r.at 0 x = ∅ := by simp [PRun.at, r.init, PState.initial]
    exact fun r₁ g h => absurd h (by simp [h0])
  | succ n ih =>
    have I := r.inv L n
    -- the agreement was there, or came by Attempt or by the vote yes
    have back : ∀ r₁ g, .busy r₁ ∈ r.at (n + 1) x → .recd (.att r₁ g) ∈ r.at (n + 1) x →
        .busy r₁ ∈ r.at n x ∧ .recd (.att r₁ g) ∈ r.at n x ∨
          S.cond g x (r.at n x).app ∧ (r.at (n + 1) x).app = (r.at n x).app := by
      intro r₁ g h1 h2
      by_cases h3 : .busy r₁ ∈ r.at n x
      · obtain ⟨g', h4, -⟩ := I.busy_rec _ _ h3
        by_cases h5 : .recd (.att r₁ g) ∈ r.at n x
        · exact .inl ⟨h3, h5⟩
        · rcases r.gained h5 h2 id with ⟨μ, y, hc, e, h7⟩ | ⟨l, D, N, hl, hf, hN⟩
          · simp only [PAtom.recd.injEq] at e; subst e
            obtain rfl := I.atts_fun _ _ _ (I.send_att _ _ _ _ h7).1 (I.rec_att _ _ _ h4).1
            exact absurd h4 h5
          · cases hf <;> simp at hN
            case attempt a1 a2 a3 a4 a5 =>
              obtain ⟨rfl, rfl⟩ := hN
              exact absurd (I.atts_prop _ _ _ _ (I.rec_att _ _ _ h4).1 a1).1 (by simp)
      · rcases r.gained h3 h1 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
        · exact absurd e (by simp)
        · obtain ⟨D', N', hf', he, -⟩ := r.at_loc hl
          have J := r.inv L (n + 1)
          have hu : ∀ g', .recd (.att r₁ g') ∈ r.at (n + 1) x → g = g' := fun g' h' =>
            J.atts_fun _ _ _ (J.rec_att _ _ _ h2).1 (J.rec_att _ _ _ h').1
          have key : ∀ g', S.cond g' x (r.at n x).app → .recd (.att r₁ g') ∈ r.at (n + 1) x →
              (r.at (n + 1) x).app = (r.at n x).app →
              .busy r₁ ∈ r.at n x ∧ .recd (.att r₁ g) ∈ r.at n x ∨
                S.cond g x (r.at n x).app ∧ (r.at (n + 1) x).app = (r.at n x).app := fun g' b1 b2 b3 => by
            obtain rfl := hu g' b2; exact .inr ⟨b1, b3⟩
          have hlab : (∃ k, l = .attempt k) ∨ l = .voteYes r₁ := by
            cases hf <;> simp at hN
            · exact .inl ⟨_, rfl⟩
            · subst hN; exact .inr rfl
          clear hf
          have hat : r.at (n + 1) x = (r.at n x \ D') ∪ N' := by ext b; rw [PRun.at, he, mem_upd]; simp [PRun.at]
          rcases hlab with ⟨k, rfl⟩ | rfl <;> cases hf'
          case inl.attempt =>
            have h1' := h1
            rw [hat] at h1'
            simp only [Set.mem_union, Set.mem_sdiff, h3, false_and, false_or] at h1'
            simp at h1'
            subst h1'
            refine key _ ‹S.cond _ x _› (by rw [hat]; simp) ?_
            ext b; simp only [hat, mem_app, Set.mem_union, Set.mem_sdiff]; simp
          case inr.voteYes g₁ b1 b2 b3 b4 b5 b6 b7 =>
            refine key g₁ ‹S.cond g₁ x _› (by rw [hat]; exact .inl ⟨by assumption, by simp⟩) ?_
            ext b; simp only [hat, mem_app, Set.mem_union, Set.mem_sdiff]; simp
    rcases app_step L n x with e | ⟨r₂, g₂, e, ⟨hv, h1, h2, h3, h4⟩ | ⟨hv, hp⟩⟩
    · intro r₁ g h h'
      rcases back r₁ g h h' with ⟨h5, h6⟩ | ⟨h5, -⟩
      · rw [e]; exact ih _ _ h5 h6
      · rw [e]; exact h5
    · intro r₁ g h h'
      obtain ⟨h5, h6⟩ := h4 _ _ h h'
      have hne : r₂ ≠ r₁ := fun e => h3 (e ▸ h)
      have hv' := (I.rec_att _ _ _ h6).2.1
      refine (L.wf.indiff g x hv' _ _ fun a ha => ⟨g₂, (r.at n x).app, hv, I.busy_apart _ _ _ _ _ h1 h2 h5 h6 hne, ?_⟩).1.1
        (ih _ _ h5 h6)
      rw [e] at ha
      simp only [Sys.changes, Set.mem_union, Set.mem_sdiff] at ha ⊢
      by_contra h7
      grind
    · have hd := L.hΔ.recipient_del g₂ x (r.at n x).app hp hv
      have ha := L.hΔ.recipient_add g₂ x (r.at n x).app hp hv
      rw [hd, Set.sdiff_empty] at e
      have hl' := hl (n + 1)
      intro r₁ g h h'
      rcases back r₁ g h h' with ⟨h5, h6⟩ | ⟨h5, e'⟩
      · rw [e] at hl' ⊢; exact L.hΔ.keeps_union L.wf (I.rec_att _ _ _ h6).2.1 hl' ha (ih _ _ h5 h6)
      · rw [e']; exact h5

/-- An act adds deliveries at its recipients and removes no delivery at its voters, so a delivery
stays. -/
theorem delivery_stays (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {q : Ag} {a : Atom} (ha : a ∈ Δ q)
    (h : a ∈ (r.at n q).app) : a ∈ (r.at m q).app := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rcases app_step L m q with e | ⟨r₁, g, e, ⟨hv, -⟩ | ⟨hv, hp⟩⟩
    · rw [e]; exact ih
    · rw [e]; exact .inl ⟨ih, fun hd => L.hΔ.voter_del g q hv _ a hd ha⟩
    · rw [e, L.hΔ.recipient_del g q _ hp hv]; exact .inl ⟨ih, id⟩

/-- While a transaction is due at a voter of its act, the act changes the same there. -/
theorem due_changes (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {q : Ag} {r₁ : Att Ag} {g : A}
    (hd : ∀ j, n ≤ j → j ≤ m → Due (r.state j).conf q r₁ g) (hv : q ∈ S.voters g) :
    S.add g q (r.at m q).app = S.add g q (r.at n q).app ∧ S.del g q (r.at m q).app = S.del g q (r.at n q).app := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ m hm ih =>
    obtain ⟨h1, h2⟩ := ih fun j h1 h2 => hd j h1 (by omega)
    rw [← h1, ← h2]
    have b := (r.inv L m).due_rec (hd m hm (by omega)) hv
    have b' := (r.inv L (m + 1)).due_rec (hd (m + 1) (by omega) le_rfl) hv
    rcases app_step L m q with e | ⟨r₂, g₂, e, ⟨hv₂, h3, h4, h5, -⟩ | ⟨hv₂, hp⟩⟩
    · rw [e]; exact ⟨rfl, rfl⟩
    · have hne : r₂ ≠ r₁ := fun e => h5 (e ▸ b'.1)
      have hc := (r.inv L m).busy_apart _ _ _ _ _ h3 h4 b.1 b.2 hne
      have hi : S.Indiff g q (r.at m q).app (r.at (m + 1) q).app := fun a ha => by
        refine ⟨g₂, (r.at m q).app, hv₂, hc, ?_⟩
        rw [e] at ha
        simp only [Sys.changes, Set.mem_union, Set.mem_sdiff] at ha ⊢
        grind
      obtain ⟨-, -, h6, h7⟩ := L.wf.indiff g q hv _ _ hi
      exact ⟨h6.symm, h7.symm⟩
    · rw [e, L.hΔ.recipient_del g₂ q _ hp hv₂, Set.sdiff_empty]
      exact L.hΔ.voter_same g q hv _ _ (L.hΔ.recipient_add g₂ q _ hp hv₂)

/-- A transaction that is not due without end is taken, and it is due until then. -/
theorem due_then (L : Live S M Δ r T) {q : Ag} {n : ℕ} {r₁ : Att Ag} {g : A}
    (hdue : ¬ Ev fun n => Due (r.state n).conf q r₁ g) (h : Due (r.state n).conf q r₁ g) :
    ∃ m ≥ n, (∀ j, n ≤ j → j ≤ m → Due (r.state j).conf q r₁ g) ∧
      r.label m = some (.loc q (.closeCommit r₁ g)) := by
  by_contra hno
  push Not at hno
  have key : ∀ m ≥ n, ∀ j, n ≤ j → j ≤ m → Due (r.state j).conf q r₁ g := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro j h1 h2; exact (le_antisymm h1 h2) ▸ h
    | succ m hm ih =>
      intro j h1 h2
      rcases Nat.lt_or_ge j (m + 1) with h3 | h3
      · exact ih j h1 (by omega)
      · obtain rfl : j = m + 1 := by omega
        exact by_contra fun h' => hno m hm ih (due_lost L (ih m hm le_rfl) h')
  exact hdue ⟨n, fun m hm => key m hm m hm le_rfl⟩

/-- What the local state of an agent is once it takes a transaction that was due at it. -/
theorem taken_app (L : Live S M Δ r T) {q : Ag} {m : ℕ} {r₁ : Att Ag} {g : A}
    (hl : r.label m = some (.loc q (.closeCommit r₁ g))) :
    (r.at (m + 1) q).app = ((r.at m q).app \ S.del g q (r.at m q).app) ∪ S.add g q (r.at m q).app := by
  obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
  ext a
  simp only [PRun.at, he, mem_app, mem_upd, Set.mem_union, Set.mem_sdiff]
  cases hf <;> simp

/-- An act changes the same at an agent from the state in which its transaction is due there to the one in which
the agent takes it. -/
theorem due_same_then (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {q : Ag} {r₁ : Att Ag} {g : A}
    (hd : ∀ j, n ≤ j → j ≤ m → Due (r.state j).conf q r₁ g) :
    S.add g q (r.at m q).app = S.add g q (r.at n q).app ∧ S.del g q (r.at m q).app = S.del g q (r.at n q).app := by
  have hp := ((r.inv L n).due (hd n le_rfl hm)).2.2.1
  by_cases hv : q ∈ S.voters g
  · exact due_changes L hm hd hv
  · exact ⟨L.hΔ.recipient_same g q _ _ hp hv, by
      rw [L.hΔ.recipient_del g q _ hp hv, L.hΔ.recipient_del g q _ hp hv]⟩

/-- The acts of the transactions that are due at a voter of `g` that is free for `g` do not conflict with `g`
there, if the agent is a voter of them. -/
theorem free_due {q : Ag} {g : A} {n : ℕ} (L : Live S M Δ r T) (hf : Free S g q (r.at n q)) :
    ∀ r₁ g₁, Due (r.state n).conf q r₁ g₁ → q ∈ S.voters g₁ → ¬ S.conflict g₁ g q := fun r₁ g₁ hd hv =>
  hf r₁ g₁ ((r.inv L n).due_rec hd hv).1 ((r.inv L n).due_rec hd hv).2

/-- The transactions that are due at `q` once it takes an act that it is a voter of do not conflict with it. -/
theorem due_after {q : Ag} (L : Live S M Δ r T) {n : ℕ} {r₁ : Att Ag} {g₁ : A} (h1 : .busy r₁ ∈ r.at n q)
    (h2 : .recd (.att r₁ g₁) ∈ r.at n q) (h3 : .busy r₁ ∉ r.at (n + 1) q)
    (h4 : ∀ r₂ g₂, .busy r₂ ∈ r.at (n + 1) q → .recd (.att r₂ g₂) ∈ r.at (n + 1) q →
      .busy r₂ ∈ r.at n q ∧ .recd (.att r₂ g₂) ∈ r.at n q) {r₂ : Att Ag} {g₂ : A}
    (hd : Due (r.state (n + 1)).conf q r₂ g₂) (hv : q ∈ S.voters g₂) : ¬ S.conflict g₂ g₁ q := by
  obtain ⟨h5, h6⟩ := (r.inv L (n + 1)).due_rec hd hv
  obtain ⟨h7, h8⟩ := h4 _ _ h5 h6
  exact (r.inv L n).busy_apart _ _ _ _ _ h7 h8 h1 h2 fun e => h3 (e ▸ h5)

section
variable {q : Ag} {g : A} (hdue : ∀ r₁ g₁, S.conflict g₁ g q → ¬ Ev fun n => Due (r.state n).conf q r₁ g₁)
include hdue

/-- A delivery that is in `c′_q`, and that only acts that conflict with `g` change, comes to be in the local state
of `q`. -/
theorem delivery_comes (L : Live S M Δ r T) {n : ℕ} {a : Atom}
    (hc : ∀ g₁ s, q ∈ S.parts g₁ → a ∈ S.changes g₁ q s → S.conflict g₁ g q)
    (h : a ∈ sigmaConf S (r.state n).conf q) : ∃ m ≥ n, a ∈ (r.at m q).app := by
  rcases h with ⟨h, -⟩ | ⟨r₁, g₁, h, h1⟩
  · exact ⟨n, le_rfl, h⟩
  · have hp := ((r.inv L n).due h).2.2.1
    obtain ⟨m, hm, hd, hl⟩ := due_then L (hdue r₁ g₁ (hc g₁ _ hp (.inl h1))) h
    exact ⟨m + 1, by omega, by rw [taken_app L hl]; exact .inr ((due_same_then L hm hd).1 ▸ h1)⟩

/-- (e) of the proof, of one voter: its conditions hold "in each state in which `q` agreed to no attempt whose
transaction is due at `q` and whose act conflicts with `g` at `q`". -/
theorem cond_comes (L : Live S M Δ r T) (hs : S.Suffice) (t : Tests S Δ) (hq : q ∈ S.voters g)
    (hr : Ev fun n => S.cond g q (sigmaConf S (r.state n).conf q)) :
    Ev fun n => (∀ r₁ g₁, Due (r.state n).conf q r₁ g₁ → q ∈ S.voters g₁ → ¬ S.conflict g₁ g q) →
      S.cond g q (r.at n q).app := by
  -- the witnesses come to be in the local state
  have wit : Ev fun n => ∀ a ∈ t.atoms g q,
      (∃ d ∈ a, d ∈ Δ q ∧ ∃ m, d ∈ sigmaConf S (r.state m).conf q) →
        ∃ d ∈ a, d ∈ Δ q ∧ d ∈ (r.at n q).app := by
    refine Ev.all (t.finite g q) fun a ha => ?_
    by_cases hex : ∃ d ∈ a, d ∈ Δ q ∧ ∃ m, d ∈ sigmaConf S (r.state m).conf q
    · obtain ⟨d, h1, h2, m, h3⟩ := hex
      obtain ⟨m', -, h4⟩ := delivery_comes hdue L (fun g₁ s hp hc => t.conflict g q hq a ha g₁ s hp d h1 hc) h3
      exact ⟨m', fun n hn _ => ⟨d, h1, h2, delivery_stays L hn h2 h4⟩⟩
    · exact ⟨0, fun n _ h => absurd h hex⟩
  obtain ⟨N, h⟩ := wit.and hr
  refine ⟨N, fun n hn hf => ?_⟩
  obtain ⟨h1, h2⟩ := h n hn
  obtain ⟨s, D, e, hD, hi, hk⟩ := sigma_split L.hΔ (r.inv L n) hf
  have hl : S.isLocal (sigmaConf S (r.state n).conf q) :=
    sigma_local L.wf L.hΔ hs (IsLocal := fun _ => S.isLocal)
      (fun s hs x => L.wf.local_reach s hs x) (r.reach n) q
  rw [e] at h2 hl
  refine (L.wf.indiff g q hq _ _ hi).1.2 (t.tests g q hq _ D hD hl h2 fun a ha => ?_)
  rintro ⟨d, h3, h4 | h4⟩
  · exact ⟨d, h3, h4⟩
  · obtain ⟨d, h5, h6, h7⟩ := h1 a ha ⟨d, h3, hD h4, n, by rw [e]; exact .inr h4⟩
    exact ⟨d, h5, hk d h6 h7⟩

/-- "We show that each such atom `a` comes to be true at `m`, with the values of `g`, in the local state of `m`,
and stays so."  Of a primitive atom, given by the set `a` of the atoms that make it true. -/
theorem prim_comes (L : Live S M Δ r T) {a : Set Atom}
    (hc : ∀ g₁ s, q ∈ S.parts g₁ → ∀ d ∈ a, d ∈ S.changes g₁ q s → S.conflict g₁ g q)
    (hap : ∀ g₁ g₂ s s', q ∈ S.voters g₁ → q ∈ S.voters g₂ → (∃ d ∈ a, d ∈ s) →
      (∀ d ∈ a, d ∉ (s \ S.del g₁ q s) ∪ S.add g₁ q s) → ∀ d' ∈ a, d' ∈ S.changes g₂ q s' → S.conflict g₂ g₁ q)
    (ht : Ev fun n => ∃ d ∈ a, d ∈ sigmaConf S (r.state n).conf q) :
    Ev fun n => ∃ d ∈ a, d ∈ (r.at n q).app := by
  obtain ⟨N, ht⟩ := ht
  by_cases hd : ∃ n ≥ N, ∃ d ∈ a, d ∈ Δ q ∧ d ∈ sigmaConf S (r.state n).conf q
  · obtain ⟨n, -, d, h1, h2, h3⟩ := hd
    obtain ⟨m, -, h4⟩ := delivery_comes hdue L (fun g₁ s hp h => hc g₁ s hp d h1 h) h3
    exact ⟨m, fun n hn => ⟨d, h1, delivery_stays L hn h2 h4⟩⟩
  push Not at hd
  obtain ⟨d, h1, h2⟩ := ht N le_rfl
  obtain ⟨m, hm, h3⟩ := delivery_comes hdue L (fun g₁ s hp h => hc g₁ s hp d h1 h) h2
  refine ⟨m, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact ⟨d, h1, h3⟩
  | succ n hn ih =>
    obtain ⟨d₀, h4, h5⟩ := ih
    rcases app_step L n q with e | ⟨r₁, g₁, e, ⟨hv, b1, b2, b3, b4⟩ | ⟨hv, hp⟩⟩
    · rw [e]; exact ⟨d₀, h4, h5⟩
    · by_cases hr : ∀ d ∈ a, d ∉ ((r.at n q).app \ S.del g₁ q (r.at n q).app) ∪ S.add g₁ q (r.at n q).app
      · obtain ⟨d', h6, h7⟩ := ht (n + 1) (by omega)
        obtain ⟨s, D, h8, h9, h10, -⟩ := sigma_voters L.hΔ (r.inv L (n + 1)) q
        rcases h8 ▸ h7 with h11 | h11
        · refine ⟨d', h6, by_contra fun h12 => ?_⟩
          obtain ⟨r₂, g₂, k1, k2, k3⟩ := h10 d' fun e => h12 (e.2 h11)
          exact due_after L b1 b2 b3 b4 k1 k2 (hap g₁ g₂ _ _ hv k2 ⟨d₀, h4, h5⟩ hr d' h6 k3)
        · exact absurd h7 (hd (n + 1) (by omega) d' h6 (h9 h11))
      · push Not at hr
        rw [e]; exact hr
    · rw [e, L.hΔ.recipient_del g₁ q _ hp hv]; exact ⟨d₀, h4, .inl ⟨h5, id⟩⟩

/-- The same of a computable atom, given by its truth `F` in a local state, which depends only on the atoms in
`K`. -/
theorem comp_comes (L : Live S M Δ r T) (hs : S.Suffice) {K : Set Atom} {F : Set Atom → Prop}
    (hc : ∀ g₁ s, q ∈ S.parts g₁ → ∀ d ∈ K, d ∈ S.changes g₁ q s → S.conflict g₁ g q)
    (hap : ∀ g₁ g₂ s s', q ∈ S.voters g₁ → q ∈ S.voters g₂ → ∀ d ∈ K, d ∈ S.changes g₁ q s →
      ∀ d' ∈ K, d' ∈ S.changes g₂ q s' → S.conflict g₂ g₁ q)
    (hK : ∀ s s', (∀ d ∈ K, d ∈ s ↔ d ∈ s') → (F s ↔ F s'))
    (hF : ∀ s, S.isLocal s → ∀ d ∈ Δ q, F (s ∪ {d}) ↔ F s)
    (ht : Ev fun n => F (sigmaConf S (r.state n).conf q)) : Ev fun n => F (r.at n q).app := by
  obtain ⟨N, ht⟩ := ht
  have hloc : ∀ s D, D.Finite → D ⊆ Δ q → S.isLocal s → S.isLocal (s ∪ D) ∧ (F (s ∪ D) ↔ F s) := by
    intro s D hf hD hl
    refine hf.union_induct (I := fun t => S.isLocal t ∧ (F t ↔ F s)) (fun t _ _ ht d hd => ?_) ⟨hl, Iff.rfl⟩
    exact ⟨L.hΔ.local_add q t ht.1 d (hD hd), (hF t ht.1 d (hD hd)).trans ht.2⟩
  -- where no transaction that is due at `q`, a voter of its act, changes an atom of `K`
  have free : ∀ n ≥ N, (∀ r₁ g₁, Due (r.state n).conf q r₁ g₁ → q ∈ S.voters g₁ →
      ∀ d ∈ K, d ∉ S.changes g₁ q (r.at n q).app) →
      ∃ t, S.isLocal t ∧ F t ∧ ∀ d ∈ K, d ∈ (r.at n q).app ↔ d ∈ t := by
    intro n hn h
    obtain ⟨s, D, h1, h2, h3, -⟩ := sigma_voters L.hΔ (r.inv L n) q
    have hl : S.isLocal (sigmaConf S (r.state n).conf q) :=
      sigma_local L.wf L.hΔ hs (IsLocal := fun _ => S.isLocal)
        (fun s hs x => L.wf.local_reach s hs x) (r.reach n) q
    have h4 := ht n hn
    rw [h1] at hl h4
    have hls := L.wf.local_subset _ _ hl Set.subset_union_left
    refine ⟨s, hls, (hloc s D ((L.wf.local_finite _ hl).subset Set.subset_union_right) h2 hls).2.1 h4,
      fun d hd => ?_⟩
    by_contra h5
    obtain ⟨r₁, g₁, k1, k2, k3⟩ := h3 d h5
    exact h r₁ g₁ k1 k2 d hd k3
  have after : ∀ n ≥ N, ∀ r₁ g₁, q ∈ S.voters g₁ → .busy r₁ ∈ r.at n q → .recd (.att r₁ g₁) ∈ r.at n q →
      .busy r₁ ∉ r.at (n + 1) q → (∀ r₂ g₂, .busy r₂ ∈ r.at (n + 1) q → .recd (.att r₂ g₂) ∈ r.at (n + 1) q →
        .busy r₂ ∈ r.at n q ∧ .recd (.att r₂ g₂) ∈ r.at n q) →
      (∃ d ∈ K, d ∈ S.changes g₁ q (r.at n q).app) →
      ∃ t, S.isLocal t ∧ F t ∧ ∀ d ∈ K, d ∈ (r.at (n + 1) q).app ↔ d ∈ t := by
    rintro n hn r₁ g₁ hv b1 b2 b3 b4 ⟨d, hd, hd'⟩
    exact free (n + 1) (by omega) fun r₂ g₂ k1 k2 d' h1 h2 =>
      due_after L b1 b2 b3 b4 k1 k2 (hap g₁ g₂ _ _ hv k2 d hd hd' d' h1 h2)
  obtain ⟨m, hm, h0⟩ : ∃ m ≥ N, ∃ t, S.isLocal t ∧ F t ∧ ∀ d ∈ K, d ∈ (r.at m q).app ↔ d ∈ t := by
    by_cases h : ∀ r₁ g₁, Due (r.state N).conf q r₁ g₁ → q ∈ S.voters g₁ →
        ∀ d ∈ K, d ∉ S.changes g₁ q (r.at N q).app
    · exact ⟨N, le_rfl, free N le_rfl h⟩
    push Not at h
    obtain ⟨r₁, g₁, h1, h2, d, h3, h4⟩ := h
    obtain ⟨m, hm, hd, hl⟩ := due_then L (hdue r₁ g₁ (hc g₁ _ (L.wf.voters_parts _ h2) d h3 h4)) h1
    obtain ⟨e1, e2⟩ := due_changes L hm hd h2
    have h5 : d ∈ S.changes g₁ q (r.at m q).app := by
      rw [Sys.changes, e1, e2]; exact h4
    obtain ⟨b1, b2⟩ := (r.inv L m).due_rec (hd m hm le_rfl) h2
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    refine ⟨m + 1, by omega, after m hm r₁ g₁ h2 b1 b2 ?_ ?_ ⟨d, h3, h5⟩⟩ <;> cases hf with
      | closeRecipient _ h7 => exact absurd h2 h7
      | closeVoter => simp only [PRun.at, he, mem_upd]; simp <;> tauto
  suffices H : ∀ n ≥ m, ∃ t, S.isLocal t ∧ F t ∧ ∀ d ∈ K, d ∈ (r.at n q).app ↔ d ∈ t by
    refine ⟨m, fun n hn => ?_⟩
    obtain ⟨t, -, h2, h3⟩ := H n hn
    exact (hK _ _ h3).2 h2
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h0
    | succ n hn ih =>
      obtain ⟨t, h1, h2, h3⟩ := ih
      rcases app_step L n q with e | ⟨r₁, g₁, e, ⟨hv, b1, b2, b3, b4⟩ | ⟨hv, hp⟩⟩
      · rw [e]; exact ⟨t, h1, h2, h3⟩
      · by_cases hr : ∃ d ∈ K, d ∈ S.changes g₁ q (r.at n q).app
        · exact after n (by omega) r₁ g₁ hv b1 b2 b3 b4 hr
        · push Not at hr
          refine ⟨t, h1, h2, fun d hd => (?_ : _ ↔ _).trans (h3 d hd)⟩
          have := hr d hd
          rw [e]
          simp only [Sys.changes, Set.mem_union, Set.mem_sdiff] at this ⊢
          tauto
      · have hA := L.hΔ.recipient_add g₁ q (r.at n q).app hp hv
        obtain ⟨h4, h5⟩ := hloc t (S.add g₁ q (r.at n q).app)
          (by rw [L.hΔ.recipient_same g₁ q _ ∅ hp hv]; exact L.wf.add_finite _ _ _ Set.finite_empty) hA h1
        refine ⟨_, h4, h5.2 h2, fun d hd => ?_⟩
        rw [e, L.hΔ.recipient_del g₁ q _ hp hv, Set.sdiff_empty]
        exact or_congr (h3 d hd) Iff.rfl

/-- "We show that each such atom `a` comes to be true at `m`, with the values of `g`, in the local state of `m`,
and stays so." -/
theorem init_comes (L : Live S M Δ r T) (hs : S.Suffice) (I : Inits S Δ) (hq : q ∈ S.voters g)
    (hi : q ∈ S.initiators g) (hr : Ev fun n => S.cond g q (sigmaConf S (r.state n).conf q)) :
    Ev fun n => S.condInit g q (r.at n q).app := by
  have h1 : Ev fun n => ∀ a ∈ I.prims g q, ∃ d ∈ a, d ∈ (r.at n q).app :=
    Ev.all (I.prims_finite g q) fun a ha => prim_comes hdue L (I.prim_conflict g q hq a ha)
      (I.prim_apart g q hq a ha) (hr.mono fun n h => (I.of_cond g q _ hq hi h).1 a ha)
  have h2 : Ev fun n => ∀ c ∈ I.comps g q, c.2 (r.at n q).app :=
    Ev.all (I.comps_finite g q) fun c hc => comp_comes hdue L hs (I.comp_conflict g q hq c hc)
      (I.comp_apart g q hq c hc) (I.comp_only g q c hc) (I.comp_delivery g q hq c hc)
      (hr.mono fun n h => (I.of_cond g q _ hq hi h).2 c hc)
  exact (h1.and h2).mono fun n h => I.of_all g q _ hq hi h.1 h.2

end

end Grassroots.IVMAT
