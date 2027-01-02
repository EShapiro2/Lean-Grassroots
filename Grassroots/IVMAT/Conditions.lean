/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): (e) of the proof of
Proposition (Liveness in a Run with Stopped Agents): "The run `r₀` has a suffix `r₁` in each state of which `B_q` holds in
the local state of each voter `q` of `g`."
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex, and sections/cvgi.tex for the assumption
(decision 223).
-/
import Grassroots.IVMAT.Delivery
import Grassroots.IVMAT.Exchange

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-- The literals of the conditions `B_q` of an act on a voter `q`.  A primitive atom is here the set `a` of its ground
instances.  Any other literal is the set `K` of the ground atoms that it reads, with its truth `F` in a local state.
Difference: representation.  Decision 217. -/
structure Lits (S : Sys Ag Atom Vol A) (Δ : Ag → Set Atom) where
  prims : A → Ag → Set (Set Atom)
  comps : A → Ag → Set (Set Atom × (Set Atom → Prop))
  prims_finite : ∀ g q, (prims g q).Finite
  comps_finite : ∀ g q, (comps g q).Finite
  cond_iff : ∀ g q s, q ∈ S.voters g → (S.cond g q s ↔ (∀ a ∈ prims g q, ∃ d ∈ a, d ∈ s) ∧ ∀ l ∈ comps g q, l.2 s)
  /-- An act that writes at `q` an atom that `g` reads there conflicts with `g` at `q`, by Definition (Conflict). -/
  prim_conflict : ∀ g q, q ∈ S.voters g → ∀ a ∈ prims g q, ∀ g₁ s, q ∈ S.parts g₁ → ∀ d ∈ a,
    d ∈ S.changes g₁ q s → S.conflict g₁ g q
  comp_conflict : ∀ g q, q ∈ S.voters g → ∀ l ∈ comps g q, ∀ g₁ s, q ∈ S.parts g₁ → ∀ d ∈ l.1,
    d ∈ S.changes g₁ q s → S.conflict g₁ g q
  /-- "If `l` holds in `s`, after `g₁`, and after `g₁` and then `g₂`, then it holds after `g₂` from `s`." -/
  prim_skips : ∀ g q, q ∈ S.voters g → ∀ a ∈ prims g q, S.Skips q fun s => ∃ d ∈ a, d ∈ s
  comp_skips : ∀ g q, q ∈ S.voters g → ∀ l ∈ comps g q, S.Skips q l.2
  comp_only : ∀ g q, ∀ l ∈ comps g q, ∀ s s', (∀ d ∈ l.1, d ∈ s ↔ d ∈ s') → (l.2 s ↔ l.2 s')
  /-- "If `l` is `¬a`, `d` is not an instance of `a`, since `l` holds in `c′_q` with `d`.  If `l` is of a computable or of
  a defined predicate, it holds in a local state with `d` if and only if it holds in it without `d`". -/
  comp_delivery : ∀ g q, q ∈ S.voters g → ∀ l ∈ comps g q, ∀ s, S.isLocal s → ∀ d ∈ Δ q,
    (l.2 (s ∪ {d}) → l.2 s) ∧ ∀ s', d ∈ s' → l.2 s' → l.2 s → l.2 (s ∪ {d})

/-- An agent takes a transaction that is due at it by Close, and it is not due there later. -/
theorem due_lost (L : Live S M Δ r T) {n : ℕ} {q : Ag} {r₁ : Att Ag} {g : A}
    (h : Due (r.state n).conf q r₁ g) (h' : ¬ Due (r.state (n + 1)).conf q r₁ g) :
    r.label n = some (.loc q (.closeCommit r₁ g)) := by
  unfold Due at h'
  push Not at h'
  obtain ⟨h1, h2⟩ := h'
  rcases h with h | ⟨y, h⟩
  · rcases r.lost h h1 with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
    · exact absurd e (by simp)
    · rw [hl]
      cases hf <;> simp [clears] at hD <;> try simp [*]
      case clearVote _ h3 _ _ => subst hD; simp at h3
  · exfalso
    rcases r.lost h (h2 y) with ⟨μ, y', hl, e⟩ | ⟨l, D, N, hl, hf, hD⟩
    · simp only [PAtom.send.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine h1 ?_
      have hs := r.step n _ hl
      generalize r.state n = s at *
      generalize hs' : r.state (n + 1) = s' at *
      cases hs with
      | communicate hxy => simp [mem_comm hxy]
    · exact send_not_removed hf _ _ hD

/-- An act adds deliveries at its recipients and removes no delivery at its voters, so a delivery
stays. -/
theorem delivery_stays (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {q : Ag} {a : Atom} (ha : a ∈ Δ q)
    (h : a ∈ (r.at n q).app) : a ∈ (r.at m q).app := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rcases app_step L.wf m q with e | ⟨r₁, g, e, ⟨hv, -⟩ | ⟨hv, hp⟩⟩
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
    rcases app_step L.wf m q with e | ⟨r₂, g₂, e, ⟨hv₂, h3, h5, -⟩ | ⟨hv₂, hp⟩⟩
    · rw [e]; exact ⟨rfl, rfl⟩
    · have hne : r₂ ≠ r₁ := by
        rintro rfl
        obtain rfl := (r.inv L m).atts_fun _ _ _ ((r.inv L m).agreed h3).1 ((r.inv L m).agreed b).1
        exact h5 b'
      have hc := (r.inv L m).busy_apart L.wf h3 b hne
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

/-- A transaction becomes due by Decide with the commit. -/
theorem due_new {n : ℕ} {q : Ag} {r₁ : Att Ag} {g : A} (h : ¬ Due (r.state n).conf q r₁ g)
    (h' : Due (r.state (n + 1)).conf q r₁ g) : r.label n = some (.loc r₁.by_ (.commit r₁ g)) := by
  unfold Due at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rcases h' with h' | ⟨y, h'⟩
  · rcases r.gained h1 h' id with ⟨μ, y, -, e, h3⟩ | ⟨l, D, N, hl, hf, hN⟩
    · simp only [PAtom.recd.injEq] at e; subst e; exact absurd h3 (h2 _)
    · cases hf <;> simp [toGuards, cancelHead, sendTo] at hN <;> (try split_ifs at hN) <;> (try simp at hN)
  · rcases r.gained (h2 y) h' id with ⟨μ, y, -, e, h3⟩ | ⟨l, D, N, hl, hf, hN⟩
    · exact absurd e (by simp)
    · cases hf <;> simp [toGuards, cancelHead, sendTo] at hN <;> (try split_ifs at hN) <;> (try simp at hN)
      case commit =>
        obtain ⟨-, -, rfl, rfl⟩ := hN
        exact hl

theorem finite_step {α : Type} {s s' : Set α} (hs : s.Finite)
    (h : ∀ a ∈ s', ∀ b ∈ s', a ∉ s → b ∉ s → a = b) : s'.Finite := by
  by_cases hex : ∃ a ∈ s', a ∉ s
  · obtain ⟨a, h1, h2⟩ := hex
    refine (hs.insert a).subset fun b hb => ?_
    by_cases h3 : b ∈ s
    · exact .inr h3
    · exact .inl (h b hb a h1 h3 h2)
  · push Not at hex
    exact hs.subset hex

/-- Finitely many transactions are due in a state of a run. -/
theorem due_finite (r : PRun S) (n : ℕ) : {y : Att Ag × A | ∃ q, Due (r.state n).conf q y.1 y.2}.Finite := by
  induction n with
  | zero =>
    refine Set.finite_empty.subset ?_
    rintro y ⟨q, h⟩
    simp [r.init, PState.initial, Due] at h
  | succ n ih =>
    refine finite_step ih ?_
    rintro y ⟨q, h⟩ z ⟨q', h'⟩ h0 h0'
    have e := (due_new (fun h => h0 ⟨_, h⟩) h).symm.trans (due_new (fun h => h0' ⟨_, h⟩) h')
    simp only [Option.some.injEq, PLabel.loc.injEq, Rule.commit.injEq] at e
    exact Prod.ext e.2.1 e.2.2

/-- What a transition does at an agent `q`, to the atoms of the contracts and to the transactions that are due: nothing; or
one more is due; or `q` takes one, that of an act `y` that it is a voter of, or a recipient of. -/
theorem due_step (L : Live S M Δ r T) (n : ℕ) (q : Ag) :
    ((r.at (n + 1) q).app = (r.at n q).app ∧
      ∀ z : Att Ag × A, Due (r.state (n + 1)).conf q z.1 z.2 ↔ Due (r.state n).conf q z.1 z.2) ∨
    ∃ y : Att Ag × A,
      ((r.at (n + 1) q).app = (r.at n q).app ∧ ¬ Due (r.state n).conf q y.1 y.2 ∧
        ∀ z : Att Ag × A, Due (r.state (n + 1)).conf q z.1 z.2 ↔ Due (r.state n).conf q z.1 z.2 ∨ z = y) ∨
      (((q ∈ S.voters y.2 ∧ Agreed (r.state n).conf q y.1 y.2 ∧
          (r.at (n + 1) q).app = S.put q (r.at n q).app y.2) ∨
        (q ∉ S.voters y.2 ∧ q ∈ S.parts y.2 ∧ Due (r.state n).conf q y.1 y.2 ∧
          (r.at (n + 1) q).app = (r.at n q).app ∪ S.add y.2 q (r.at n q).app)) ∧
        ∀ z : Att Ag × A, Due (r.state (n + 1)).conf q z.1 z.2 ↔ Due (r.state n).conf q z.1 z.2 ∧ z ≠ y) := by
  have I := r.inv L n
  by_cases hc : ∃ r₁ g, r.label n = some (.loc q (.closeCommit r₁ g))
  · obtain ⟨r₁, g, hl⟩ := hc
    obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
    refine .inr ⟨(r₁, g), .inr ⟨?_, ?_⟩⟩
    · have ht := taken_app L hl
      cases hf with
      | closeVoter h1 h2 h3 h4 h5 h6 => exact .inl ⟨h1, ⟨_, h5⟩, ht⟩
      | closeRecipient h1 h2 h3 =>
        exact .inr ⟨h2, h1, .inl h3, by rw [ht, L.hΔ.recipient_del g q _ h1 h2, Set.sdiff_empty]⟩
    · rintro ⟨r', g'⟩
      have hcm : .recd (.commit r₁ g) ∈ r.at n q := by cases hf <;> assumption
      have hns := (I.commit_rec _ _ _ hcm).2.2.2.2.2
      simp only [PRun.at] at hcm hns
      rw [he]
      cases hf <;> rw [due_upd (by simp)] <;> simp [Due] <;> grind
  by_cases hc' : ∃ r₁ g, r.label n = some (.loc q (.commit r₁ g))
  · obtain ⟨r₁, g, hl⟩ := hc'
    obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
    refine .inr ⟨(r₁, g), .inr ?_⟩
    cases hf with
    | @commit _ k a h1 h2 h3 =>
      have hown := I.own _ _ _ _ h3 rfl
      refine ⟨.inl ⟨I.asked_voter _ _ _ _ h1, ⟨_, h3⟩, ?_⟩, ?_⟩
      · ext b; simp only [PRun.at, he, mem_app, Sys.put, Set.mem_union, Set.mem_sdiff, mem_upd]; simp [clears]
      · rintro ⟨r', g'⟩
        have hnd : ∀ g', ¬ Due (r.state n).conf q ⟨q, k, a⟩ g' := fun g' hd => hown.2.2.1 (I.due hd).2.1
        have hnd := hnd g'
        rw [he, due_upd (by simp [clears])]
        simp only [Due] at hnd ⊢
        simp [clears]
        grind
  have happ : (r.at (n + 1) q).app = (r.at n q).app := by
    by_contra h
    rcases app_rule h with h | h
    · exact hc' h
    · exact hc h
  have keep : ∀ z : Att Ag × A, Due (r.state n).conf q z.1 z.2 → Due (r.state (n + 1)).conf q z.1 z.2 := fun z hz =>
    by_contra fun h => hc ⟨_, _, due_lost L hz h⟩
  by_cases hd : ∃ y : Att Ag × A, ¬ Due (r.state n).conf q y.1 y.2 ∧ Due (r.state (n + 1)).conf q y.1 y.2
  · obtain ⟨y, h1, h2⟩ := hd
    refine .inr ⟨y, .inl ⟨happ, h1, fun z => ⟨fun h => ?_, ?_⟩⟩⟩
    · refine or_iff_not_imp_left.2 fun h3 => ?_
      have e := (due_new h3 h).symm.trans (due_new h1 h2)
      simp only [Option.some.injEq, PLabel.loc.injEq, Rule.commit.injEq] at e
      exact Prod.ext e.2.1 e.2.2
    · rintro (h | rfl)
      · exact keep z h
      · exact h2
  · push Not at hd
    exact .inl ⟨happ, fun z => ⟨fun h => by_contra fun h3 => hd z h3 h, keep z⟩⟩

/-- The acts of attempts that `q` agreed to are ready at `q`, and no two of them conflict there. -/
theorem agreed_rdy (L : Live S M Δ r T) (n : ℕ) (q : Ag) {l : List (Att Ag × A)} (hn : l.Nodup)
    (h : ∀ y ∈ l, Agreed (r.state n).conf q y.1 y.2) :
    S.Rdy q (r.at n q).app (l.map Prod.snd) := by
  have I := r.inv L n
  obtain ⟨h1, h2⟩ := agreed_sound L.wf L.hΔ r q n
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
    exact h2 _ _ (h y hy)
  · intro g hg
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
    exact (I.agreed (h y hy)).2
  · refine List.pairwise_map.2 (hn.imp_of_mem fun {y z} hy hz hne => ?_)
    refine I.busy_apart L.wf (h y hy) (h z hz) fun e => hne (Prod.ext e ?_)
    exact I.atts_fun _ _ _ (I.agreed (h y hy)).1 (e ▸ (I.agreed (h z hz)).1)

/-- `c′_q` is what the transactions that are due at `q`, and that `q` is a voter of, produce one after the other, with
deliveries. -/
theorem sigma_puts_voters (L : Live S M Δ r T) (n : ℕ) (q : Ag) {l : List (Att Ag × A)} (hn : l.Nodup)
    (hl : ∀ y : Att Ag × A, y ∈ l ↔ Due (r.state n).conf q y.1 y.2 ∧ q ∈ S.voters y.2) :
    ∃ D ⊆ Δ q, sigmaConf S (r.state n).conf q = S.puts q (r.at n q).app (l.map Prod.snd) ∪ D := by
  have I := r.inv L n
  refine ⟨{a | ∃ r₁ g, Due (r.state n).conf q r₁ g ∧ q ∉ S.voters g ∧ a ∈ S.add g q (r.at n q).app}, ?_, ?_⟩
  · rintro a ⟨r₁, g, hd, hv, ha⟩
    exact (due_recipient L.hΔ I hd hv).2 _ ha
  · rw [due_puts L.wf L.hΔ I q hn fun y hy => ((hl y).1 hy).1]
    have k : ∀ r₁ g, Due (r.state n).conf q r₁ g → q ∉ S.voters g → ∀ a, a ∉ S.del g q (r.at n q).app :=
      fun r₁ g hd hv a => by rw [(due_recipient L.hΔ I hd hv).1]; exact id
    ext a
    simp only [sigmaConf, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Prod.exists]
    have hl' := fun r₁ g => hl (r₁, g)
    simp only at hl'
    simp only [hl']
    constructor
    · rintro (⟨h1, h2⟩ | ⟨r₁, g, h1, h2⟩)
      · exact .inl (.inl ⟨h1, fun ⟨r₁, g, h3, h4⟩ => h2 ⟨r₁, g, h3.1, h4⟩⟩)
      · by_cases hv : q ∈ S.voters g
        · exact .inl (.inr ⟨r₁, g, ⟨h1, hv⟩, h2⟩)
        · exact .inr ⟨r₁, g, h1, hv, h2⟩
    · rintro ((⟨h1, h2⟩ | ⟨r₁, g, h1, h2⟩) | ⟨r₁, g, h1, hv, h2⟩)
      · refine .inl ⟨h1, fun ⟨r₁, g, h3, h4⟩ => ?_⟩
        by_cases hv : q ∈ S.voters g
        · exact h2 ⟨r₁, g, ⟨h3, hv⟩, h4⟩
        · exact k _ _ h3 hv _ h4
      · exact .inr ⟨r₁, g, h1.1, h2⟩
      · exact .inr ⟨r₁, g, h1, h2⟩

/-- "From `c′_m` in `u₀`, `a` is true at `m` after each of them": the transactions that are due at `q`, and that `q` is a
voter of, in two lists.  The first has those that were due in state `N` too, and `F` is true after them, and after each of the
second list. -/
structure Lined (r : PRun S) (q : Ag) (F : Set Atom → Prop) (N n : ℕ) (old new : List (Att Ag × A)) : Prop where
  nodup : (old ++ new).Nodup
  mem : ∀ y : Att Ag × A, y ∈ old ++ new ↔ Due (r.state n).conf q y.1 y.2 ∧ q ∈ S.voters y.2
  due : ∀ y ∈ old, ∀ j, N ≤ j → j ≤ n → Due (r.state j).conf q y.1 y.2
  along : S.Along q F (S.puts q (r.at n q).app (old.map Prod.snd)) (new.map Prod.snd)

/-- Of two neighbours that are exchanged, and of one that `q` takes: each transition keeps such lists. -/
theorem Lined.step (L : Live S M Δ r T) {q : Ag} {F : Set Atom → Prop} (hF : S.Skips q F) {N n : ℕ} (hN : N ≤ n)
    (up : ∀ n ≥ N, ∀ s D, S.isLocal s → D.Finite → D ⊆ Δ q → D ⊆ sigmaConf S (r.state n).conf q → F s → F (s ∪ D))
    (down : ∀ n ≥ N, ∀ s D, D ⊆ Δ q → sigmaConf S (r.state n).conf q = s ∪ D → F s)
    {old new : List (Att Ag × A)} (h : Lined r q F N n old new) : ∃ old' new', Lined r q F N (n + 1) old' new' := by
  obtain ⟨hn, hm, ho, ha⟩ := h
  have I := r.inv L n
  have hag : ∀ y ∈ old ++ new, Agreed (r.state n).conf q y.1 y.2 := fun y hy =>
    I.due_rec ((hm y).1 hy).1 ((hm y).1 hy).2
  rcases due_step L n q with ⟨e, hd⟩ | ⟨y, ⟨e, hny, hd⟩ | ⟨⟨hv, hb, e⟩ | ⟨hv, hp, hdy, e⟩, hd⟩⟩
  · -- nothing changes
    refine ⟨old, new, hn, fun z => by rw [hm, hd], fun z hz j h1 h2 => ?_, by rw [e]; exact ha⟩
    rcases Nat.lt_or_ge j (n + 1) with h3 | h3
    · exact ho z hz j h1 (by omega)
    · obtain rfl : j = n + 1 := by omega
      exact (hd z).2 (ho z hz n hN le_rfl)
  · -- one more is due
    have ho' : ∀ z ∈ old, ∀ j, N ≤ j → j ≤ n + 1 → Due (r.state j).conf q z.1 z.2 := by
      intro z hz j h1 h2
      rcases Nat.lt_or_ge j (n + 1) with h3 | h3
      · exact ho z hz j h1 (by omega)
      · obtain rfl : j = n + 1 := by omega
        exact (hd z).2 (.inl (ho z hz n hN le_rfl))
    by_cases hv : q ∈ S.voters y.2
    · have hn' : (old ++ (new ++ [y])).Nodup := by
        rw [← List.append_assoc]
        refine List.nodup_append.2 ⟨hn, List.nodup_singleton _, ?_⟩
        rintro z hz _ hw rfl
        rw [List.mem_singleton.1 hw] at hz
        exact hny ((hm y).1 hz).1
      have hm' : ∀ z : Att Ag × A, z ∈ old ++ (new ++ [y]) ↔ Due (r.state (n + 1)).conf q z.1 z.2 ∧ q ∈ S.voters z.2 := by
        intro z
        rw [← List.append_assoc, List.mem_append, hm, hd, List.mem_singleton, or_and_right]
        exact or_congr Iff.rfl ⟨fun h => ⟨h, h ▸ hv⟩, fun h => h.1⟩
      refine ⟨old, new ++ [y], hn', hm', ho', ?_⟩
      obtain ⟨D, hD, h1⟩ := sigma_puts_voters L (n + 1) q hn' hm'
      rw [List.map_append, List.map_singleton]
      rw [e] at h1 ⊢
      refine Sys.along_snoc ha (down (n + 1) (by omega) _ D hD ?_)
      rw [h1, ← Sys.puts_append]; simp
    · refine ⟨old, new, hn, fun z => ?_, ho', by rw [e]; exact ha⟩
      rw [hm, hd, or_and_right]
      exact ⟨.inl, fun h => h.resolve_right fun h => hv (h.1 ▸ h.2)⟩
  · -- `q` takes the transaction of an act that it is a voter of
    have hg : ∀ z ∈ old ++ new, z ≠ y → q ∈ S.voters z.2 ∧ ¬ S.conflict z.2 y.2 q := by
      intro z hz hne
      refine ⟨((hm z).1 hz).2, I.busy_apart L.wf (hag z hz) hb fun e => hne (Prod.ext e ?_)⟩
      exact I.atts_fun _ _ _ (I.agreed (hag z hz)).1 (e ▸ (I.agreed hb).1)
    by_cases hyo : y ∈ old
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hyo
      have hp : (l₁ ++ y :: l₂).Perm (y :: (l₁ ++ l₂)) := List.perm_middle
      have hn2 : (y :: (l₁ ++ l₂ ++ new)).Nodup := ((hp.append_right new).nodup_iff).1 hn
      have hmm : ∀ z, z ∈ l₁ ++ y :: l₂ ++ new ↔ z = y ∨ z ∈ l₁ ++ l₂ ++ new := fun z =>
        ((hp.append_right new).mem_iff).trans List.mem_cons
      have hny := (List.nodup_cons.1 hn2).1
      refine ⟨l₁ ++ l₂, new, (List.nodup_cons.1 hn2).2, fun z => ?_, fun z hz j h1 h2 => ?_, ?_⟩
      · rw [hd, and_right_comm, ← hm, hmm]
        exact ⟨fun h => ⟨.inr h, fun e => hny (e ▸ h)⟩, fun h => h.1.resolve_left h.2⟩
      · have hzo : z ∈ l₁ ++ y :: l₂ := hp.mem_iff.2 (.tail _ hz)
        rcases Nat.lt_or_ge j (n + 1) with h3 | h3
        · exact ho z hzo j h1 (by omega)
        · obtain rfl : j = n + 1 := by omega
          exact (hd z).2 ⟨ho z hzo n hN le_rfl, fun e => hny (e ▸ List.mem_append_left _ hz)⟩
      · have hr := (agreed_rdy L n q (List.nodup_append.1 hn).1 fun z hz => hag z (List.mem_append_left _ hz)).apart
        have e2 := L.wf.puts_perm (hp.map Prod.snd) hr (r.at n q).app
        rw [e2] at ha
        rw [e]
        exact ha
    · -- it is in the second list, or it is one more, by Decide of `q`, and it is taken before the others
      obtain ⟨l₁, l₂, hyn, hdu, hr, ha⟩ : ∃ l₁ l₂ : List (Att Ag × A), y ∉ old ++ (l₁ ++ l₂) ∧
          (old ++ (l₁ ++ l₂)).Nodup ∧ (∀ z ∈ old ++ (l₁ ++ y :: l₂), Agreed (r.state n).conf q z.1 z.2) ∧
          (∀ z : Att Ag × A, z ∈ old ++ (l₁ ++ l₂) ↔ (Due (r.state n).conf q z.1 z.2 ∧ z ≠ y) ∧ q ∈ S.voters z.2) ∧
          S.Along q F (S.puts q (r.at n q).app (old.map Prod.snd)) ((l₁ ++ y :: l₂).map Prod.snd) := by
        by_cases hyw : y ∈ new
        · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hyw
          have hp : (old ++ (l₁ ++ y :: l₂)).Perm (y :: (old ++ (l₁ ++ l₂))) := by
            rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle
          have hn2 := (hp.nodup_iff).1 hn
          have hny := (List.nodup_cons.1 hn2).1
          refine ⟨l₁, l₂, hny, (List.nodup_cons.1 hn2).2, hag, fun z => ?_, ha⟩
          rw [and_right_comm, ← hm, hp.mem_iff, List.mem_cons]
          exact ⟨fun h => ⟨.inr h, fun e => hny (e ▸ h)⟩, fun h => h.1.resolve_left h.2⟩
        · have hny : y ∉ old ++ new := fun h => (List.mem_append.1 h).elim hyo hyw
          have hmz : ∀ z : Att Ag × A, z ∈ old ++ new ↔ (Due (r.state n).conf q z.1 z.2 ∧ z ≠ y) ∧ q ∈ S.voters z.2 := by
            intro z
            rw [and_right_comm, ← hm]
            exact ⟨fun h => ⟨h, fun e => hny (e ▸ h)⟩, fun h => h.1⟩
          refine ⟨new, [], by simpa using hny, by simpa using hn, ?_, by simpa using hmz, ?_⟩
          · intro z hz
            rw [← List.append_assoc] at hz
            rcases List.mem_append.1 hz with hz | hz
            · exact hag z hz
            · rw [List.mem_singleton.1 hz]; exact hb
          · obtain ⟨D, hD, h1⟩ := sigma_puts_voters L (n + 1) q hn fun z => by rw [hmz, hd]
            rw [List.map_append, List.map_singleton]
            refine Sys.along_snoc ha (down (n + 1) (by omega) _ D hD ?_)
            rw [h1, e, Sys.puts_append, ← Sys.puts_append _ (old.map Prod.snd), ← List.map_append,
              L.wf.puts_comm hv (l := (old ++ new).map Prod.snd) (fun k hk => ?_)]
            · rfl
            · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hk
              exact hg z hz fun e => hny (e ▸ hz)
      obtain ⟨hmz, ha⟩ := ha
      have hp : (old ++ (l₁ ++ y :: l₂)).Perm (y :: (old ++ (l₁ ++ l₂))) := by
        rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle
      have hrd := agreed_rdy L n q (hp.nodup_iff.2 (List.nodup_cons.2 ⟨hyn, hdu⟩)) hr
      rw [List.map_append] at hrd
      have hrd := (hrd.append L.wf).2
      refine ⟨old, l₁ ++ l₂, hdu, fun z => by rw [hmz, hd], fun z hz j h1 h2 => ?_, ?_⟩
      · rcases Nat.lt_or_ge j (n + 1) with h3 | h3
        · exact ho z hz j h1 (by omega)
        · obtain rfl : j = n + 1 := by omega
          exact (hd z).2 ⟨ho z hz n hN le_rfl, fun e => hyo (e ▸ hz)⟩
      · rw [e, L.wf.puts_comm hv fun k hk => ?_]
        · rw [List.map_append, List.map_cons] at hrd ha
          rw [List.map_append]
          exact ha.take L.wf hF hrd
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hk
          exact hg z (List.mem_append_left _ hz) fun e => hyo (e ▸ hz)
  · -- `q` takes the transaction of an act that it is a recipient of: deliveries
    have hA := L.hΔ.recipient_add y.2 q (r.at n q).app hp hv
    have hr := (agreed_rdy L n q hn hag)
    rw [List.map_append] at hr
    obtain ⟨hr1, hr2⟩ := hr.append L.wf
    have hyn : ∀ z : Att Ag × A, q ∈ S.voters z.2 → z ≠ y := fun z hz e => hv (e ▸ hz)
    refine ⟨old, new, hn, fun z => ?_, fun z hz j h1 h2 => ?_, ?_⟩
    · rw [hm, hd]
      exact ⟨fun h => ⟨⟨h.1, hyn z h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · rcases Nat.lt_or_ge j (n + 1) with h3 | h3
      · exact ho z hz j h1 (by omega)
      · obtain rfl : j = n + 1 := by omega
        exact (hd z).2 ⟨ho z hz n hN le_rfl, hyn z ((hm z).1 (List.mem_append_left _ hz)).2⟩
    · rw [e, Sys.puts_union L.hΔ hr1.apart.1 hA]
      intro l₁ l₂ e'
      rw [e'] at hr2
      rw [Sys.puts_union L.hΔ (hr2.append L.wf).1.apart.1 hA]
      refine up n hN _ _ ((hr2.append L.wf).1.puts L.wf).1
        (L.wf.add_finite _ _ _ (L.wf.local_finite _ hr.sound.1)) hA (fun a h1 => .inr ⟨y.1, y.2, ?_, h1⟩) (ha l₁ l₂ e')
      exact hdy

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

/-- "We show that each such atom `a` comes to be true at `m`, with the values of `g`, in the local state of `m`,
and stays so."  Its truth in a local state is `F`, which depends only on the atoms in `K`.  From the state `N` on, `F` is true
in `c′_q`, and in each set that has the same atoms but some deliveries. -/
theorem atom_comes (L : Live S M Δ r T) {K : Set Atom} {F : Set Atom → Prop}
    (hc : ∀ g₁ s, q ∈ S.parts g₁ → ∀ d ∈ K, d ∈ S.changes g₁ q s → S.conflict g₁ g q) (hF : S.Skips q F)
    (hK : ∀ s s', (∀ d ∈ K, d ∈ s ↔ d ∈ s') → (F s ↔ F s'))
    {N : ℕ}
    (up : ∀ n ≥ N, ∀ s D, S.isLocal s → D.Finite → D ⊆ Δ q → D ⊆ sigmaConf S (r.state n).conf q → F s → F (s ∪ D))
    (down : ∀ n ≥ N, ∀ s D, D ⊆ Δ q → sigmaConf S (r.state n).conf q = s ∪ D → F s) :
    Ev fun n => F (r.at n q).app := by
  have hfin : {y : Att Ag × A | Due (r.state N).conf q y.1 y.2 ∧ q ∈ S.voters y.2}.Finite :=
    (due_finite r N).subset fun y hy => ⟨q, hy.1⟩
  -- the lists, in each state from `N` on
  have key : ∀ n ≥ N, ∃ old new, Lined r q F N n old new := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hm : ∀ y : Att Ag × A, y ∈ hfin.toFinset.toList ↔ Due (r.state N).conf q y.1 y.2 ∧ q ∈ S.voters y.2 := by
        intro y; simp
      have hn : hfin.toFinset.toList.Nodup := Finset.nodup_toList _
      refine ⟨hfin.toFinset.toList, [], by simpa using hn, by simpa using hm, fun y hy j h1 h2 => ?_, ?_⟩
      · obtain rfl : j = N := by omega
        exact ((hm y).1 hy).1
      · intro l₁ l₂ e
        obtain ⟨rfl, -⟩ : l₁ = [] ∧ l₂ = [] := by simpa using e.symm
        obtain ⟨D, hD, h1⟩ := sigma_puts_voters L N q hn hm
        exact down N le_rfl _ D hD h1
    | succ n hn ih =>
      obtain ⟨old, new, h⟩ := ih
      exact h.step L hF hn up down
  -- each that was due in `N` and conflicts with `g` was taken
  have hend : Ev fun n => ∀ y ∈ {y : Att Ag × A | Due (r.state N).conf q y.1 y.2 ∧ q ∈ S.voters y.2},
      S.conflict y.2 g q → ∃ j, N ≤ j ∧ j ≤ n ∧ ¬ Due (r.state j).conf q y.1 y.2 := by
    refine Ev.all hfin fun y _ => ?_
    by_cases h : S.conflict y.2 g q
    · have := hdue y.1 y.2 h
      unfold Ev at this
      push Not at this
      obtain ⟨j, h1, h2⟩ := this N
      exact ⟨j, fun n hn _ => ⟨j, h1, hn, h2⟩⟩
    · exact ⟨0, fun n _ h' => absurd h' h⟩
  obtain ⟨m, hm, hend⟩ := hend.from N
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨old, new, h⟩ := key n (by omega)
  have h1 := h.along [] _ rfl
  refine (hK _ _ (Sys.puts_keeps (fun k hk s d hd hd' => ?_) _)).1 h1
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
  have hv := ((h.mem y).1 (List.mem_append_left _ hy)).2
  obtain ⟨j, h2, h3, h4⟩ := hend n hn y ⟨h.due y hy N le_rfl (by omega), hv⟩
    (hc y.2 s (L.wf.voters_parts _ hv) d hd hd')
  exact h4 (h.due y hy j h2 h3)

/-- Of a primitive atom, given by the set `a` of the atoms that make it true. -/
theorem prim_comes (L : Live S M Δ r T) {a : Set Atom}
    (hc : ∀ g₁ s, q ∈ S.parts g₁ → ∀ d ∈ a, d ∈ S.changes g₁ q s → S.conflict g₁ g q)
    (hF : S.Skips q fun s => ∃ d ∈ a, d ∈ s) (ht : Ev fun n => ∃ d ∈ a, d ∈ sigmaConf S (r.state n).conf q) :
    Ev fun n => ∃ d ∈ a, d ∈ (r.at n q).app := by
  obtain ⟨N, ht⟩ := ht
  by_cases hd : ∃ n ≥ N, ∃ d ∈ a, d ∈ Δ q ∧ d ∈ sigmaConf S (r.state n).conf q
  · obtain ⟨n, -, d, h1, h2, h3⟩ := hd
    obtain ⟨m, -, h4⟩ := delivery_comes hdue L (fun g₁ s hp h => hc g₁ s hp d h1 h) h3
    exact ⟨m, fun n hn => ⟨d, h1, delivery_stays L hn h2 h4⟩⟩
  push Not at hd
  refine atom_comes hdue L hc hF (N := N) ?_ ?_ ?_
  · intro s s' h
    exact exists_congr fun d => and_congr_right fun hd => h d hd
  · rintro _ - s D - - - - ⟨d, h1, h2⟩
    exact ⟨d, h1, .inl h2⟩
  · intro n hn s D hD e
    obtain ⟨d, h1, h2⟩ := ht n hn
    refine ⟨d, h1, ?_⟩
    have h3 := hd n hn d h1
    rw [e] at h2 h3
    exact h2.resolve_right fun h => h3 (hD h) h2

/-- Of any other literal, given by its truth `F` in a local state, which depends only on the atoms in `K`. -/
theorem comp_comes (L : Live S M Δ r T) {K : Set Atom} {F : Set Atom → Prop}
    (hc : ∀ g₁ s, q ∈ S.parts g₁ → ∀ d ∈ K, d ∈ S.changes g₁ q s → S.conflict g₁ g q) (hs : S.Skips q F)
    (hK : ∀ s s', (∀ d ∈ K, d ∈ s ↔ d ∈ s') → (F s ↔ F s'))
    (hF : ∀ s, S.isLocal s → ∀ d ∈ Δ q, (F (s ∪ {d}) → F s) ∧ ∀ s', d ∈ s' → F s' → F s → F (s ∪ {d}))
    (ht : Ev fun n => F (sigmaConf S (r.state n).conf q)) : Ev fun n => F (r.at n q).app := by
  obtain ⟨N, ht⟩ := ht
  have hloc : ∀ s D, D.Finite → D ⊆ Δ q → S.isLocal s → (F (s ∪ D) → F s) ∧
      ∀ s', D ⊆ s' → F s' → F s → F (s ∪ D) := by
    intro s D hf hD hl
    refine (hf.union_induct (I := fun t => S.isLocal t ∧ (F t → F s) ∧ ∀ s', D ⊆ s' → F s' → F s → F t)
      (fun t _ _ ht d hd => ?_) ⟨hl, id, fun _ _ _ h => h⟩).2
    obtain ⟨h1, h2, h3⟩ := ht
    obtain ⟨h4, h5⟩ := hF t h1 d (hD hd)
    exact ⟨L.wf.local_loose t h1 d (L.hΔ.loose q d (hD hd)), fun h => h2 (h4 h),
      fun s' h6 h7 h8 => h5 s' (h6 hd) h7 (h3 s' h6 h7 h8)⟩
  refine atom_comes hdue L hc hs hK (N := N)
    (fun n hn s D hl hf hD hs h => (hloc s D hf hD hl).2 _ hs (ht n hn) h) fun n hn s D hD e => ?_
  have hl := sigma_local L.wf L.hΔ (r.reach n) q
  have h1 := ht n hn
  rw [e] at hl h1
  exact (hloc s D ((L.wf.local_finite _ hl).subset Set.subset_union_right) hD
    (L.wf.local_subset _ _ hl Set.subset_union_left)).1 h1

/-- "(e) The run `r₀` has a suffix `r₁` in each state of which `B_q` holds in the local state of each voter `q` of `g`." -/
theorem cond_comes (L : Live S M Δ r T) (I : Lits S Δ) (hq : q ∈ S.voters g)
    (hr : Ev fun n => S.cond g q (sigmaConf S (r.state n).conf q)) : Ev fun n => S.cond g q (r.at n q).app := by
  have h1 : Ev fun n => ∀ a ∈ I.prims g q, ∃ d ∈ a, d ∈ (r.at n q).app :=
    Ev.all (I.prims_finite g q) fun a ha => prim_comes hdue L (I.prim_conflict g q hq a ha)
      (I.prim_skips g q hq a ha) (hr.mono fun n h => ((I.cond_iff g q _ hq).1 h).1 a ha)
  have h2 : Ev fun n => ∀ c ∈ I.comps g q, c.2 (r.at n q).app :=
    Ev.all (I.comps_finite g q) fun c hc => comp_comes hdue L (I.comp_conflict g q hq c hc)
      (I.comp_skips g q hq c hc) (I.comp_only g q c hc) (I.comp_delivery g q hq c hc)
      (hr.mono fun n h => ((I.cond_iff g q _ hq).1 h).2 c hc)
  exact (h1.and h2).mono fun n h => (I.cond_iff g q _ hq).2 h

end

end Grassroots.IVMAT
