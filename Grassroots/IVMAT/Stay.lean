/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the lemma
from which Lemma (Termination) follows, of a set `X` of acts in place of those that `S` holds in the run.
Source: EShapiro2/IVMAT, commit 3547faa, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Proposals

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {X : Set A}

/-- "`g` has a proposal, or an attempt in the record of one agent that is not in `S`, that is there in every
state of a suffix of `r`". -/
def Lasts (r : PRun S) (T : Set Ag) (g : A) : Prop :=
  (∃ p k, Ev fun n => ∃ a, .prop k a g ∈ r.at n p) ∨ ∃ m ∉ T, ∃ r₁, Ev fun n => .recd (.att r₁ g) ∈ r.at n m

/-- The properties of the acts that `S` holds in the run that the proof of Lemma (Termination) uses, of a set
`X` of acts (`holding_holds`).
Difference: representation.  Decision 122. -/
structure Holding (r : PRun S) (T : Set Ag) (X : Set A) : Prop where
  /-- "Let an act `g` conflict, at a voter of `g` that is not in `S`, with an act of the set.  The set has `g`
  if `g` has a proposal, or an attempt in the record of one agent that is not in `S`, that is there in every
  state of a suffix of `r`." -/
  lasts : ∀ g g' q, g ∉ X → Lasts r T g → q ∈ S.voters g → q ∉ T → S.conflict g' g q → g' ∉ X
  /-- "It has each act with a voter in `S` and with an attempt to which one agent that is not in `S` agreed in
  every state of a suffix of `r`." -/
  agreed : ∀ m ∉ T, ∀ r₁ g, Ev (fun n => .busy r₁ ∈ r.at n m ∧ .recd (.att r₁ g) ∈ r.at n m) →
    g ∉ X → ∀ v ∈ S.voters g, v ∉ T

/-- The statement of Lemma (Termination), of the proposal `k` of `p`, whose act is not in `X`.  1. "The
proposal `Z` has finitely many attempts."  2. "No attempt of `Z` is in the record of an agent that is
not in `S` in every state of a suffix of `r`."  3. It is not idle in every state of a suffix, if `p`
is not in `S`.  With 1 and 2, "`Z` ends" (`ends`). -/
def Stays (r : PRun S) (T : Set Ag) (X : Set A) (k : ℕ) (p : Ag) : Prop :=
  ∀ g, ActOf r p k g → g ∉ X →
    (∃ B, ∀ n a g', ((⟨p, k, a⟩ : Att Ag), g') ∈ (r.hist n).atts → a ≤ B) ∧
    (∀ m ∉ T, ∀ a, ¬ Ev (fun n => .recd (.att ⟨p, k, a⟩ g) ∈ r.at n m)) ∧
    (p ∉ T → ¬ Ev (fun n => (∃ a, .prop k a g ∈ r.at n p) ∧
      ∀ a g', .recd (.att ⟨p, k, a⟩ g') ∉ r.at n p))

/-- (o) of the proof: "Each voter of `g` that is not in `S` comes to have no proposal that is older than `Z`, and
no attempt of such a proposal in its record, of an act that conflicts with `g` at it, and this stays so." -/
theorem older_leave [Finite Ag] (L : Live S M Δ r T) {k : ℕ} {p : Ag}
    (ih : ∀ k' p', (k' < k ∨ k' = k ∧ p' < p) → Stays r T X k' p') {g : A} {q : Ag}
    (hg : ∀ g', S.conflict g' g q → g' ∉ X) (hT : q ∉ T) (b : ℕ) :
    Ev fun n => First S g q (r.at n q) ⟨p, k, b⟩ := by
  have key : ∀ k' p', (k' < k ∨ k' = k ∧ p' < p) →
      Ev fun n => (∀ a g', S.conflict g' g q → .recd (.att ⟨p', k', a⟩ g') ∉ r.at n q) ∧
        (p' = q → ∀ a g', S.conflict g' g q → .prop k' a g' ∉ r.at n q) := by
    intro k' p' hz
    by_cases hex : ∃ g', ActOf r p' k' g' ∧ S.conflict g' g q
    · obtain ⟨g', hact, hq'⟩ := hex
      have hg' := hg g' hq'
      obtain ⟨⟨B, hB⟩, h2, h3⟩ := ih k' p' hz g' hact hg'
      have none : Ev fun n => ∀ a g', .recd (.att ⟨p', k', a⟩ g') ∉ r.at n q := by
        refine (Ev.all (Set.finite_le_nat B) (P := fun a n => .recd (.att ⟨p', k', a⟩ g') ∉ r.at n q)
          fun a _ => (r.rec_ends L q _ _).resolve_left (h2 q hT a)).mono ?_
        intro n hn a g'' hh
        have hat := ((r.inv L n).rec_att _ _ _ hh).1
        have e := ActOf.unique L (r.atts_act L hat) hact
        subst e
        exact hn a (hB _ _ _ hat) hh
      by_cases hpq : p' = q
      · subst hpq
        rcases r.prop_ends L hact with h | h
        · exact absurd (h.and none) (h3 hT)
        · exact (none.and h).mono fun n h => ⟨fun a g' _ => h.1 a g', fun _ a g' _ => h.2 a g'⟩
      · exact none.mono fun n h => ⟨fun a g' _ => h a g', fun h => absurd h hpq⟩
    · push Not at hex
      refine ⟨0, fun n _ => ⟨fun a g' hc hh => ?_, ?_⟩⟩
      · have I := (r.inv L n).rec_att _ _ _ hh
        exact hex _ (r.atts_act L I.1) hc
      · rintro rfl a g' hc hh
        exact hex _ ⟨n, a, hh⟩ hc
  have all := Ev.all (Set.finite_le_nat k) fun k' _ => Ev.all (Set.finite_univ (α := Ag))
    (P := fun p' n => (k' < k ∨ k' = k ∧ p' < p) →
      (∀ a g', S.conflict g' g q → .recd (.att ⟨p', k', a⟩ g') ∉ r.at n q) ∧ (p' = q → ∀ a g', S.conflict g' g q → .prop k' a g' ∉ r.at n q))
    fun p' _ => by
      by_cases hz : k' < k ∨ k' = k ∧ p' < p
      · exact (key k' p' hz).mono fun n h _ => h
      · exact ⟨0, fun _ _ h => absurd h hz⟩
  have le : ∀ {k' p'}, (k' < k ∨ k' = k ∧ p' < p) → k' ≤ k := fun h => by omega
  refine all.mono fun n hn => ⟨?_, ?_⟩
  · rintro ⟨p', k', a⟩ g' hh hc ho
    exact (hn k' (le ho) p' trivial ho).1 a g' hc hh
  · intro k' a g' hh hc ho
    exact (hn k' (le ho) q trivial ho).2 rfl a g' hc hh

/-- An attempt that no agent wounds has no wound. -/
theorem no_wound (L : Live S M Δ r T) {r₁ : Att Ag} {N : ℕ} (h0 : ∀ g, (r₁, g) ∉ (r.hist N).atts)
    (hno : ∀ n ≥ N, ∀ x, r.label n ≠ some (.loc x (.wound r₁))) :
    ∀ n ≥ N, ∀ x y, .recd (.wound r₁ y) ∉ r.at n x ∧ ∀ z, .send (.wound r₁ y) z ∉ r.at n x := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro x y
    refine ⟨fun h => ?_, fun z h => ?_⟩
    · obtain ⟨g, h⟩ := (r.msgs L N).wound_rec _ _ _ h; exact h0 _ h
    · obtain ⟨g, h⟩ := (r.msgs L N).wound_send_att _ _ _ _ h; exact h0 _ h
  | succ n hn ih =>
    intro x y
    have new : ∀ l D N, r.label n = some (.loc x l) → Fires S x (r.at n x) l D N →
        .recd (.wound r₁ y) ∉ N ∧ ∀ z, .send (.wound r₁ y) z ∉ N := by
      intro l D N hl hf
      have := hno n hn x
      cases hf <;> simp
      case wound => grind
    refine ⟨fun h => ?_, fun z h => ?_⟩
    · rcases r.gained (ih x y).1 h id with ⟨μ, w, -, e, h1⟩ | ⟨l, D, N, hl, hf, hN⟩
      · simp only [PAtom.recd.injEq] at e; subst e; exact (ih w y).2 _ h1
      · exact (new _ _ _ hl hf).1 hN
    · rcases r.gained ((ih x y).2 z) h id with ⟨μ, w, -, e, h1⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · exact (new _ _ _ hl hf).2 z hN

/-- Lemma (Termination), item 1. -/
theorem attempts_bounded [Finite Ag] (L : Live S M Δ r T) (hX : Holding r T X) {k : ℕ} {p : Ag}
    (ih : ∀ k' p', (k' < k ∨ k' = k ∧ p' < p) → Stays r T X k' p') {g : A} (hact : ActOf r p k g)
    (hg : g ∉ X) : ∃ B, ∀ n a g', ((⟨p, k, a⟩ : Att Ag), g') ∈ (r.hist n).atts → a ≤ B := by
  obtain ⟨Ns, hs⟩ := L.correct.stops
  rcases r.prop_ends L hact with hpr | ⟨N, hno⟩
  swap
  · -- the proposal ends, and has no attempt after that
    obtain ⟨B, hB⟩ := r.atts_bound L N
    have Q : ∀ n ≥ N, ∀ b g', ((⟨p, k, b⟩ : Att Ag), g') ∈ (r.hist n).atts → b ≤ B := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun b g' h => hB _ _ h
      | succ n hn ih2 =>
        intro b g' h
        rcases r.atts_new L h with h | ⟨b', -, h2, -⟩
        · exact ih2 _ _ h
        · exact absurd h2 (hno n hn _ _)
    exact ⟨B, fun n b g' h => Q (max n N) (le_max_right _ _) b g' ((r.hist_mono (le_max_left _ _)).1 h)⟩
  have hl : Lasts r T g := .inl ⟨p, k, hpr⟩
  have ho : Ev fun n => ∀ q ∈ {q | q ∈ S.voters g ∧ q ∉ T}, First S g q (r.at n q) ⟨p, k, 1⟩ :=
    Ev.all (Set.toFinite _) fun q hq => older_leave L ih (fun g' hc => hX.lasts _ _ _ hg hl hq.1 hq.2 hc) hq.2 1
  obtain ⟨N, hN, ho⟩ := (ho.and hpr).from Ns
  obtain ⟨B, hB⟩ := r.atts_bound L N
  -- no attempt of the proposal is wounded from here on
  have nw : ∀ n ≥ N, ∀ a x, r.label n ≠ some (.loc x (.wound ⟨p, k, a⟩)) := by
    intro n hn a x hl
    have hxT : x ∉ T := hs n (le_trans hN hn) _ hl x rfl
    obtain ⟨D, N', hf, -⟩ := r.at_loc hl
    have I := r.inv L n
    cases hf with
    | wound h1 h4 h2 h3 =>
      obtain ⟨h5, h6, -⟩ := I.rec_att _ _ _ h4
      have e := ActOf.unique L (r.atts_act L h5) hact
      subst e
      obtain ⟨f1, f2⟩ := (ho n hn).1 x ⟨h6, hxT⟩
      rcases h3 with ⟨r', g', -, h7, h8, h9⟩ | ⟨k', a', g', h7, h8, h9⟩
      · exact f1 _ _ h7 h9 h8
      · exact f2 _ _ _ h7 h9 h8
  obtain ⟨a, hp⟩ := (ho N le_rfl).2
  have wn := no_wound L (r₁ := ⟨p, k, a + 1⟩) (N := N) (by
    intro g' h
    have := ((r.inv L N).atts_prop _ _ _ _ h hp).1
    simp only at this; omega) (fun n hn x => nw n hn _ x)
  have Q : ∀ n ≥ N, (∀ b g', .prop k b g' ∈ r.at n p → b ≤ a + 1 ∧
      (b = a + 1 → .busy ⟨p, k, a + 1⟩ ∈ r.at n p)) ∧
      ∀ b g', ((⟨p, k, b⟩ : Att Ag), g') ∈ (r.hist n).atts → b ≤ max B (a + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨fun b g' h => ?_, fun b g' h => le_trans (hB _ _ h) (le_max_left _ _)⟩
      have := ((r.inv L N).prop_unique _ _ _ _ _ _ h hp).1
      omega
    | succ n hn ih2 =>
      obtain ⟨q1, q2⟩ := ih2
      have I := r.inv L n
      constructor
      · intro b g' h
        by_cases h1 : .prop k b g' ∈ r.at n p
        · obtain ⟨q3, q4⟩ := q1 b g' h1
          refine ⟨q3, fun e => ?_⟩
          by_contra h2
          have h3 := q4 e
          rcases r.lost h3 h2 with ⟨μ, y, -, e⟩ | ⟨l, D, N', hl, -, -⟩
          · exact absurd e (by simp)
          · obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
            have w := fun y => (wn n hn p y).1
            simp only [PRun.at, he, mem_upd] at h2 h
            have pu := I.prop_unique p k
            subst e
            have ke := I.att_ext
            cases hf <;> simp at h2 h <;> grind
        · rcases r.gained h1 h id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N', hl, -, -⟩
          · exact absurd e (by simp)
          · obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
            have h2 := h
            simp only [PRun.at, he, mem_upd] at h2
            have h3 := h2.resolve_right (by simp)
            have h4 := h3.2.resolve_left (fun h => h1 h.1)
            cases hf <;> simp at h4
            case propose => omega
            case attempt hp' _ _ hfr _ =>
              obtain ⟨rfl, rfl, rfl⟩ := h4
              obtain ⟨q3, q4⟩ := q1 _ _ hp'
              have : ¬ _ = a + 1 := fun e => by
                obtain ⟨g₂, h5, -⟩ := I.busy_rec _ _ (q4 e)
                have h6 := I.rec_att _ _ _ h5
                have e2 := ActOf.unique L (r.atts_act L h6.1) ⟨n, _, hp'⟩
                subst e2
                exact hfr _ _ (q4 e) h5 (L.wf.conflict_refl h6.2.1)
              refine ⟨by omega, fun e => ?_⟩
              rw [PRun.at, he, mem_upd]
              rw [e]
              simp
      · intro b g' h
        rcases r.atts_new L h with h | ⟨b', h1, h2, h3⟩
        · exact q2 _ _ h
        · simp only at h1 h2 h3
          obtain ⟨q3, q4⟩ := q1 _ _ h2
          have : ¬ b' = a + 1 := fun e => by
            obtain ⟨g₂, h5, -⟩ := I.busy_rec _ _ (q4 e)
            have h6 := I.rec_att _ _ _ h5
            have e2 := ActOf.unique L (r.atts_act L h6.1) ⟨n, _, h2⟩
            subst e2
            exact h3 _ _ (q4 e) h5 (L.wf.conflict_refl h6.2.1)
          exact le_trans (by omega) (le_max_right _ _)
  refine ⟨max B (a + 1), fun n b g' h => ?_⟩
  exact (Q (max n N) (le_max_right _ _)).2 b g' ((r.hist_mono (le_max_left _ _)).1 h)

/-- "Each other voter votes on `y`, and each vote arrives at `p`, by (a)": an attempt of voters that did not stop is not undecided for ever, if no voter has it in
its record for ever without agreeing to it for ever. -/
theorem not_undecided [Finite Ag] (L : Live S M Δ r T) {r₁ : Att Ag} {g : A} {n₀ : ℕ}
    (hat : (r₁, g) ∈ (r.hist n₀).atts) (hT : ∀ v ∈ S.voters g, v ∉ T)
    (hno : ∀ x ∈ S.voters g, Ev (fun n => .recd (.att r₁ g) ∈ r.at n x) →
      Ev (fun n => .busy r₁ ∈ r.at n x)) :
    ∃ n, r₁ ∈ (r.hist n).com ∨ r₁ ∈ (r.hist n).abt := by
  by_contra hu
  push Not at hu
  have hp : r₁.by_ ∉ T := hT _ ((r.inv L n₀).atts_voter _ _ hat)
  have ats := fun {n} (hn : n ≥ n₀) => (r.hist_mono hn).1 hat
  -- the votes stay in the record of the proposer
  have und : ∀ m ≥ n₀, .recd (.att r₁ g) ∈ r.at m r₁.by_ := fun m hm =>
    ((r.msgs L m).undecided _ _ (ats hm) (hu m).1 (hu m).2).1
  have votes : ∀ μ : Msg Ag A, (∃ y, μ = .yes r₁ g y ∨ μ = .no r₁ g y ∨ μ = .unwilling r₁ y) →
      ∀ m ≥ n₀, .recd μ ∈ r.at m r₁.by_ → ∀ n ≥ m, .recd μ ∈ r.at n r₁.by_ := by
    intro μ hμ m hm h n hn
    rcases r.stays_or_lost h n hn with h | ⟨j, h1, h2, h3, h4⟩
    · exact h
    · exfalso
      rcases r.lost h3 h4 with ⟨μ', y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
      · exact absurd e (by simp)
      · have h5 := und j (by omega)
        have h6 : r₁ ∉ (r.hist (j + 1)).com ∧ r₁ ∉ (r.hist (j + 1)).abt := hu _
        simp only [PRun.hist, hl] at h6
        cases hf <;> simp at hD <;> simp only [Hist.after] at h6 <;> grind
  have none : ∀ m ≥ n₀, ∀ y, .recd (.no r₁ g y) ∉ r.at m r₁.by_ ∧
      .recd (.unwilling r₁ y) ∉ r.at m r₁.by_ := by
    intro m hm y
    constructor <;> intro h
    · obtain ⟨n, -, h1⟩ := decided L (ats hm) hp (.inr (.inl ⟨y, h⟩))
      exact h1.elim (hu n).1 (hu n).2
    · obtain ⟨n, -, h1⟩ := decided L (ats hm) hp (.inr (.inr (.inl ⟨y, h⟩)))
      exact h1.elim (hu n).1 (hu n).2
  have each : ∀ x ∈ {x | x ∈ S.voters g ∧ x ≠ r₁.by_}, Ev fun n => .recd (.yes r₁ g x) ∈ r.at n r₁.by_ := by
    rintro x ⟨hx, hne⟩
    have hxT := hT x hx
    -- a vote that is cast arrives
    have cast : ∀ m ≥ n₀, ¬ .send (.att r₁ g) x ∈ r.at m r₁.by_ →
        ¬ (.recd (.att r₁ g) ∈ r.at m x ∧ .busy r₁ ∉ r.at m x) →
        Ev fun n => .recd (.yes r₁ g x) ∈ r.at n r₁.by_ := by
      intro m hm h1 h2
      have arr : ∀ μ, .send μ r₁.by_ ∈ r.at m x → ∃ m' ≥ m, .recd μ ∈ r.at m' r₁.by_ :=
        fun μ h => L.correct.arrives L.wf M h hxT hp
      rcases (r.msgs L m).votes _ _ _ (ats hm) (hu m).1 (hu m).2 hx hne with
        h | h | h | h | h | h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact ⟨m, votes _ ⟨x, .inl rfl⟩ m hm h⟩
      · obtain ⟨m', hm', h⟩ := arr _ h
        exact ⟨m', votes _ ⟨x, .inl rfl⟩ m' (by omega) h⟩
      · exact absurd h (none m hm x).1
      · obtain ⟨m', hm', h⟩ := arr _ h
        exact absurd h (none m' (by omega) x).1
      · exact absurd h (none m hm x).2
      · obtain ⟨m', hm', h⟩ := arr _ h
        exact absurd h (none m' (by omega) x).2
    -- the attempt arrives
    obtain ⟨m, hm, h1⟩ : ∃ m ≥ n₀, .send (.att r₁ g) x ∉ r.at m r₁.by_ := by
      by_contra h
      push Not at h
      obtain ⟨m, hm, h1⟩ := L.correct.arrives L.wf M (h n₀ le_rfl) hp hxT
      exact ((r.msgs L m).send_att _ _ _ _ (h m hm)).2.1 h1
    have h1' : ∀ m' ≥ m, .send (.att r₁ g) x ∉ r.at m' r₁.by_ := by
      intro m' hm'
      induction m', hm' using Nat.le_induction with
      | base => exact h1
      | succ m' hm' ih =>
        intro h
        rcases r.gained ih h id with ⟨μ, w, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
        · exact absurd e (by simp)
        · cases hf <;> simp at hN
          case attempt hp' _ _ _ _ =>
            obtain ⟨-, -, e, -⟩ := hN
            have := (r.inv L m').atts_prop r₁ g
            rw [e] at this
            have h2 := ats (n := m') (by omega)
            rw [e] at h2
            have := (this _ _ h2 hp').1
            simp only at this
            omega
    rcases r.rec_ends L x r₁ g with h2 | ⟨N, h2⟩
    · obtain ⟨N, h3⟩ := hno x hx h2
      exact cast (max N m) (le_trans hm (le_max_right _ _)) (h1' _ (le_max_right _ _))
        (fun h => h.2 (h3 _ (le_max_left _ _)))
    · exact cast (max N m) (le_trans hm (le_max_right _ _)) (h1' _ (le_max_right _ _))
        (fun h => h2 _ (le_max_left _ _) h.1)
  obtain ⟨N, hN, h⟩ := (Ev.all (Set.toFinite _) each).from n₀
  obtain ⟨n, -, h1⟩ := decided L (ats hN) hp (.inl fun y hy hne => h N le_rfl y ⟨hy, hne⟩)
  exact h1.elim (hu n).1 (hu n).2

/-- The case of item 2 in which the agent `m` agrees for ever to one attempt, of an act that conflicts with `g` there: it is of the
proposal, and is the attempt that is in the record. -/
theorem agreed_ever [Finite Ag] (L : Live S M Δ r T) (hX : Holding r T X) {k : ℕ} {p : Ag}
    (ih : ∀ k' p', (k' < k ∨ k' = k ∧ p' < p) → Stays r T X k' p') {g : A} (hact : ActOf r p k g)
    (hg : g ∉ X) (hl : Lasts r T g) {m : Ag} (hm : m ∉ T) (hv : m ∈ S.voters g)
    (hw : Ev fun n => (∃ a, .recd (.att ⟨p, k, a⟩ g) ∈ r.at n m) ∨ ∃ a, m = p ∧ .prop k a g ∈ r.at n m)
    {y : Att Ag} (hy : Ev fun n => .busy y ∈ r.at n m)
    (hc : ∃ n g', .recd (.att y g') ∈ r.at n m ∧ S.conflict g' g m) :
    y.by_ = p ∧ y.num = k ∧ (∃ N, (y, g) ∈ (r.hist N).atts) ∧ (∀ v ∈ S.voters g, v ∉ T) ∧
      Ev (fun n => .recd (.att y g) ∈ r.at n m) ∧ ∀ n, y ∉ (r.hist n).com ∧ y ∉ (r.hist n).abt := by
  obtain ⟨N, hy⟩ := hy
  obtain ⟨g', h1, -⟩ := (r.inv L N).busy_rec _ _ (hy N le_rfl)
  obtain ⟨hat, hv', -⟩ := (r.inv L N).rec_att _ _ _ h1
  have ats := fun {n} (hn : n ≥ N) => (r.hist_mono hn).1 hat
  have hrec : ∀ n ≥ N, .recd (.att y g') ∈ r.at n m := by
    intro n hn
    obtain ⟨g'', h2, -⟩ := (r.inv L n).busy_rec _ _ (hy n hn)
    have e := (r.inv L n).atts_fun _ _ _ ((r.inv L n).rec_att _ _ _ h2).1 (ats hn)
    exact e ▸ h2
  have hcg : S.conflict g' g m := by
    obtain ⟨n, g'', h2, h3⟩ := hc
    have e := ActOf.unique L (r.atts_act L ((r.inv L n).rec_att _ _ _ h2).1) (r.atts_act L hat)
    exact e ▸ h3
  have hg' := hX.lasts _ _ _ hg hl hv hm hcg
  have hT := hX.agreed m hm y g' ⟨N, fun n hn => ⟨hy n hn, hrec n hn⟩⟩ hg'
  have hact' := r.atts_act L hat
  have hyT := hT _ (hact'.voter L)
  have und : ∀ n, y ∉ (r.hist n).com ∧ y ∉ (r.hist n).abt := by
    intro n
    by_contra h
    have h : y ∈ (r.hist n).com ∨ y ∈ (r.hist n).abt := by tauto
    have h' : y ∈ (r.hist (max n N)).com ∨ y ∈ (r.hist (max n N)).abt :=
      h.imp (fun h => (r.hist_mono (le_max_left _ _)).2.1 h)
        fun h => (r.hist_mono (le_max_left _ _)).2.2 h
    obtain ⟨n', hn', G⟩ := decided_gone L (ats (le_max_right n N)) h' hv' hyT hm
    exact G.2.1 _ (hrec n' (le_trans (le_max_right _ _) hn'))
  have hnold : ¬ (y.num < k ∨ y.num = k ∧ y.by_ < p) := fun h =>
    (ih _ _ h g' hact' hg').2.1 m hm y.try_ ⟨N, hrec⟩
  by_cases hsame : y.num = k ∧ y.by_ = p
  · obtain ⟨rfl, rfl⟩ := hsame
    have e := ActOf.unique L hact' hact
    subst e
    exact ⟨rfl, rfl, ⟨N, hat⟩, hT, ⟨N, hrec⟩, und⟩
  · -- the attempt is younger, so `m` wounds it, and it is decided
    exfalso
    have hyoung : ∀ b, (⟨p, k, b⟩ : Att Ag).Older y := by
      intro b
      rcases lt_trichotomy y.num k with h | h | h
      · exact absurd (.inl h) hnold
      · rcases lt_trichotomy y.by_ p with h' | h' | h'
        · exact absurd (.inr ⟨h, h'⟩) hnold
        · exact absurd ⟨h, h'⟩ hsame
        · exact .inr ⟨h.symm, h'⟩
      · exact .inl h
    obtain ⟨N', hN', hw⟩ := hw.from N
    have wounded : ∃ n ≥ N', .recd (.wound y m) ∈ r.at n m := by
      by_contra hno
      push Not at hno
      obtain ⟨n, hn, -, l, hl, hc⟩ := L.correct.leads (.wound m y) (fun _ => True) (n := N') trivial
        (fun _ _ _ _ => trivial) (by
          intro n hn _
          have hj := (r.jn L n _ _ (hrec n (by omega))).1
          refine r.enabled_loc (l := .wound y) hm hj (.wound (hy n (by omega)) (hrec n (by omega)) (hno n hn) ?_) rfl
          rcases hw n hn with ⟨a, h⟩ | ⟨a, rfl, h⟩
          · exact .inl ⟨_, _, ((r.inv L n).rec_att _ _ _ h).2.1, h, hyoung _, L.wf.conflict_symm _ _ _ hcg⟩
          · exact .inr ⟨_, _, _, h, hyoung _, L.wf.conflict_symm _ _ _ hcg⟩)
      cases l <;> simp [PLabel.cls] at hc
      case loc x l =>
        cases l <;> simp [Rule.cls] at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨D, N₂, hf, he, -⟩ := r.at_loc hl
        refine hno (n + 1) (by omega) ?_
        cases hf
        rw [PRun.at, he, mem_upd]; simp
    obtain ⟨n, hn, h2⟩ := wounded
    have hn' : n ≥ N := by omega
    have : ∃ n ≥ N, .recd (.wound y m) ∈ r.at n y.by_ := by
      by_cases hne : m = y.by_
      · exact ⟨n, hn', hne ▸ h2⟩
      · rcases (r.msgs L n).wounded _ _ _ (ats hn') (und n).1 (und n).2 h2 hne with h | h
        · obtain ⟨n', hn'', h⟩ := L.correct.arrives L.wf M h hm hyT
          exact ⟨n', by omega, h⟩
        · exact ⟨n, hn', h⟩
    obtain ⟨n, hn, h3⟩ := this
    obtain ⟨n', -, h4⟩ := decided L (ats hn) hyT (.inr (.inr (.inr ⟨m, h3⟩)))
    exact h4.elim (und n').1 (und n').2

/-- The case of item 2 in which the agent `m` agrees for ever to no attempt of an act that conflicts with `g`
there: "`r` has a state from which `m` is free for `g`". -/
theorem free_ever [Finite Ag] (L : Live S M Δ r T) (hX : Holding r T X) {k : ℕ} {p : Ag}
    (ih : ∀ k' p', (k' < k ∨ k' = k ∧ p' < p) → Stays r T X k' p') {g : A} (hact : ActOf r p k g)
    (hg : g ∉ X) (hl : Lasts r T g) {m : Ag} (hm : m ∉ T) (hv : m ∈ S.voters g)
    (hw : Ev fun n => (∃ a, .recd (.att ⟨p, k, a⟩ g) ∈ r.at n m) ∨ ∃ a, m = p ∧ .prop k a g ∈ r.at n m)
    (hy : ∀ y, (∃ n g', .recd (.att y g') ∈ r.at n m ∧ S.conflict g' g m) → ¬ Ev fun n => .busy y ∈ r.at n m) :
    Ev fun n => Free S g m (r.at n m) := by
  obtain ⟨B, hB⟩ := attempts_bounded L hX ih hact hg
  have hy' := fun y h => (r.busy_ends L m y).resolve_left (hy y h)
  have none : Ev fun n => ∀ a, .busy ⟨p, k, a⟩ ∉ r.at n m := by
    refine (Ev.all (Set.finite_le_nat B) (P := fun a n => .busy ⟨p, k, a⟩ ∉ r.at n m)
      fun a _ => ?_).mono fun n hn a hh => ?_
    · by_contra h
      obtain ⟨N, h1⟩ := (r.busy_ends L m ⟨p, k, a⟩).resolve_right h
      obtain ⟨g', h2, -⟩ := (r.inv L N).busy_rec _ _ (h1 N le_rfl)
      have h3 := (r.inv L N).rec_att _ _ _ h2
      have e := ActOf.unique L (r.atts_act L h3.1) hact
      subst e
      exact hy _ ⟨N, _, h2, L.wf.conflict_refl hv⟩ ⟨N, h1⟩
    · obtain ⟨g', h1, -⟩ := (r.inv L n).busy_rec _ _ hh
      exact hn a (hB _ _ _ ((r.inv L n).rec_att _ _ _ h1).1) hh
  obtain ⟨N, h⟩ := (none.and hw).and
    (older_leave L ih (fun g' hc => hX.lasts _ _ _ hg hl hv hm hc) hm 1)
  -- it comes to agree to no attempt of such an act
  have keep : ∀ n ≥ N, ∀ y g', S.conflict g' g m → .busy y ∉ r.at n m →
      ¬ (.busy y ∈ r.at (n + 1) m ∧ .recd (.att y g') ∈ r.at (n + 1) m) := by
    rintro n hn y g' hc h1 ⟨h2, h2'⟩
    obtain ⟨g'', -, ⟨f1, f2⟩, h4, h4'⟩ := r.busy_new L h1 h2
    have e := (r.inv L (n + 1)).atts_fun _ _ _ ((r.inv L (n + 1)).rec_att _ _ _ h4').1
      ((r.inv L (n + 1)).rec_att _ _ _ h2').1
    subst e
    obtain ⟨⟨h5, h6⟩, h7, h8⟩ := h n hn
    have hnold : ¬ y.Older (⟨p, k, 1⟩ : Att Ag) := by
      rcases h4 with h4 | ⟨rfl, a, h4⟩
      · exact h7 _ _ h4 hc
      · exact h8 _ _ _ h4 hc
    have hc' := L.wf.conflict_symm _ _ _ hc
    have hnyoung : ¬ (⟨p, k, 1⟩ : Att Ag).Older y := by
      rcases h6 with ⟨a, h6⟩ | ⟨a, rfl, h6⟩
      · exact f1 ⟨p, k, a⟩ _ h6 hc'
      · exact f2 _ _ _ h6 hc'
    have hsame : y.num = k ∧ y.by_ = p := by
      rcases lt_trichotomy y.num k with h | h | h
      · exact absurd (.inl h) hnold
      · rcases lt_trichotomy y.by_ p with h' | h' | h'
        · exact absurd (.inr ⟨h, h'⟩) hnold
        · exact ⟨h, h'⟩
        · exact absurd (.inr ⟨h.symm, h'⟩) hnyoung
      · exact absurd (.inl h) hnyoung
    obtain ⟨rfl, rfl⟩ := hsame
    exact (h (n + 1) (by omega)).1.1 _ h2
  have keep' : ∀ n ≥ N, ∀ y g', S.conflict g' g m → .busy y ∉ r.at n m → ∀ n' ≥ n,
      ¬ (.busy y ∈ r.at n' m ∧ .recd (.att y g') ∈ r.at n' m) := by
    intro n hn y g' hc h1 n' hn'
    induction n', hn' using Nat.le_induction with
    | base => exact fun h => h1 h.1
    | succ n' hn' ih2 =>
      rintro ⟨h2, h3⟩
      by_cases h4 : .busy y ∈ r.at n' m
      · obtain ⟨g'', h5, -⟩ := (r.inv L n').busy_rec _ _ h4
        have e := (r.inv L (n' + 1)).atts_fun _ _ _
          ((r.hist_mono (Nat.le_succ n')).1 ((r.inv L n').rec_att _ _ _ h5).1)
          ((r.inv L (n' + 1)).rec_att _ _ _ h3).1
        exact ih2 ⟨h4, e ▸ h5⟩
      · exact keep n' (by omega) y g' hc h4 ⟨h2, h3⟩
  -- the attempts that it agreed to are finitely many
  obtain ⟨N', hN', h1⟩ := (Ev.all (r.busy_finite L.wf N m)
    (P := fun y n => (∃ n g', .recd (.att y g') ∈ r.at n m ∧ S.conflict g' g m) → .busy y ∉ r.at n m)
    fun y _ => by
      by_cases hc : ∃ n g', .recd (.att y g') ∈ r.at n m ∧ S.conflict g' g m
      · exact (hy' y hc).mono fun n h _ => h
      · exact ⟨0, fun _ _ h => absurd h hc⟩).from N
  refine ⟨N', fun n hn y g' h2 h3 hc => ?_⟩
  by_cases h4 : .busy y ∈ r.at N m
  · exact h1 n hn y h4 ⟨n, g', h3, hc⟩ h2
  · exact keep' N le_rfl y g' hc h4 n (by omega) ⟨h2, h3⟩

/-- What is in the record, or is idle, for ever at a free agent that did not stop is voted on, or
is attempted or dropped. -/
theorem free_not [Finite Ag] (L : Live S M Δ r T) (hX : Holding r T X) {k : ℕ} {p : Ag}
    (ih : ∀ k' p', (k' < k ∨ k' = k ∧ p' < p) → Stays r T X k' p') {g : A} (hact : ActOf r p k g)
    (hg : g ∉ X) (hl : Lasts r T g) {m : Ag} (hm : m ∉ T) (hfree : Ev fun n => Free S g m (r.at n m)) :
    (∀ a, ¬ Ev fun n => .recd (.att ⟨p, k, a⟩ g) ∈ r.at n m) ∧
      ¬ (m = p ∧ Ev fun n => ∃ a, .prop k a g ∈ r.at n m) := by
  constructor
  · intro a hrec
    obtain ⟨N₀, h0⟩ := id hrec
    obtain ⟨hat, hv, -⟩ := (r.inv L N₀).rec_att _ _ _ (h0 N₀ le_rfl)
    obtain ⟨N, h⟩ := (hrec.and hfree).and (older_leave L ih (fun g' hc => hX.lasts _ _ _ hg hl hv hm hc) hm a)
    have hne : m ≠ p := by
      rintro rfl
      obtain ⟨⟨h1, h2⟩, -⟩ := h N le_rfl
      obtain ⟨h3, -, h4⟩ := (r.inv L N).rec_att _ _ _ h1
      exact h2 _ _ ((r.msgs L N).undecided _ _ h3 (h4 rfl).1 (h4 rfl).2).2.1 h1 (L.wf.conflict_refl hv)
    refine L.correct.fair ⟨.vote m ⟨p, k, a⟩, N, by simp, fun n hn => ?_, fun n hn l hl hc => ?_⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h n hn
      have hj := (r.jn L n _ _ h1).1
      by_cases hw : m ∈ S.guards g ∧ .willing (S.vol g) ∉ r.at n m
      · exact r.enabled_loc (l := .voteUnwilling ⟨p, k, a⟩) hm hj
          (.voteUnwilling hw.1 hne h1 hw.2 h2) rfl
      · have hw' : m ∈ S.guards g → .willing (S.vol g) ∈ r.at n m :=
          fun hh => by_contra fun h' => hw ⟨hh, h'⟩
        by_cases hc : S.cond g m (r.at n m).app
        · exact r.enabled_loc (l := .voteYes ⟨p, k, a⟩) hm hj (.voteYes hv hne h1 hw' hc h2 h3) rfl
        · exact r.enabled_loc (l := .voteNo ⟨p, k, a⟩) hm hj (.voteNo hv hne h1 hw' hc h2 h3) rfl
    · obtain ⟨⟨h1, h2⟩, h3⟩ := h (n + 1) (by omega)
      cases l <;> simp [PLabel.cls] at hc
      case loc x l =>
        have I := r.inv L n
        obtain ⟨⟨h4, -⟩, -⟩ := h n hn
        have key : ∀ g', .recd (.att ⟨p, k, a⟩ g') ∈ r.at n m → g' = g := fun g' hh =>
          I.atts_fun _ _ _ (I.rec_att _ _ _ hh).1 (I.rec_att _ _ _ h4).1
        cases l <;> simp [Rule.cls] at hc <;> obtain ⟨rfl, rfl⟩ := hc <;>
          obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl <;>
          simp only [PRun.at, he] at h1 h2 <;> rw [mem_upd] at h1 <;> cases hf
        case voteYes => exact h2 ⟨p, k, a⟩ g (by rw [mem_upd]; simp) (by rw [mem_upd]; simp; exact h4) (L.wf.conflict_refl hv)
        all_goals simp at h1; grind
  · rintro ⟨rfl, hprop⟩
    obtain ⟨N, h⟩ := (hprop.and hfree).and
      ((older_leave L ih (fun g' hc => hX.lasts _ _ _ hg hl (hact.voter L) hm hc) hm 1))
    refine L.correct.fair ⟨.proposal m k, N, by simp, fun n hn => ?_, fun n hn l hl hc => ?_⟩
    · obtain ⟨⟨⟨a, h1⟩, h2⟩, h3⟩ := h n hn
      have hj := (r.jn L n _ _ h1).1
      by_cases hw : m ∈ S.guards g ∧ .willing (S.vol g) ∉ r.at n m
      · exact r.enabled_loc (l := .drop k) hm hj (.dropUnwilling h1 hw.1 hw.2 h2) rfl
      · have hw' : m ∈ S.guards g → .willing (S.vol g) ∈ r.at n m :=
          fun hh => by_contra fun h' => hw ⟨hh, h'⟩
        by_cases hc : S.cond g m (r.at n m).app
        · exact r.enabled_loc (l := .attempt k) hm hj (.attempt h1 hw' hc h2 h3) rfl
        · exact r.enabled_loc (l := .drop k) hm hj (.dropNo h1 hw' hc h2 h3) rfl
    · obtain ⟨⟨⟨a', h1⟩, h2⟩, h3⟩ := h (n + 1) (by omega)
      obtain ⟨⟨⟨a, h4⟩, -⟩, -⟩ := h n hn
      cases l <;> simp [PLabel.cls] at hc
      case loc x l =>
        have I := r.inv L n
        have key := fun a' g' hh => I.prop_unique m k a' g' a g hh h4
        cases l <;> simp [Rule.cls] at hc <;> obtain ⟨rfl, rfl⟩ := hc <;>
          obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl <;>
          simp only [PRun.at, he] at h1 h2 <;> rw [mem_upd] at h1 <;> cases hf
        case attempt hp' _ =>
          obtain ⟨rfl, rfl⟩ := key _ _ hp'
          exact h2 _ _ (by rw [mem_upd]; exact .inl ⟨rfl, .inr (.inl (.inr (.inl rfl)))⟩)
            (by rw [mem_upd]; exact .inl ⟨rfl, .inr (.inl (.inl rfl))⟩) (L.wf.conflict_refl (hact.voter L))
        all_goals simp at h1; grind

/-- Lemma (Termination). -/
theorem stays [Finite Ag] (L : Live S M Δ r T) (hX : Holding r T X) (k : ℕ) (p : Ag) :
    Stays r T X k p := by
  induction k using Nat.strong_induction_on generalizing p with
  | _ k ih1 =>
    induction p using WellFoundedLT.induction with
    | _ p ih2 =>
      have ih : ∀ k' p', (k' < k ∨ k' = k ∧ p' < p) → Stays r T X k' p' := by
        rintro k' p' (h | ⟨rfl, h⟩)
        · exact ih1 k' h p'
        · exact ih2 p' h
      intro g hact hg
      -- an agent that has an attempt in its record for ever agrees to it for ever
      have one : ∀ m ∉ T, ∀ a, Ev (fun n => .recd (.att ⟨p, k, a⟩ g) ∈ r.at n m) →
          Ev (fun n => .busy ⟨p, k, a⟩ ∈ r.at n m) ∧ (∀ v ∈ S.voters g, v ∉ T) := by
        intro m hm a hrec
        obtain ⟨N₀, h0⟩ := id hrec
        obtain ⟨hat, hv, -⟩ := (r.inv L N₀).rec_att _ _ _ (h0 N₀ le_rfl)
        have hw := hrec.mono (Q := fun n => (∃ a, .recd (.att ⟨p, k, a⟩ g) ∈ r.at n m) ∨
          ∃ a, m = p ∧ .prop k a g ∈ r.at n m) fun n h => .inl ⟨a, h⟩
        have hl : Lasts r T g := .inr ⟨m, hm, _, hrec⟩
        by_cases hy : ∃ y, (∃ n g', .recd (.att y g') ∈ r.at n m ∧ S.conflict g' g m) ∧ Ev fun n => .busy y ∈ r.at n m
        · obtain ⟨⟨p', k', b⟩, hc, hy⟩ := hy
          obtain ⟨e1, e2, ⟨N, h1⟩, h2, h3, h4⟩ := agreed_ever L hX ih hact hg hl hm hv hw hy hc
          simp only at e1 e2
          subst e1; subst e2
          refine ⟨?_, h2⟩
          -- of the two attempts one was decided, and is gone
          by_cases hd : ∃ n ≥ N₀, (⟨p', k', a⟩ : Att Ag) ∈ (r.hist n).com ∨ ⟨p', k', a⟩ ∈ (r.hist n).abt
          · exfalso
            obtain ⟨n, hn, hd⟩ := hd
            obtain ⟨n', hn', G⟩ := decided_gone L ((r.hist_mono hn).1 hat) hd hv
              (h2 _ (hact.voter L)) hm
            exact G.2.1 _ (h0 n' (by omega))
          · push Not at hd
            have h5 := (r.msgs L (max N N₀)).undecided _ _ ((r.hist_mono (le_max_left _ _)).1 h1)
              (h4 _).1 (h4 _).2
            have h6 := (r.msgs L (max N N₀)).undecided _ _ ((r.hist_mono (le_max_right _ _)).1 hat)
              (hd _ (le_max_right _ _)).1 (hd _ (le_max_right _ _)).2
            have e : (⟨p', k', b⟩ : Att Ag) = ⟨p', k', a⟩ := by_contra fun hne =>
              (r.inv L _).busy_apart _ _ _ _ _ h5.2.1 h5.1 h6.2.1 h6.1 hne (L.wf.conflict_refl (hact.voter L))
            exact e ▸ hy
        · push Not at hy
          exact absurd hrec ((free_not L hX ih hact hg hl hm (free_ever L hX ih hact hg hl hm hv hw hy)).1 a)
      refine ⟨attempts_bounded L hX ih hact hg, fun m hm a hrec => ?_, fun hp hidle => ?_⟩
      · obtain ⟨hb, hT⟩ := one m hm a hrec
        obtain ⟨N₀, h0⟩ := id hrec
        obtain ⟨hat, hv, -⟩ := (r.inv L N₀).rec_att _ _ _ (h0 N₀ le_rfl)
        obtain ⟨n, hd⟩ := not_undecided L hat hT fun x hx h => (one x (hT x hx) a h).1
        have hd' := hd.imp (fun h => (r.hist_mono (le_max_left n N₀)).2.1 h)
          fun h => (r.hist_mono (le_max_left n N₀)).2.2 h
        obtain ⟨n', hn', G⟩ := decided_gone L ((r.hist_mono (le_max_right n N₀)).1 hat) hd' hv
          (hT _ (hact.voter L)) hm
        exact G.2.1 _ (h0 n' (by omega))
      · have hprop := hidle.mono (Q := fun n => ∃ a, .prop k a g ∈ r.at n p) fun n h => h.1
        have hw := hidle.mono (Q := fun n => (∃ a, .recd (.att ⟨p, k, a⟩ g) ∈ r.at n p) ∨
          ∃ a, p = p ∧ .prop k a g ∈ r.at n p) fun n h => .inr (h.1.imp fun a h => ⟨rfl, h⟩)
        have hl : Lasts r T g := .inl ⟨p, k, hprop⟩
        by_cases hy : ∃ y, (∃ n g', .recd (.att y g') ∈ r.at n p ∧ S.conflict g' g p) ∧ Ev fun n => .busy y ∈ r.at n p
        · obtain ⟨⟨p', k', b⟩, hc, hy⟩ := hy
          obtain ⟨e1, e2, -, -, h3, -⟩ := agreed_ever L hX ih hact hg hl hp (hact.voter L) hw hy hc
          simp only at e1 e2
          subst e1; subst e2
          obtain ⟨N, h⟩ := h3.and hidle
          exact (h N le_rfl).2.2 _ _ (h N le_rfl).1
        · push Not at hy
          exact (free_not L hX ih hact hg hl hp (free_ever L hX ih hact hg hl hp (hact.voter L) hw hy)).2
            ⟨rfl, hprop⟩

end Grassroots.IVMAT
