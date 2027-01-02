/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): Lemma (Delivery),
Definitions (Holds) and (Free), and Lemma (Termination).
Source: EShapiro2/IVMAT, commit 59d396a, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Waiting

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-! ## Transactions that are due -/

/-- Lemma (Delivery), with stopped agents: it "holds of a transaction, of an attempt by an agent that is not in `S`, that
is due at an agent `m` that is not in `S`".  Without them it is `delivery_correct`.
Difference: none.  Decision 242. -/
theorem delivery (L : Live S M Δ r T) {n : ℕ} {q : Ag} {e : Att Ag} {g : A} (hp : e.by_ ∉ T)
    (hq : q ∉ T) (h : Due (r.state n).conf q e g) :
    ∃ m ≥ n, r.label m = some (.loc q (.closeCommit e g)) := by
  obtain ⟨m, hm, h1⟩ : ∃ m ≥ n, .recd (.commit e g) ∈ r.at m q := by
    rcases h with h | ⟨y, h⟩
    · exact ⟨n, le_rfl, h⟩
    · obtain rfl := ((r.inv L n).commit_send _ _ _ _ h).1
      exact L.correct.arrives L.wf M h hp hq
  obtain ⟨k, hk, hl, -⟩ := commit_closed L hq h1
  exact ⟨k, by omega, hl⟩

/-- A transaction that an agent took is not due at it later. -/
theorem taken (L : Live S M Δ r T) {n : ℕ} {q : Ag} {e : Att Ag} {g : A}
    (hl : r.label n = some (.loc q (.closeCommit e g))) : ∀ m > n, ¬ Due (r.state m).conf q e g := by
  obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
  have I := r.inv L n
  have hrec : .recd (.commit e g) ∈ r.at n q := by cases hf <;> assumption
  obtain ⟨-, hcom, -, -, -, h5⟩ := I.commit_rec _ _ _ hrec
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rintro (h | ⟨y, h⟩)
    · rw [he, mem_upd] at h
      cases hf <;> simp at h
    · rw [he, mem_upd] at h
      have := h5 y
      cases hf <;> simp at h <;> grind
  | succ m hm ih =>
    have hc := (r.hist_mono (n := m) (show n ≤ m from by omega)).2.1 hcom
    have K := r.inv L m
    unfold Due at ih ⊢
    push Not at ih ⊢
    constructor
    · intro h2
      rcases r.gained ih.1 h2 id with ⟨μ, y, -, e, h3⟩ | ⟨l, D, N, hl, hf, hN⟩
      · simp only [PAtom.recd.injEq] at e; subst e; exact ih.2 _ h3
      · cases hf <;> simp [toGuards, cancelHead, sendTo] at hN <;> (try split_ifs at hN) <;> (try simp at hN)
    · intro y h2
      rcases r.gained (ih.2 y) h2 id with ⟨μ, y, -, e, h3⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · cases hf <;> simp [toGuards, cancelHead, sendTo] at hN <;> (try split_ifs at hN) <;> (try simp at hN)
        case commit h3 _ h4 _ _ =>
          obtain ⟨-, -, rfl, rfl⟩ := hN
          exact (K.own _ _ _ _ h4 rfl).2.2.1 hc

/-! ## The acts that the stopped agents hold in a run -/

/-- "The acts that `S` holds in `r` are the least set of acts of `𝒢` over `P` with three properties.  It has each act with
an attempt, by an agent in `S`, to which an agent that is not in `S` agreed in every state of a suffix of `r`.  It has each
act with a transaction, of an attempt by an agent in `S`, that is due at an agent that is not in `S` in every state of a
suffix of `r`.  Let an act `g` conflict, at a voter of `g` that is not in `S`, with an act of the set.  The set has `g` if
an attempt of `g` is in line at an agent that is not in `S` in every state of a suffix of `r`."
Difference: none. -/
inductive Holds (r : PRun S) (T : Set Ag) : A → Prop
  | agreed {m e g} : e.by_ ∈ T → m ∉ T → Ev (fun n => Agreed (r.state n).conf m e g) → Holds r T g
  | due {m e g} : e.by_ ∈ T → m ∉ T → Ev (fun n => Due (r.state n).conf m e g) → Holds r T g
  | waits {g g' q x e} : Holds r T g' → q ∈ S.voters g → q ∉ T → S.conflict g' g q → x ∉ T →
      Ev (fun n => ∃ k, .line e g k ∈ r.at n x) → Holds r T g

/-- "An act of `𝒢` over `P` is free in `r` if none of its voters is in `S` and it conflicts at none of them with an act
that `S` holds in `r`."
Difference: none. -/
def FreeIn (r : PRun S) (T : Set Ag) (g : A) : Prop :=
  (∀ v ∈ S.voters g, v ∉ T) ∧ ∀ v ∈ S.voters g, ∀ g', S.conflict g' g v → ¬ Holds r T g'

/-- "correct with `S` stopped" (Definition Correct with Stopped Agents).
Difference: representation.  Decision 242. -/
structure PRun.CorrectWith (r : PRun S) (T : Set Ag) : Prop where
  stops : ∃ N, ∀ n ≥ N, ∀ l, r.label n = some l → ∀ x ∈ l.agents S, x ∉ T
  /-- "it has no suffix in every state of which some liveness class is enabled apart from `S` and in which no transition
  of that class is taken, other than a class of item 2 or of item 6 of Definition (Equivalent Acts), of an act with a voter
  in `S`" -/
  fair : ∀ κ N, (∀ n ≥ N, EnabledApart S T κ (r.state n)) →
    (∀ n ≥ N, ∀ l, r.label n = some l → ¬ InCls S κ l) → ∃ g, κ.act = some g ∧ ∃ v ∈ S.voters g, v ∈ T
  /-- "each attempt of an act with a voter in `S`, by an agent that is not in `S`, ends" -/
  ends : ∀ e g, e.by_ ∉ T → (∃ v ∈ S.voters g, v ∈ T) → ∀ n y, .sent e y ∈ r.at n e.by_ →
    .asked e.num e.try_ g ∈ r.at n e.by_ → ∃ m ≥ n, ∀ z, .sent e z ∉ r.at m e.by_
  /-- "each act that is free in `r`, and that `σ(r)` takes finitely many times, is given up in `r` finitely many times":
  `σ(r)` takes an act by each Decide of `r` with the commit. -/
  given : ∀ g, FreeIn r T g → (Ev fun n => ∀ x e, r.label n ≠ some (.loc x (.commit e g))) →
    Ev fun n => ∀ l, r.label n = some l → ¬ GivesUp g l

theorem PRun.CorrectWith.near (h : r.CorrectWith T) : r.NearCorrect T :=
  ⟨h.stops, fun κ N _ _ h1 h2 => h.fair κ N h1 h2, h.ends⟩

theorem PRun.CorrectWith.on (h : r.CorrectWith T) (g : A) : r.CorrectOn T g :=
  fun κ N _ _ => h.fair κ N

/-- "If `S` is empty": a correct run of `M(𝒢)` is a run of `M⁺(𝒢)` that is correct with the empty set stopped. -/
theorem PRun.Correct.with (h : r.Correct) : r.CorrectWith ∅ where
  stops := ⟨0, fun _ _ _ _ _ _ => id⟩
  fair κ N h1 h2 := by
    obtain ⟨n, hn, l, hl, h3⟩ := h.fair κ N h1
    exact absurd h3 (h2 n hn l hl)
  ends _ _ _ := fun ⟨_, _, h⟩ => h.elim
  given g _ _ := ⟨0, fun n _ l hl => h.none n l hl g⟩

/-- An act that is free in `r` is not one that `S` holds in `r`: it conflicts with itself at its voters. -/
theorem FreeIn.not_holds {g : A} (h : FreeIn r T g) (wf : S.WF) : ¬ Holds r T g := by
  obtain ⟨v, hv⟩ : (S.voters g).Nonempty := by
    by_cases hg : S.guards g = ∅
    · exact ⟨_, wf.proposer_voter g hg⟩
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hg
      exact ⟨x, wf.guards_voters g hx⟩
  exact h.2 v hv g (wf.conflict_refl hv)

/-- Agents of the empty set hold no act. -/
theorem not_holds_empty (g : A) : ¬ Holds r ∅ g := by
  intro h
  induction h with
  | agreed h => exact h
  | due h => exact h
  | waits _ _ _ _ _ _ ih => exact ih

/-- A transaction that is due without end at an agent that did not stop is of an act that `S` holds. -/
theorem holds_due (L : Live S M Δ r T) {q : Ag} (hq : q ∉ T) {e : Att Ag} {g : A}
    (h : Ev fun n => Due (r.state n).conf q e g) : Holds r T g := by
  by_cases hp : e.by_ ∈ T
  · exact .due hp hq h
  · obtain ⟨N, h⟩ := h
    obtain ⟨m, hm, hl⟩ := delivery L hp hq (h N le_rfl)
    exact absurd (h (m + 1) (by omega)) (taken L hl _ (by omega))

/-! ## Places in a line -/

theorem tick_later (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {x : Ag} {t : ℕ} (h : .tick t ∈ r.at n x) :
    ∃ t' ≥ t, .tick t' ∈ r.at m x := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨t, le_rfl, h⟩
  | succ m hm ih =>
    obtain ⟨t', ht, h1⟩ := ih
    by_cases h2 : .tick t' ∈ r.at (m + 1) x
    · exact ⟨t', ht, h2⟩
    rcases r.lost h1 h2 with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, hf, hD⟩
    · exact absurd he (by simp)
    obtain ⟨D', N', hf', he, -⟩ := r.at_loc hl
    cases hf <;> simp [clears] at hD
    case lineUp =>
      subst hD
      cases hf' with
      | @lineUp _ _ k _ _ h3 =>
        have h4 : k = t' := by
          rcases h3 with h3 | ⟨-, h3⟩
          · exact (r.inv L m).tick_unique _ _ _ h3 h1
          · exact absurd h1 (h3 _)
        refine ⟨k + 1, by omega, ?_⟩
        rw [PRun.at, he, mem_upd]
        exact .inl ⟨rfl, .inr (.inr rfl)⟩

/-- "no attempt takes an earlier place later" -/
theorem line_old (L : Live S M Δ r T) {n m : ℕ} (hm : n ≤ m) {x : Ag} {t : ℕ} (ht : .tick t ∈ r.at n x) {e : Att Ag}
    {g : A} {k : ℕ} (hk : k < t) (h : .line e g k ∈ r.at m x) : .line e g k ∈ r.at n x := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    refine ih (by_contra fun h1 => ?_)
    rcases r.gained h1 h id with ⟨μ, y, -, e, h3⟩ | ⟨l, D, N, hl, hf, hN⟩
    · exact absurd e (by simp)
    · obtain ⟨t', h4, h5⟩ := tick_later L hm ht
      cases hf <;> simp [toGuards, cancelHead, sendTo] at hN <;> (try split_ifs at hN) <;> (try simp at hN)
      case lineUp h3 =>
        obtain ⟨-, -, rfl⟩ := hN
        rcases h3 with h3 | ⟨-, h3⟩
        · have := (r.inv L m).tick_unique _ _ _ h3 h5
          omega
        · exact h3 _ h5

/-- What is not there in the next state is removed by the implication that was taken. -/
theorem PRun.lost_loc (r : PRun S) {n : ℕ} {x : Ag} {b : PAtom Ag Atom Vol A} (h : b ∈ r.at n x)
    (h' : b ∉ r.at (n + 1) x) (hb : ∀ μ y, b ≠ .send μ y) :
    ∃ l D N, r.label n = some (.loc x l) ∧ Fires S x (r.at n x) l D N ∧ b ∈ D ∧
      (r.state (n + 1)).conf = Function.update (r.state n).conf x ((r.at n x \ D) ∪ N) := by
  rcases r.lost h h' with ⟨μ', y', hl, he⟩ | ⟨l, D, N, hl, -⟩
  · exact absurd he (hb _ _)
  · obtain ⟨D, N, hf, he, -⟩ := r.at_loc hl
    refine ⟨l, D, N, hl, hf, by_contra fun h1 => h' ?_, he⟩
    rw [PRun.at, he, mem_upd]
    exact .inl ⟨rfl, .inl ⟨h, h1⟩⟩

/-- While an attempt is in line at an agent that agreed to it, the agent stays agreed to it. -/
theorem agreed_stays (L : Live S M Δ r T) {n : ℕ} {x : Ag} {e : Att Ag} {g : A}
    (hw : ∀ m ≥ n, ∃ k, .line e g k ∈ r.at m x) (h : Agreed (r.state n).conf x e g) :
    ∀ m ≥ n, Agreed (r.state m).conf x e g := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih =>
    obtain ⟨b, hb⟩ := ih
    by_contra hn
    have hn' : .busy e g b ∉ r.at (m + 1) x := fun h => hn ⟨b, h⟩
    have K := r.msgs L m
    have I := r.inv L m
    obtain ⟨k, hk⟩ := hw (m + 1) (by omega)
    obtain ⟨k', hk'⟩ := hw m hm
    have h1 := I.att_rec x e
    have h2 := (K.line_once _ _ _ _ hk').1
    have h3 := fun g' h => (K.att_once x e g' h).1 _ _ hk'
    obtain ⟨l, D, N, hl, hf, hD, he⟩ := r.lost_loc hb hn' (by simp)
    rw [PRun.at, he, mem_upd] at hk
    cases hf <;> simp [clears] at hD <;> simp [clears, toGuards, cancelHead, sendTo] at hk <;> grind

/-! ## Lemma (Termination) -/

/-- Item 1 of Lemma (Termination), by induction on the rank of the attempt in the line of `x`. -/
theorem not_in_line [Finite Ag] (L : Live S M Δ r T) (x : Ag) : x ∉ T → ∀ (k : ℕ) (e : Att Ag) (g : A), ¬ Holds r T g →
    ¬ Ev fun n => .line e g k ∈ r.at n x := by
  induction x using (wellFounded_gt (α := Ag)).induction with
  | _ x ihx =>
  intro hxT k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  rintro e g hg ⟨N, hN⟩
  have I := r.inv L
  have K := r.msgs L
  obtain ⟨hat, hx, hown, t, ht, hkt⟩ := (I N).line_ok _ _ _ _ (hN N le_rfl)
  have hat' : ∀ m ≥ N, (e, g) ∈ (r.hist m).atts := fun m hm => (r.hist_mono hm).1 hat
  -- an attempt by an agent that did not stop does not end
  have endless : e.by_ ∉ T → Endless r N e g := by
    intro hp
    refine ⟨hat', fun m hm hd => ?_⟩
    obtain ⟨m', hm', h⟩ := decided_gone L (hat' m hm) hd hx hp hxT
    exact h.2.2.1 _ _ (hN m' (by omega))
  by_cases hb : ∃ m ≥ N, Agreed (r.state m).conf x e g
  · -- "So `x` agrees to `e` in every state of a suffix."
    obtain ⟨m, hm, hb⟩ := hb
    have hb' := agreed_stays L (fun m' hm' => ⟨k, hN m' (by omega)⟩) hb
    by_cases hp : e.by_ ∈ T
    · exact hg (.agreed hp hxT ⟨m, hb'⟩)
    obtain ⟨y, hy, hyT, N', hN', h1⟩ := (endless hp).waits L hp
    obtain ⟨⟨k', h2⟩, h3, h4⟩ := h1 (max N' m) (le_max_left _ _)
    have h5 : .sent e x ∈ r.at (max N' m) e.by_ := by
      have := (endless hp).dec (max N' m) (by omega)
      unfold PRun.Dec at this
      have := (K _).line_sent _ _ _ _ (hN (max N' m) (by omega))
      tauto
    have hxy : x < y := by
      refine lt_of_le_of_ne (h4 _ h5) ?_
      rintro rfl
      obtain ⟨b, hb⟩ := hb' (max N' m) (le_max_right _ _)
      exact h3 _ hb
    obtain ⟨-, -, -, t', ht', hkt'⟩ := (I _).line_ok _ _ _ _ h2
    refine ihx y hxy hyT k' e g hg ⟨max N' m, fun n hn => ?_⟩
    obtain ⟨⟨k'', h6⟩, -⟩ := h1 n (le_trans (le_max_left _ _) hn)
    obtain ⟨t₂, ht₂, h7⟩ := tick_later L hn ht'
    by_cases h8 : k'' < t'
    · have h9 := line_old L hn ht' h8 h6
      rw [((K _).line_once _ _ _ _ h2).1 _ _ h9] at h6; exact h6
    · exfalso
      -- the place of an attempt in line does not change
      have key : ∀ m' ≥ max N' m, .line e g k' ∈ r.at m' y := by
        intro m' hm'
        induction m', hm' using Nat.le_induction with
        | base => exact h2
        | succ m' hm' ih =>
          obtain ⟨⟨k₃, h10⟩, -⟩ := h1 (m' + 1) (by omega)
          by_cases h11 : .line e g k₃ ∈ r.at m' y
          · rw [((K _).line_once _ _ _ _ ih).1 _ _ h11] at h10; exact h10
          · rcases r.gained h11 h10 id with ⟨μ, z, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
            · exact absurd e (by simp)
            · cases hf <;> simp [toGuards, cancelHead, sendTo] at hN <;> (try split_ifs at hN) <;> (try simp at hN)
              case lineUp h12 _ =>
                obtain ⟨rfl, rfl, -⟩ := hN
                exact (((K _).att_once _ _ _ h12).1 _ _ ih).elim
      rw [((K _).line_once _ _ _ _ (key n hn)).1 _ _ h6] at h8
      omega
  -- "let `x` agree to `e` in no state"
  push Not at hb
  obtain ⟨N₂, hN₂, first⟩ : ∃ N₂ ≥ N, ∀ m ≥ N₂, IsFirst S g x (r.at m x) k := by
    refine (Ev.from (Ev.mono (Ev.all (Set.finite_lt_nat k)
      (P := fun k' m => ∀ e' g', .line e' g' k' ∈ r.at m x → ¬ S.conflict g' g x) fun k' hk' => ?_)
        fun n h e' g' k' h1 h2 => h k' h2 e' g' h1) N)
    by_cases h1 : ∃ e' g', .line e' g' k' ∈ r.at N x ∧ S.conflict g' g x
    · obtain ⟨e', g', h1, h2⟩ := h1
      have h3 := ihk k' hk' e' g' (fun h => hg (.waits h hx hxT h2 hxT ⟨N, fun n hn => ⟨k, hN n hn⟩⟩))
      have h4 : ∃ n₁ ≥ N, .line e' g' k' ∉ r.at n₁ x := by
        by_contra h4
        push Not at h4
        exact h3 ⟨N, h4⟩
      obtain ⟨n₁, hn₁, h4⟩ := h4
      refine ⟨n₁, fun n hn e'' g'' h5 => ?_⟩
      obtain ⟨t₁, ht₁, h6⟩ := tick_later L hn₁ ht
      have h7 := line_old L hn h6 (show k' < t₁ from lt_of_lt_of_le (lt_trans hk' hkt) ht₁) h5
      have h8 := line_old L hn₁ ht (lt_trans hk' hkt) h7
      obtain rfl := (I N).line_place _ _ _ _ _ _ h8 h1
      obtain rfl := (I N).atts_fun _ _ _ ((I N).line_ok _ _ _ _ h8).1 ((I N).line_ok _ _ _ _ h1).1
      exact absurd h7 h4
    · push Not at h1
      exact ⟨N, fun n hn e' g' h2 => h1 _ _ (line_old L hn ht (lt_trans hk' hkt) h2)⟩
  have nobusy : ∀ m ≥ N₂, .busy e g (bindOf S g x e) ∉ r.at m x := fun m hm h => hb m (by omega) ⟨_, h⟩
  have hj := fun m hm => ((r.jn L m) _ _ (hN m hm)).1
  by_cases hxp : x = e.by_
  · -- "If `x` is `p`, it is that of the request of `e`"
    subst hxp
    have E := (endless hxT).mono hN₂
    have hT := E.voters L hxT
    obtain ⟨m, hm, -, l, hl, hc⟩ := L.correct.leads (.request e.by_ e.num g) (fun _ => True) (n := N₂) trivial
      (fun _ _ _ _ => trivial)
      (fun m hm _ => by
        by_cases hr : IsReady S g e.by_ (r.at m e.by_)
        · exact r.enabled_loc (l := .voteYes e g) hxT (hj m (by omega))
            (.voteYes hx (hN m (by omega)) hr (nobusy m hm) (first m hm)) rfl (by simp [Rule.cls])
        · exact E.cancel L hm hxT hr)
      (ha := by intro g' h1; simp only [Cls.act, Option.some.injEq] at h1; subst h1; exact hT)
    rcases E.request L hm hl hc with ⟨⟨b, h1⟩, -⟩ | ⟨y, z, h1, h2, h3, h4⟩
    · exact hb (m + 1) (by omega) ⟨b, h1⟩
    · have hs := ((I m).line_ok _ _ _ _ (hN m (by omega))).2.2.1 rfl
      have hnd := E.dec m hm
      unfold PRun.Dec at hnd
      have agreed : .recd (.yes e e.by_) ∈ r.at m e.by_ → False := by
        intro h5
        obtain ⟨-, g', h6, -, h7⟩ := (I m).yes_rec _ _ _ h5
        obtain rfl := (I m).atts_fun _ _ _ h6 (E.atts m hm)
        have h7 : ∃ b, .busy e g' b ∈ r.at m e.by_ := by tauto
        exact hb m (by omega) h7
      obtain ⟨-, ⟨g', -, h6, h7⟩, -⟩ := (I m).sent_ok _ _ _ ((((I (m + 1)).sent_ok _ _ _ h4).1 ▸ hs))
      rcases lt_trichotomy y e.by_ with h8 | h8 | h8
      · rcases (h1.2.2 _ hx h8).eq_or_lt with h9 | h9
        · exact h3 (h9 ▸ hs)
        · exact h3 ((K m).sent_before _ _ _ _ _ hs (E.atts m hm) h1.1 h9).1
      · exact agreed (h8 ▸ h2)
      · obtain ⟨b, h9⟩ : ∃ b, .busy e g b ∈ r.at m y := by
          obtain ⟨-, g', h6, -, h7⟩ := (I m).yes_rec _ _ _ h2
          obtain rfl := (I m).atts_fun _ _ _ h6 (E.atts m hm)
          tauto
        obtain ⟨-, k₂, h10, -⟩ := (I m).busy_line _ _ _ _ h9
        have h11 := (K m).line_sent _ _ _ _ h10
        exact agreed ((K m).sent_before _ _ _ _ _ (by tauto : .sent e y ∈ r.at m e.by_) (E.atts m hm) hx h8).2
  · -- "If `x` is not `p`, it is that of Vote on `e`"
    obtain ⟨m, hm, -, l, hl, hc⟩ := L.correct.leads (.vote x e) (fun _ => True) (n := N₂) trivial
      (fun _ _ _ _ => trivial)
      (fun m hm _ => by
        have h1 := hN m (by omega)
        by_cases hr : IsReady S g x (r.at m x)
        · exact r.enabled_loc (l := .voteYes e g) hxT (hj m (by omega)) (.voteYes hx h1 hr (nobusy m hm) (first m hm)) rfl
            (by simp [Rule.cls, Ne.symm hxp])
        · exact r.enabled_loc (l := .voteNo e) hxT (hj m (by omega))
            (.voteNo hx hxp h1 hr (nobusy m hm) (first m hm)) rfl rfl)
    have h1 := hN m (by omega)
    have h1' := hN (m + 1) (by omega)
    have h2 := hb (m + 1) (by omega)
    cases l <;> simp [PLabel.cls] at hc
    case loc x' l =>
      cases l <;> simp only [Rule.cls] at hc <;> (try split at hc) <;> simp at hc
      all_goals
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      · cases hf with
        | voteYes _ h3 =>
          obtain rfl := (I m).atts_fun _ _ _ ((I m).line_ok _ _ _ _ h3).1 ((I m).line_ok _ _ _ _ h1).1
          unfold Agreed at h2
          push Not at h2
          rw [he] at h2
          exact h2 _ (mem_upd.2 (.inl ⟨rfl, .inr (.inl rfl)⟩))
      · cases hf with
        | voteNo _ _ h3 =>
          obtain rfl := (I m).atts_fun _ _ _ ((I m).line_ok _ _ _ _ h3).1 ((I m).line_ok _ _ _ _ h1).1
          have h4 := ((K m).line_once _ _ _ _ h3).1 _ _ h1
          rw [PRun.at, he, mem_upd] at h1'
          simp [h4] at h1'

/-- "The attempt `e` ends": its proposer has no atom `sent` of it. -/
def PRun.Ends (r : PRun S) (e : Att Ag) : Prop := Ev fun n => ∀ y, .sent e y ∉ r.at n e.by_

/-- Lemma (Termination), with stopped agents: "Let `e` be an attempt by `p` of an act `g`, and let `S` not hold `g` in `r`.
Statement (1) holds of each agent `x` that is not in `S`, and (2) holds if `p` is not in `S`."  Without them it is
`termination_correct`.
Difference: none.  Decision 242. -/
theorem termination [Finite Ag] (L : Live S M Δ r T) {n : ℕ} {e : Att Ag} {g : A} (he : (e, g) ∈ (r.hist n).atts)
    (hg : ¬ Holds r T g) :
    (∀ x ∉ T, ¬ Ev fun n => ∃ k, .line e g k ∈ r.at n x) ∧ (e.by_ ∉ T → r.Ends e) := by
  have h1 : ∀ x ∉ T, ¬ Ev fun n => ∃ k, .line e g k ∈ r.at n x := by
    rintro x hx ⟨N, h⟩
    obtain ⟨k, h1⟩ := h N le_rfl
    refine not_in_line L x hx k e g hg ⟨N, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact h1
    | succ m hm ih =>
      obtain ⟨k', h2⟩ := h (m + 1) (by omega)
      by_cases h3 : .line e g k' ∈ r.at m x
      · rw [((r.msgs L m).line_once _ _ _ _ ih).1 _ _ h3] at h2; exact h2
      · rcases r.gained h3 h2 id with ⟨μ, z, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
        · exact absurd e (by simp)
        · cases hf <;> simp [toGuards, cancelHead, sendTo] at hN <;> (try split_ifs at hN) <;> (try simp at hN)
          case lineUp h12 _ =>
            obtain ⟨rfl, rfl, -⟩ := hN
            exact (((r.msgs L m).att_once _ _ _ h12).1 _ _ ih).elim
  refine ⟨h1, fun hp => ?_⟩
  by_contra hn
  have E : Endless r n e g := by
    refine ⟨fun m hm => (r.hist_mono hm).1 he, fun m hm hd => hn ⟨m, fun m' hm' => ?_⟩⟩
    exact (r.dec_iff L ((r.hist_mono (hm.trans hm')).1 he)).1 (hd.mono hm')
  obtain ⟨y, -, hy, N, -, h2⟩ := E.waits L hp
  exact h1 y hy ⟨N, fun m hm => (h2 m hm).1⟩

/-- Lemma (Termination): "Let `e` be an attempt in `r` of an act `g`, and `p` its proposer.  1. The attempt `e` is in line at
no agent in every state of a suffix of `r`.  2. The attempt `e` ends."  Here `r` is a correct run of `M(𝒢)` over `P`.
Difference: none.  Decision 242. -/
theorem termination_correct [Finite Ag] (L : Live S M Δ r ∅) {n : ℕ} {e : Att Ag} {g : A}
    (he : (e, g) ∈ (r.hist n).atts) : (∀ x, ¬ Ev fun n => ∃ k, .line e g k ∈ r.at n x) ∧ r.Ends e :=
  have h := termination L he (not_holds_empty g)
  ⟨fun x => h.1 x id, h.2 id⟩

/-- Lemma (Delivery): "Each transaction that is due at an agent `m` in a state of `r` is taken by `m`."  Here `r` is a
correct run of `M(𝒢)` over `P`.
Difference: none.  Decision 242. -/
theorem delivery_correct (L : Live S M Δ r ∅) {n : ℕ} {m : Ag} {e : Att Ag} {g : A}
    (h : Due (r.state n).conf m e g) : ∃ k ≥ n, r.label k = some (.loc m (.closeCommit e g)) :=
  delivery L id id h

end Grassroots.IVMAT
