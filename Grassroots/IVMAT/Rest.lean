/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4, Rest: "The agents must not send messages
for ever while no act is taken."
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Ranks

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {N : ℕ}

/-- "So `r` has finitely many of these transitions.  Each participant of an act takes Close of its transaction at most
once." -/
theorem past_two [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 0)) : Ev (Past r 2) := by
  have h1 : Ev fun n => Past r 1 n ∧ True := by
    refine past_next L (h.mono fun n h => ⟨h, trivial⟩) (fun _ b => ∃ e g y, b = .send (.commit e g) y) ?_ ?_
    · rintro n hp - x b ⟨e, g, y, rfl⟩ h0 h1
      rcases r.gain h0 h1 id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
      · exact absurd e' (by simp)
      · have := hp _ hl
        cases hf <;> simp [toGuards, cancelHead, eq_sendTo, PLabel.rank, Rule.rank] at hN this
    · rintro n hp - l hl hr
      cases l <;> simp [PLabel.rank] at hr
      case communicate x μ y =>
        cases μ <;> simp [Msg.rank] at hr
        obtain ⟨h1, h2⟩ := r.at_comm hl
        exact ⟨x, _, ⟨_, _, _, rfl⟩, h1, h2⟩
      case loc x l => cases l <;> simp [Rule.rank] at hr; split at hr <;> simp at hr
  refine (past_next L h1 (fun _ b => ∃ e g, b = .recd (.commit e g)) ?_ ?_).mono fun n h => h.1
  · rintro n hp - x b ⟨e, g, rfl⟩ h0 h1
    rcases r.gain h0 h1 id with ⟨μ, w, hl, e', -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
    · simp only [PAtom.recd.injEq] at e'; subst e'
      exact absurd (hp _ hl) (by simp [PLabel.rank, Msg.rank])
    · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
  · rintro n hp - l hl hr
    cases l <;> simp [PLabel.rank] at hr
    case communicate x μ y => cases μ <;> simp [Msg.rank] at hr
    case loc x l =>
      cases l <;> simp [Rule.rank] at hr
      case consent => split at hr <;> simp at hr
      case closeCommit e g =>
        obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
        refine ⟨x, _, ⟨e, g, rfl⟩, by cases hf <;> assumption, ?_⟩
        rw [PRun.at, he, mem_upd]
        cases hf <;> simp

/-! ## What changes no more -/

/-- "In `r′` no local state changes". -/
theorem app_const (L : Live S M Δ r ∅) {n : ℕ} (h : Past r 2 n) (x : Ag) : (r.at (n + 1) x).app = (r.at n x).app := by
  by_contra hne
  rcases app_rule hne with ⟨e, g, hl⟩ | ⟨e, g, hl⟩ <;> exact absurd (h _ hl) (by simp [PLabel.rank, Rule.rank])

/-- `x` is willing `i` or bound to `i`. -/
def Wills (r : PRun S) (n : ℕ) (x : Ag) (i : Vol) : Prop :=
  .willing i ∈ r.at n x ∨ ∃ e g, .busy e g (some i) ∈ r.at n x

/-- "An agent becomes bound to a volition `i` by a vote yes.  It is then willing `i`". -/
theorem wills_old (L : Live S M Δ r ∅) {n : ℕ} (h : Past r 2 n) {x : Ag} {i : Vol} (h1 : Wills r (n + 1) x i) :
    Wills r n x i := by
  by_contra h0
  simp only [Wills, not_or, not_exists] at h0
  rcases h1 with h1 | ⟨e, g, h1⟩
  · have hs := r.label n
    cases hl : r.label n with
    | none => rw [PRun.at, (r.stop n hl).1] at h1; exact h0.1 h1
    | some l =>
      have hk := h _ hl
      have hst := r.step n _ hl
      simp only [PRun.at] at h1 h0
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hst <;> simp [PLabel.rank] at hk
      case communicate hxy _ _ _ =>
        rw [mem_comm hxy] at h1; simp at h1; grind
      case loc hf _ =>
        rw [mem_upd] at h1
        cases hf <;> simp [Rule.rank, toGuards, cancelHead, eq_sendTo] at h1 hk <;> grind
  · rcases r.gain (h0.2 e g) h1 id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
    · exact absurd e' (by simp)
    · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
      case voteYes h2 _ _ =>
        obtain ⟨rfl, rfl, h3⟩ := hN
        unfold bindOf at h3
        split at h3 <;> simp at h3
        rename_i h4
        subst h3
        rcases h2.2 h4.1 with h5 | ⟨e', g', h5⟩
        · exact h0.1 h5
        · exact h0.2 _ _ h5

/-- "So an agent that is not ready for an act in a state of `r′` is not ready for it in a later state." -/
theorem unready (L : Live S M Δ r ∅) {n : ℕ} (h : Past r 2 n) {x : Ag} {g : A} (h1 : ¬ IsReady S g x (r.at n x)) :
    ¬ IsReady S g x (r.at (n + 1) x) := by
  rintro ⟨h2, h3⟩
  rw [app_const L h] at h2
  exact h1 ⟨h2, fun h4 => wills_old L h (h3 h4)⟩

/-! ## (1) and (2): finitely many requests -/

/-- "Each value of `g` other than `p` is in the local state of `p`, is in `i` if `g` has a guard, or is computed
from such values.  So `i` is one of finitely many volitions, and `g` one of finitely many acts."
Difference: representation.  Decision 219. -/
def Sys.Finitary (S : Sys Ag Atom Vol A) : Prop :=
  ∀ (p : Ag) (s : Set Atom) (I : Set Vol), s.Finite → I.Finite →
    {g | p ∈ S.initiators g ∧ S.condInit g p s ∧ (S.guards g ≠ ∅ → S.vol g ∈ I)}.Finite

/-- "(2) An agent `p` makes finitely many requests of an act `g`." -/
theorem asks_finitely (L : Live S M Δ r ∅) (h : ∀ n ≥ N, Past r 2 n) (p : Ag) (g : A) :
    Ev fun n => r.label n ≠ some (.loc p (.ask g)) := by
  obtain ⟨N₁, hg⟩ := L.correct.given g
  by_contra hno
  have hinf : ∀ m, ∃ n ≥ m, r.label n = some (.loc p (.ask g)) := by
    intro m
    by_contra h1
    push Not at h1
    exact hno ⟨m, h1⟩
  obtain ⟨n₁, hn₁, hl₁⟩ := hinf (max N N₁)
  have inv : ∀ m ≥ n₁ + 1, (∃ k a, .asked k a g ∈ r.at m p) ∨ ¬ IsReady S g p (r.at m p) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl₁
      cases hf with
      | @ask _ k => exact .inl ⟨k + 1, 0, by rw [PRun.at, he, mem_upd]; simp⟩
    | succ m hm ih =>
      rcases ih with ⟨k, a, h1⟩ | h1
      · by_contra h2
        push Not at h2
        obtain ⟨h2, h3⟩ := h2
        obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc h1 (h2 k a) (by simp)
        have hp := h m (by omega)
        have hr : IsReady S g p (r.at m p) := by_contra fun h4 => unready L hp h4 h3
        cases hf <;> simp [clears] at hD
        case cancel h4 _ _ => obtain ⟨-, -, rfl⟩ := hD; exact h4 hr
        case cancelWaits h4 _ _ _ _ => obtain ⟨-, -, rfl⟩ := hD; exact h4 hr
        case cancelAt h4 _ => obtain ⟨-, -, rfl⟩ := hD; exact h4 hr
        case giveUp => obtain ⟨-, -, rfl⟩ := hD; exact hg m (by omega) _ hl rfl
        case attempt =>
          obtain ⟨rfl, rfl, rfl⟩ := hD
          exact h2 k 1 (by rw [PRun.at, he, mem_upd]; simp)
        case attemptNext =>
          obtain ⟨rfl, rfl, rfl⟩ := hD
          exact h2 k (a + 1) (by rw [PRun.at, he, mem_upd]; simp)
        case commit => exact absurd (hp _ hl) (by simp [PLabel.rank, Rule.rank])
      · exact .inr (unready L (h m (by omega)) h1)
  obtain ⟨n₂, hn₂, hl₂⟩ := hinf (n₁ + 1)
  obtain ⟨D, N', hf, -⟩ := r.at_loc hl₂
  cases hf with
  | ask _ _ _ h1 h2 =>
    rcases inv n₂ hn₂ with ⟨k, a, h3⟩ | h3
    · exact h2 k a h3
    · exact h3 h1

/-- "(1) Requests are made of finitely many acts in `r`." -/
theorem past_three [Finite Ag] (L : Live S M Δ r ∅) (ha : Acts S) (hS : S.Finitary) (h : Ev (Past r 2)) :
    Ev (Past r 3) := by
  obtain ⟨N, h⟩ := h
  have hI : ∀ x, {i | Wills r N x i}.Finite := by
    intro x
    have h1 : {i : Vol | .willing i ∈ r.at N x}.Finite :=
      (r.at_finite L.wf N x).preimage (f := fun i => PAtom.willing i) fun a _ b _ h => by simpa using h
    have h2 : {q : Att Ag × A × Vol | .busy q.1 q.2.1 (some q.2.2) ∈ r.at N x}.Finite :=
      (r.at_finite L.wf N x).preimage (f := fun q : Att Ag × A × Vol => PAtom.busy q.1 q.2.1 (some q.2.2)) fun a _ b _ h => by
        simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    refine (h1.union (h2.image fun q => q.2.2)).subset ?_
    rintro i (h | ⟨e, g, h⟩)
    · exact .inl h
    · exact .inr ⟨(e, g, i), h, rfl⟩
  have hw : ∀ n ≥ N, ∀ x i, Wills r n x i → Wills r N x i := by
    intro n hn x i
    induction n, hn using Nat.le_induction with
    | base => exact id
    | succ n hn ih => exact fun h1 => ih (wills_old L (h n hn) h1)
  have happ : ∀ n ≥ N, ∀ x, (r.at n x).app = (r.at N x).app := by
    intro n hn x
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (app_const L (h n hn) x).trans ih
  let F : Set (Ag × A) := ⋃ x, Prod.mk x '' {g | x ∈ S.initiators g ∧ S.condInit g x (r.at N x).app ∧
    (S.guards g ≠ ∅ → S.vol g ∈ {i | Wills r N x i})}
  have hF : F.Finite := Set.finite_iUnion fun x => (hS x _ _
    ((r.at_finite L.wf N x).preimage (f := PAtom.app) fun a _ b _ h => by simpa using h) (hI x)).image _
  refine ((Ev.all hF (P := fun q n => r.label n ≠ some (.loc q.1 (.ask q.2)))
    fun q _ => asks_finitely L h q.1 q.2).and ⟨N, fun n hn => And.intro (h n hn) hn⟩).mono ?_
  rintro n ⟨h1, h2, hn⟩ l hl
  refine lt_of_le_of_ne (h2 l hl) fun hr => ?_
  cases l <;> simp [PLabel.rank] at hr
  case communicate x μ y => cases μ <;> simp [Msg.rank] at hr
  case loc x l =>
    cases l <;> simp [Rule.rank] at hr
    case consent => split at hr <;> simp at hr
    case ask g =>
      obtain ⟨D, N', hf, -⟩ := r.at_loc hl
      cases hf with
      | ask h3 _ _ h4 =>
        have h5 : x ∈ S.initiators g := by
          rcases h3 with h3 | ⟨h3, rfl⟩
          exacts [h3.2, L.wf.proposer g h3]
        refine h1 (x, g) (Set.mem_iUnion.2 ⟨x, g, ⟨h5, ?_, fun h6 => ?_⟩, rfl⟩) hl
        · rw [← happ n hn x]; exact ha.init_cond g x _ h5 h4.1
        · rcases h3 with h3 | h3
          · exact hw n hn x _ (h4.2 h3.1)
          · exact absurd h3.1 h6

/-! ## (3): finitely many attempts -/

/-- An answer is to a request, or names an attempt that was made. -/
theorem ready_att (L : Live S M Δ r ∅) (n : ℕ) : ∀ x e y, .recd (.ready e y) ∈ r.at n x ∨
    (∃ z, .send (.ready e y) z ∈ r.at n x) → e.try_ = 0 ∨ ∃ g, (e, g) ∈ (r.hist n).atts := by
  induction n with
  | zero => simp [PRun.at, r.init, PState.initial]
  | succ n ih =>
    intro x e y h
    have up : (e.try_ = 0 ∨ ∃ g, (e, g) ∈ (r.hist n).atts) → e.try_ = 0 ∨ ∃ g, (e, g) ∈ (r.hist (n + 1)).atts :=
      Or.imp_right fun ⟨g, h⟩ => ⟨g, (r.hist_mono (Nat.le_succ n)).1 h⟩
    by_cases h0 : .recd (.ready e y) ∈ r.at n x ∨ ∃ z, .send (.ready e y) z ∈ r.at n x
    · exact up (ih x e y h0)
    · simp only [not_or, not_exists] at h0
      refine up ?_
      rcases h with h | ⟨z, h⟩
      · rcases r.gain h0.1 h id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N', hl, hf, hN, -⟩
        · simp only [PAtom.recd.injEq] at e'; subst e'
          exact ih w e y (.inr ⟨x, h1⟩)
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
          case consent => obtain ⟨rfl, -⟩ := hN; exact .inl rfl
      · rcases r.gain (h0.2 z) h id with ⟨μ, w, -, e', h1⟩ | ⟨l, D, N', hl, hf, hN, -⟩
        · exact absurd e' (by simp)
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
          case consent => obtain ⟨⟨rfl, -⟩, -⟩ := hN; exact .inl rfl
          case consentAgain h1 _ =>
            obtain ⟨⟨rfl, -⟩, -⟩ := hN
            exact .inr ⟨_, ((r.reqs L.wf n).again_ok _ _ _ h1).1⟩

/-- "Let an attempt of it end by Decide with the abort, for a vote no that was cast in `r′`.  Its voter was then not
ready, so it is not ready later, and does not answer.  So the request has no later attempt." -/
theorem last_attempt (L : Live S M Δ r ∅) {g : A} (h : ∀ n ≥ N, Past r 3 n)
    (hg : ∀ n ≥ N, ∀ l, r.label n = some l → ¬ GivesUp S (r.state n).conf g l) {n₁ : ℕ} (hn₁ : N ≤ n₁) {e : Att Ag}
    (h1 : (e, g) ∈ (r.hist (n₁ + 1)).atts) (h0 : (e, g) ∉ (r.hist n₁).atts) :
    ∀ n ≥ n₁ + 1, ∀ e', e'.by_ = e.by_ → e'.num = e.num → (e', g) ∈ (r.hist (n + 1)).atts → (e', g) ∈ (r.hist n).atts := by
  have hfun : ∀ n g', (e, g') ∈ (r.hist n).atts → g' = g := fun n g' h2 =>
    (r.inv L (max n (n₁ + 1))).atts_fun _ _ _ ((r.hist_mono (le_max_left _ _)).1 h2)
      ((r.hist_mono (le_max_right _ _)).1 h1)
  have hpos := (r.inv L (n₁ + 1)).atts_pos _ _ h1
  have hp2 : ∀ n ≥ N, Past r 2 n := fun n hn l hl => lt_trans (by decide) (h n hn l hl)
  have J : ∀ n ≥ n₁, (∀ y, .voted e g ∈ r.at n y ∨ .again e g ∈ r.at n y → ¬ IsReady S g y (r.at n y)) ∧
      ∀ x y, .recd (.ready e y) ∉ r.at n x ∧ ∀ z, .send (.ready e y) z ∉ r.at n x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨fun y h2 => absurd ?_ h0, fun x y => ?_⟩
      · rcases h2 with h2 | h2
        · exact ((r.msgs L n₁).voted_ok _ _ _ h2).1
        · exact ((r.reqs L.wf n₁).again_ok _ _ _ h2).1
      · have h2 : ¬ (.recd (.ready e y) ∈ r.at n₁ x ∨ ∃ z, .send (.ready e y) z ∈ r.at n₁ x) := by
          intro h2
          rcases ready_att L n₁ x e y h2 with h3 | ⟨g', h3⟩
          · omega
          · exact h0 (hfun _ _ h3 ▸ h3)
        simpa only [not_or, not_exists] using h2
    | succ n hn ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨fun y h2 => unready L (hp2 n (by omega)) ?_, fun x y => ⟨fun h2 => ?_, fun z h2 => ?_⟩⟩
      · by_cases h3 : .voted e g ∈ r.at n y ∨ .again e g ∈ r.at n y
        · exact ih1 y h3
        · simp only [not_or] at h3
          rcases h2 with h2 | h2
          · rcases r.gain h3.1 h2 id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
            · exact absurd e' (by simp)
            · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
              case voteNo h4 _ _ _ =>
                obtain ⟨rfl, rfl⟩ := hN
                exact fun h5 => hg n (by omega) _ hl ⟨⟨_, h4⟩, h5⟩
          · rcases r.gain h3.2 h2 id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
            · exact absurd e' (by simp)
            · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
              case closeRetry h4 => obtain ⟨rfl, rfl⟩ := hN; exact absurd h4 h3.1
      · rcases r.gain (ih2 x y).1 h2 id with ⟨μ, w, -, e', h3⟩ | ⟨l, D, N', hl, hf, hN, -⟩
        · simp only [PAtom.recd.injEq] at e'; subst e'
          exact (ih2 w y).2 _ h3
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
          case consent => obtain ⟨rfl, -⟩ := hN; simp at hpos
      · rcases r.gain ((ih2 x y).2 z) h2 id with ⟨μ, w, -, e', h3⟩ | ⟨l, D, N', hl, hf, hN, -⟩
        · exact absurd e' (by simp)
        · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
          case consent => obtain ⟨⟨rfl, -⟩, -⟩ := hN; simp at hpos
          case consentAgain h3 h4 =>
            obtain ⟨⟨rfl, -⟩, -⟩ := hN
            obtain rfl := hfun _ _ ((r.reqs L.wf n).again_ok _ _ _ h3).1
            exact ih1 _ (.inr h3) h4
  have hB : ∀ n ≥ n₁ + 1, ∀ a g', .asked e.num a g' ∈ r.at n e.by_ → a = e.try_ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun a g' h2 => ((r.inv L (n₁ + 1)).asked_unique _ _ _ _ _ _ h2 (atts_label h1 h0).2).1
    | succ n hn ih =>
      intro a g' h2
      by_cases h3 : .asked e.num a g' ∈ r.at n e.by_
      · exact ih a g' h3
      · rcases r.gain h3 h2 id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
        · exact absurd e' (by simp)
        · have hr := h n (by omega) _ hl
          cases hf <;> simp [toGuards, cancelHead, eq_sendTo, PLabel.rank, Rule.rank] at hN hr
          case attempt h4 _ _ _ =>
            obtain ⟨rfl, -, -⟩ := hN
            have := ih _ _ h4
            omega
          case attemptNext h4 _ _ _ h5 _ =>
            obtain ⟨rfl, -, -⟩ := hN
            have := ih _ _ h4
            subst this
            exact absurd h5 ((J n (by omega)).2 _ _).1
  intro n hn e' h2 h3 h4
  by_contra h5
  have h6 := (atts_label h4 h5).2
  rw [h2, h3] at h6
  have : e' = e := Att.ext h2 h3 (hB (n + 1) (by omega) _ _ h6)
  subst this
  exact h5 ((r.hist_mono hn).1 h1)

/-- "(3) A request has finitely many attempts." -/
theorem past_steady [Finite Ag] (L : Live S M Δ r ∅) (h : Ev (Past r 3)) : Ev fun n => Past r 3 n ∧ Steady r n := by
  obtain ⟨N, h⟩ := h
  have back : ∀ n ≥ N, ∀ p k g, (∃ a, .asked k a g ∈ r.at n p) → ∃ a, .asked k a g ∈ r.at N p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ _ _ => id
    | succ n hn ih =>
      rintro p k g ⟨a, h1⟩
      refine ih p k g ?_
      by_contra h2
      simp only [not_exists] at h2
      rcases r.gain (h2 a) h1 id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
      · exact absurd e' (by simp)
      · have hr := h n hn _ hl
        cases hf <;> simp [toGuards, cancelHead, eq_sendTo, PLabel.rank, Rule.rank] at hN hr
        case attempt h4 _ _ _ => obtain ⟨rfl, -, rfl⟩ := hN; exact h2 _ h4
        case attemptNext h4 _ _ _ h5 _ => obtain ⟨rfl, -, rfl⟩ := hN; exact h2 _ h4
  have hF : {q : Ag × ℕ × A | ∃ a, .asked q.2.1 a q.2.2 ∈ r.at N q.1}.Finite := by
    have h1 := ((pairs_finite L N).preimage (f := fun q : Ag × ℕ × ℕ × A => (q.1, PAtom.asked q.2.1 q.2.2.1 q.2.2.2))
      fun a _ b _ h => by
        simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))).image fun q => (q.1, q.2.1, q.2.2.2)
    refine h1.subset ?_
    rintro ⟨p, k, g⟩ ⟨a, h⟩
    exact ⟨(p, k, a, g), h, rfl⟩
  have key := Ev.all hF (P := fun q n => ∀ e : Att Ag, e.by_ = q.1 → e.num = q.2.1 →
      (e, q.2.2) ∈ (r.hist (n + 1)).atts → (e, q.2.2) ∈ (r.hist n).atts) (by
    rintro ⟨p, k, g⟩ -
    obtain ⟨N₁, hg⟩ := L.correct.given g
    by_contra hno
    obtain ⟨n₁, hn₁, e, h1, h2, h3, h4⟩ : ∃ n ≥ max N N₁, ∃ e : Att Ag, e.by_ = p ∧ e.num = k ∧
        (e, g) ∈ (r.hist (n + 1)).atts ∧ (e, g) ∉ (r.hist n).atts := by
      by_contra h1
      push Not at h1
      exact hno ⟨_, h1⟩
    refine hno ⟨n₁ + 1, fun n hn e' h5 h6 => ?_⟩
    exact last_attempt L (N := max N N₁) (fun n hn => h n (by omega)) (fun n hn => hg n (by omega)) hn₁ h3 h4 n hn e'
      (h5.trans h1.symm) (h6.trans h2.symm))
  refine (key.and ⟨N, fun n hn => And.intro (h n hn) hn⟩).mono ?_
  rintro n ⟨h1, h2, hn⟩
  refine ⟨h2, ?_⟩
  rintro ⟨e, g⟩ h3
  by_contra h4
  have h5 := (atts_label h3 h4).2
  exact h4 (h1 (e.by_, e.num, g) (back (n + 1) (by omega) _ _ _ ⟨_, h5⟩) e rfl rfl h3)

end Grassroots.IVMAT
