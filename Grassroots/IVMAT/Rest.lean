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

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {r : PRun S} {N : ℕ}

/-- "So `r` has finitely many of these transitions.  Each participant of an act takes Close of its transaction at most
once." -/
theorem past_two [Finite Ag] (L : Given S r) (h : Ev (Past r 0)) : Ev (Past r 2) := by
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
theorem app_const (L : Given S r) {n : ℕ} (h : Past r 2 n) (x : Ag) : (r.at (n + 1) x).app = (r.at n x).app := by
  by_contra hne
  rcases app_rule hne with ⟨e, g, hl⟩ | ⟨e, g, hl⟩ <;> exact absurd (h _ hl) (by simp [PLabel.rank, Rule.rank])

/-- `x` is willing `i` or bound to `i`. -/
def Wills (r : PRun S) (n : ℕ) (x : Ag) (i : Vol) : Prop :=
  .willing i ∈ r.at n x ∨ ∃ e g, .busy e g (some i) ∈ r.at n x

/-- "An agent becomes bound to a volition `i` by a vote yes.  It is then willing `i`". -/
theorem wills_old (L : Given S r) {n : ℕ} (h : Past r 2 n) {x : Ag} {i : Vol} (h1 : Wills r (n + 1) x i) :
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
theorem unready (L : Given S r) {n : ℕ} (h : Past r 2 n) {x : Ag} {g : A} (h1 : ¬ IsReady S g x (r.at n x)) :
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
theorem asks_finitely (L : Given S r) (h : ∀ n ≥ N, Past r 2 n) (p : Ag) (g : A) :
    Ev fun n => r.label n ≠ some (.loc p (.ask g)) := by
  obtain ⟨N₁, hg⟩ := L.given g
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
theorem past_three [Finite Ag] (L : Given S r) (ha : Acts S) (hS : S.Finitary) (h : Ev (Past r 2)) :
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
theorem ready_att (L : Given S r) (n : ℕ) : ∀ x e y, .recd (.ready e y) ∈ r.at n x ∨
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
theorem last_attempt (L : Given S r) {g : A} (h : ∀ n ≥ N, Past r 3 n)
    (hg : ∀ n ≥ N, ∀ l, r.label n = some l → ¬ GivesUp S (r.state n).conf g l) {n₁ : ℕ} (hn₁ : N ≤ n₁) {e : Att Ag}
    (h1 : (e, g) ∈ (r.hist (n₁ + 1)).atts) (h0 : (e, g) ∉ (r.hist n₁).atts) :
    ∀ n ≥ n₁ + 1, ∀ e', e'.by_ = e.by_ → e'.num = e.num → (e', g) ∈ (r.hist (n + 1)).atts → (e', g) ∈ (r.hist n).atts := by
  have hfun : ∀ n g', (e, g') ∈ (r.hist n).atts → g' = g := fun n g' h2 =>
    (L.inv (max n (n₁ + 1))).atts_fun _ _ _ ((r.hist_mono (le_max_left _ _)).1 h2)
      ((r.hist_mono (le_max_right _ _)).1 h1)
  have hpos := (L.inv (n₁ + 1)).atts_pos _ _ h1
  have hp2 : ∀ n ≥ N, Past r 2 n := fun n hn l hl => lt_trans (by decide) (h n hn l hl)
  have J : ∀ n ≥ n₁, (∀ y, .voted e g ∈ r.at n y ∨ .again e g ∈ r.at n y → ¬ IsReady S g y (r.at n y)) ∧
      ∀ x y, .recd (.ready e y) ∉ r.at n x ∧ ∀ z, .send (.ready e y) z ∉ r.at n x := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨fun y h2 => absurd ?_ h0, fun x y => ?_⟩
      · rcases h2 with h2 | h2
        · exact ((L.msgs n₁).voted_ok _ _ _ h2).1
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
    | base => exact fun a g' h2 => ((L.inv (n₁ + 1)).asked_unique _ _ _ _ _ _ h2 (atts_label h1 h0).2).1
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
theorem past_steady [Finite Ag] (L : Given S r) (h : Ev (Past r 3)) : Ev fun n => Past r 3 n ∧ Steady r n := by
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
    have h1 := ((pairs_finite L.wf r N).preimage (f := fun q : Ag × ℕ × ℕ × A => (q.1, PAtom.asked q.2.1 q.2.2.1 q.2.2.2))
      fun a _ b _ h => by
        simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))).image fun q => (q.1, q.2.1, q.2.2.2)
    refine h1.subset ?_
    rintro ⟨p, k, g⟩ ⟨a, h⟩
    exact ⟨(p, k, a, g), h, rfl⟩
  have key := Ev.all hF (P := fun q n => ∀ e : Att Ag, e.by_ = q.1 → e.num = q.2.1 →
      (e, q.2.2) ∈ (r.hist (n + 1)).atts → (e, q.2.2) ∈ (r.hist n).atts) (by
    rintro ⟨p, k, g⟩ -
    obtain ⟨N₁, hg⟩ := L.given g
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

/-! ## (4): finitely many transitions for one request, attempt or message -/

theorem no_open_new (L : Given S r) {n : ℕ} (h : Steady r n) {x : Ag} {k a : ℕ} {g : A}
    (hl : r.label n = some (.loc x (.attempt k g))) (h1 : .asked k a g ∈ r.at n x) :
    .asked k (a + 1) g ∉ r.at (n + 1) x := by
  intro h2
  have h3 : ((⟨x, k, a + 1⟩ : Att Ag), g) ∈ (r.hist n).atts := by
    apply h
    obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
    by_cases h4 : .asked k (a + 1) g ∈ r.at n x
    · exact absurd ((L.inv n).asked_unique _ _ _ _ _ _ h1 h4).1 (by omega)
    · have h5 := h2
      rw [PRun.at, he, mem_upd] at h5
      simp only [PRun.hist, hl, Hist.after, he, Hist.next]
      refine .inr ⟨rfl, ?_⟩
      have h6 : .asked k (a + 1) g ∈ N' := by
        rcases h5 with ⟨-, h5 | h5⟩ | ⟨h5, -⟩
        exacts [absurd h5.1 h4, h5, absurd rfl h5]
      simp [h6]
  have := ((L.inv n).atts_asked _ _ _ _ h3 h1).1
  simp at this

/-- The attempt of a run with no new attempt is to the next voter. -/
theorem attempt_on (L : Given S r) {n : ℕ} (h : Steady r n) {x : Ag} {k : ℕ} {g : A}
    (hl : r.label n = some (.loc x (.attempt k g))) :
    ∃ a z, .sent ⟨x, k, a⟩ z ∉ r.at n x ∧ ((⟨x, k, a⟩ : Att Ag), g) ∈ (r.hist n).atts ∧
      (r.state (n + 1)).conf = Function.update (r.state n).conf x
        ((r.at n x \ ∅) ∪ {.sent ⟨x, k, a⟩ z, sendTo x (.att ⟨x, k, a⟩ g) z}) := by
  obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
  cases hf with
  | attempt h1 => exact absurd (by rw [PRun.at, he, mem_upd]; simp) (no_open_new L h hl h1)
  | attemptNext h1 => exact absurd (by rw [PRun.at, he, mem_upd]; simp) (no_open_new L h hl h1)
  | @attemptOn _ _ a y z h1 _ _ h2 _ _ h3 =>
    obtain ⟨-, ⟨g', h4, h5, -⟩, -⟩ := (L.inv n).sent_ok _ _ _ h2
    obtain ⟨-, rfl⟩ := (L.inv n).asked_unique _ _ _ _ _ _ h4 h1
    exact ⟨a, z, h3, h5, he⟩

/-- An atom is added by Communicate or by a rule of a higher rank. -/
theorem gain_rank {n k : ℕ} (hp : Past r k n) {x : Ag} {b : PAtom Ag Atom Vol A} (h : b ∉ r.at n x)
    (h' : b ∈ r.at (n + 1) x) (hb : ¬ b.Other) :
    (∃ μ, b = .recd μ ∧ k < μ.rank) ∨ ∃ l D N, r.label n = some (.loc x l) ∧ Fires S x (r.at n x) l D N ∧ b ∈ N ∧
      k < l.rank := by
  rcases r.gain h h' hb with ⟨μ, w, hl, e, -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
  · exact .inl ⟨μ, e, hp _ hl⟩
  · exact .inr ⟨l, D, N', hl, hf, hN, hp _ hl⟩

theorem past_four [Finite Ag] (L : Given S r) (h : Ev fun n => Past r 3 n ∧ Steady r n) :
    Ev fun n => Past r 4 n ∧ Steady r n := by
  refine past_next L h (fun _ b => ∃ k a g, b = .asked k a g) ?_ ?_
  · rintro n hp hs x b ⟨k, a, g, rfl⟩ h0 h1
    rcases gain_rank hp h0 h1 id with ⟨μ, e', -⟩ | ⟨l, D, N', hl, hf, hN, hr⟩
    · exact absurd e' (by simp)
    · cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hN hr
      case attempt h2 _ _ _ => obtain ⟨rfl, rfl, rfl⟩ := hN; exact no_open_new L hs hl h2 h1
      case attemptNext h2 _ _ _ _ _ => obtain ⟨rfl, rfl, rfl⟩ := hN; exact no_open_new L hs hl h2 h1
  · rintro n hp - l hl hr
    cases l <;> simp [PLabel.rank] at hr
    case communicate x μ y => cases μ <;> simp [Msg.rank] at hr
    case loc x l =>
      cases l <;> simp [Rule.rank] at hr
      case consent => split at hr <;> simp at hr
      all_goals
        obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
        cases hf <;> refine ⟨x, _, ⟨_, _, _, rfl⟩, by assumption, ?_⟩ <;> rw [PRun.at, he, mem_upd] <;>
          simp [toGuards, cancelHead]

theorem past_five [Finite Ag] (L : Given S r) (h : Ev fun n => Past r 4 n ∧ Steady r n) :
    Ev fun n => Past r 5 n ∧ Steady r n := by
  refine (h.strict (C := fun n => ∃ l, r.label n = some l ∧ l.rank = 5)
    (Q := fun n => {q | q ∈ (r.hist n).atts ∧ q.1 ∉ (r.hist n).abt})
    (fun n => (atts_finite L.wf r n).subset fun q hq => hq.1) ?_ ?_).mono ?_
  · rintro n ⟨-, hs⟩ q ⟨h1, h2⟩
    exact ⟨hs h1, fun h3 => h2 ((r.hist_mono (Nat.le_succ n)).2.2 h3)⟩
  · rintro n ⟨-, hs⟩ ⟨l, hl, hr⟩
    cases l <;> simp [PLabel.rank] at hr
    case communicate x μ y => cases μ <;> simp [Msg.rank] at hr
    case loc x l =>
      cases l <;> simp [Rule.rank] at hr
      case consent => split at hr <;> simp at hr
      case abort e g =>
        obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
        cases hf with
        | abort h1 _ _ h2 =>
          obtain ⟨-, ⟨g', -, h3, -⟩, -, h4⟩ := (L.inv n).sent_ok _ _ _ h2
          refine ⟨(_, g'), ⟨h3, h4⟩, fun h5 => h5.2 ?_⟩
          simp [PRun.hist, hl, Hist.after, Hist.next]
  · rintro n ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun l hl => lt_of_le_of_ne (h1 l hl) fun e => h3 ⟨l, hl, e.symm⟩, h2⟩

theorem past_six [Finite Ag] (L : Given S r) (h : Ev fun n => Past r 5 n ∧ Steady r n) : Ev (Past r 6) := by
  refine (h.strict (C := fun n => ∃ l, r.label n = some l ∧ l.rank = 6)
    (Q := fun n => {q : (Att Ag × A) × Ag | q.1 ∈ (r.hist n).atts ∧ .sent q.1.1 q.2 ∉ r.at n q.1.1.by_})
    (fun n => ((atts_finite L.wf r n).prod Set.finite_univ).subset fun q hq => ⟨hq.1, trivial⟩) ?_ ?_).mono ?_
  · rintro n ⟨hp, hs⟩ q ⟨h1, h2⟩
    refine ⟨hs h1, fun h3 => h2 (by_contra fun h4 => ?_)⟩
    obtain ⟨l, D, N', hl, hf, hD, -⟩ := r.lost_loc h3 h4 (by simp)
    have hr := hp _ hl
    cases hf <;> simp [clears, PLabel.rank, Rule.rank] at hD hr
  · rintro n ⟨-, hs⟩ ⟨l, hl, hr⟩
    cases l <;> simp [PLabel.rank] at hr
    case communicate x μ y => cases μ <;> simp [Msg.rank] at hr
    case loc x l =>
      cases l <;> simp [Rule.rank] at hr
      case consent => split at hr <;> simp at hr
      case attempt k g =>
        obtain ⟨a, z, h1, h2, he⟩ := attempt_on L hs hl
        refine ⟨((⟨x, k, a⟩, g), z), ⟨h2, h1⟩, fun h5 => h5.2 ?_⟩
        rw [PRun.at, he, mem_upd]
        simp
  · rintro n ⟨⟨h1, h2⟩, h3⟩
    exact fun l hl => lt_of_le_of_ne (h1 l hl) fun e => h3 ⟨l, hl, e.symm⟩

/-- The messages of a proposer are not sent again, when it takes no transition more. -/
theorem past_sends [Finite Ag] (L : Given S r) {k : ℕ} (h : Ev (Past r k))
    (hadd : ∀ n x l D N, Fires S x (r.at n x) l D N → k < l.rank → ∀ μ y, .send μ y ∈ N → μ.rank ≠ k + 1)
    (hrule : ∀ l : Rule Ag Vol A, l.rank ≠ k + 1) (h0 : k ≠ 0) : Ev (Past r (k + 1)) := by
  refine (past_next L (B := fun _ => True) (h.mono fun n h => ⟨h, trivial⟩)
    (fun _ b => ∃ μ y, b = .send μ y ∧ μ.rank = k + 1) ?_ ?_).mono fun n h => h.1
  · rintro n hp - x b ⟨μ, y, rfl, hμ⟩ h0 h1
    rcases gain_rank hp h0 h1 id with ⟨μ, e', -⟩ | ⟨l, D, N', hl, hf, hN, hr⟩
    · exact absurd e' (by simp)
    · exact hadd n x l D N' hf hr μ y hN hμ
  · rintro n hp - l hl hr
    cases l with
    | communicate x μ y =>
      obtain ⟨h1, h2⟩ := r.at_comm hl
      exact ⟨x, _, ⟨μ, y, rfl, hr⟩, h1, h2⟩
    | loc x l => exact absurd hr (hrule l)
    | _ => simp [PLabel.rank] at hr

theorem Rule.rank_ne (l : Rule Ag Vol A) : l.rank ≠ 7 ∧ l.rank ≠ 14 := by
  cases l <;> simp [Rule.rank] <;> split <;> simp

theorem past_seven [Finite Ag] (L : Given S r) (h : Ev (Past r 6)) : Ev (Past r 7) := by
  refine past_sends L h ?_ (fun l => l.rank_ne.1) (by simp)
  rintro n x l D N hf hr μ y hN
  cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hN hr <;>
    grind [Msg.rank]

theorem past_fourteen [Finite Ag] (L : Given S r) (h : Ev (Past r 13)) : Ev (Past r 14) := by
  refine past_sends L h ?_ (fun l => l.rank_ne.2) (by simp)
  rintro n x l D N hf hr μ y hN
  cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hN hr
  all_goals split at hr <;> simp at hr

/-- The step by the atoms `P`, for rules. -/
theorem past_rule [Finite Ag] (L : Given S r) {k : ℕ} (h : Ev (Past r k)) (P : PAtom Ag Atom Vol A → Prop)
    (ho : ∀ b, P b → ¬ b.Other) (hm : ∀ μ : Msg Ag A, P (.recd μ) → μ.rank ≤ k) (hk : ∀ μ : Msg Ag A, μ.rank ≠ k + 1)
    (hk0 : k ≠ 0)
    (hadd : ∀ n x l D N, Fires S x (r.at n x) l D N → k < l.rank → ∀ b, P b → b ∉ N)
    (hlose : ∀ n x l D N, Fires S x (r.at n x) l D N → l.rank = k + 1 → ∃ b, P b ∧ b ∈ r.at n x ∧ b ∈ D ∧ b ∉ N) :
    Ev (Past r (k + 1)) := by
  refine (past_next L (B := fun _ => True) (h.mono fun n h => ⟨h, trivial⟩) (fun _ b => P b) ?_ ?_).mono fun n h => h.1
  · rintro n hp - x b hb h0 h1
    rcases gain_rank hp h0 h1 (ho b hb) with ⟨μ, rfl, h2⟩ | ⟨l, D, N', hl, hf, hN, hr⟩
    · exact absurd (hm μ hb) (by omega)
    · exact hadd n x l D N' hf hr b hb hN
  · rintro n hp - l hl hr
    cases l with
    | communicate x μ y => exact absurd hr (hk μ)
    | loc x l =>
      obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      obtain ⟨b, h1, h2, h3, h4⟩ := hlose n x l D N' hf hr
      refine ⟨x, b, h1, h2, ?_⟩
      rw [PRun.at, he, mem_upd]
      simp [h3, h4]
    | _ => simp [PLabel.rank] at hr

theorem past_eight [Finite Ag] (L : Given S r) (h : Ev (Past r 7)) : Ev (Past r 8) := by
  refine past_rule L h (fun b => ∃ e g, b = .recd (.att e g)) ?_ ?_ ?_ (by simp) ?_ ?_
  · rintro b ⟨e, g, rfl⟩; exact id
  · rintro μ ⟨e, g, h⟩; cases h; simp [Msg.rank]
  · rintro μ; cases μ <;> simp [Msg.rank]
  · rintro n x l D N hf hr b ⟨e, g, rfl⟩
    cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hr ⊢
  · rintro n x l D N hf hr
    cases hf <;> simp [Rule.rank] at hr
    case lineUp => exact ⟨_, ⟨_, _, rfl⟩, by assumption, by simp, by simp⟩
    all_goals split at hr <;> simp at hr

theorem past_nine [Finite Ag] (L : Given S r) (h : Ev (Past r 8)) : Ev (Past r 9) := by
  refine past_rule L h (fun b => ∃ e g m, b = .line e g m) ?_ ?_ ?_ (by simp) ?_ ?_
  · rintro b ⟨e, g, m, rfl⟩; exact id
  · rintro μ ⟨e, g, m, h⟩; cases h
  · rintro μ; cases μ <;> simp [Msg.rank]
  · rintro n x l D N hf hr b ⟨e, g, m, rfl⟩
    cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hr ⊢
  · rintro n x l D N hf hr
    cases hf <;> simp [Rule.rank] at hr
    case voteNo => exact ⟨_, ⟨_, _, _, rfl⟩, by assumption, by simp, by simp⟩
    all_goals split at hr <;> simp at hr

theorem past_ten [Finite Ag] (L : Given S r) (h : Ev (Past r 9)) : Ev (Past r 10) := by
  refine (h.strict (C := fun n => ∃ l, r.label n = some l ∧ l.rank = 10)
    (Q := fun n => {q : Ag × Att Ag × A × ℕ | .line q.2.1 q.2.2.1 q.2.2.2 ∈ r.at n q.1 ∧
      .busy q.2.1 q.2.2.1 (bindOf S q.2.2.1 q.1 q.2.1) ∉ r.at n q.1}) (fun n => ?_) ?_ ?_).mono ?_
  · refine ((pairs_finite L.wf r n).preimage
      (f := fun q : Ag × Att Ag × A × ℕ => (q.1, PAtom.line q.2.1 q.2.2.1 q.2.2.2)) ?_).subset fun q hq => hq.1
    intro a _ b _ h
    simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
  · rintro n hp ⟨x, e, g, m⟩ ⟨h1, h2⟩
    simp only at h1 h2
    have h3 : .line e g m ∈ r.at n x := by
      by_contra h3
      rcases gain_rank hp h3 h1 id with ⟨μ, e', -⟩ | ⟨l, D, N', hl, hf, hN, hr⟩
      · exact absurd e' (by simp)
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hN hr
    refine ⟨h3, fun h4 => ?_⟩
    obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc h4 h2 (by simp)
    have hr := hp _ hl
    rw [PRun.at, he, mem_upd] at h1
    cases hf <;> simp [clears, PLabel.rank, Rule.rank] at hD hr h1
    case closeAbort => exact h1.2 hD
  · rintro n hp ⟨l, hl, hr⟩
    cases l <;> simp [PLabel.rank] at hr
    case communicate x μ y => cases μ <;> simp [Msg.rank] at hr
    case loc x l =>
      obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      cases hf <;> simp [Rule.rank] at hr
      case consentAgain => split at hr <;> simp at hr
      case voteYes g e m _ h1 _ h2 _ =>
        refine ⟨(x, e, g, m), ⟨h1, h2⟩, fun h5 => h5.2 ?_⟩
        rw [PRun.at, he, mem_upd]
        simp
  · rintro n ⟨h1, h3⟩
    exact fun l hl => lt_of_le_of_ne (h1 l hl) fun e => h3 ⟨l, hl, e.symm⟩

theorem past_eleven [Finite Ag] (L : Given S r) (h : Ev (Past r 10)) : Ev (Past r 11) := by
  refine past_rule L h (fun b => ∃ e, b = .recd (.retry e)) ?_ ?_ ?_ (by simp) ?_ ?_
  · rintro b ⟨e, rfl⟩; exact id
  · rintro μ ⟨e, h⟩; cases h; simp [Msg.rank]
  · rintro μ; cases μ <;> simp [Msg.rank]
  · rintro n x l D N hf hr b ⟨e, rfl⟩
    cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hr ⊢
  · rintro n x l D N hf hr
    cases hf <;> simp [Rule.rank] at hr
    case closeRetry => exact ⟨_, ⟨_, rfl⟩, by assumption, by simp, by simp⟩
    all_goals split at hr <;> simp at hr

theorem past_twelve [Finite Ag] (L : Given S r) (h : Ev (Past r 11)) : Ev (Past r 12) := by
  refine past_rule L h (fun b => ∃ e g, b = .again e g) ?_ ?_ ?_ (by simp) ?_ ?_
  · rintro b ⟨e, g, rfl⟩; exact id
  · rintro μ ⟨e, g, h⟩; cases h
  · rintro μ; cases μ <;> simp [Msg.rank]
  · rintro n x l D N hf hr b ⟨e, g, rfl⟩
    cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hr ⊢
  · rintro n x l D N hf hr
    cases hf <;> simp [Rule.rank] at hr
    case consentAgain => exact ⟨_, ⟨_, _, rfl⟩, by assumption, by simp, by simp⟩

theorem past_thirteen [Finite Ag] (L : Given S r) (h : Ev (Past r 12)) : Ev (Past r 13) := by
  refine (h.strict (C := fun n => ∃ l, r.label n = some l ∧ l.rank = 13)
    (Q := fun n => {q : Ag × Ag × ℕ × A | .recd (.req q.2.1 q.2.2.1 q.2.2.2) ∈ r.at n q.1 ∧
      .recd (.ready ⟨q.2.1, q.2.2.1, 0⟩ q.1) ∉ r.at n q.1}) (fun n => ?_) ?_ ?_).mono ?_
  · refine ((pairs_finite L.wf r n).preimage
      (f := fun q : Ag × Ag × ℕ × A => (q.1, PAtom.recd (Msg.req q.2.1 q.2.2.1 q.2.2.2))) ?_).subset fun q hq => hq.1
    intro a _ b _ h
    simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
  · rintro n hp ⟨x, p, k, g⟩ ⟨h1, h2⟩
    simp only at h1 h2
    have h3 : .recd (.req p k g) ∈ r.at n x := by
      by_contra h3
      rcases gain_rank hp h3 h1 id with ⟨μ, e', h4⟩ | ⟨l, D, N', hl, hf, hN, hr⟩
      · simp only [PAtom.recd.injEq] at e'; subst e'; simp [Msg.rank] at h4
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hN hr
    have h0 := ((r.reqs L.wf n).rec_ok _ _ _ _ h3).2.1
    refine ⟨h3, fun h4 => ?_⟩
    obtain ⟨l, D, N', hl, hf, hD, he⟩ := r.lost_loc h4 h2 (by simp)
    have hr := hp _ hl
    rw [PRun.at, he, mem_upd] at h1
    cases hf <;> simp [clears, PLabel.rank, Rule.rank] at hD hr h1 <;> grind
  · rintro n hp ⟨l, hl, hr⟩
    cases l <;> simp [PLabel.rank] at hr
    case communicate x μ y => cases μ <;> simp [Msg.rank] at hr
    case loc x l =>
      obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      cases hf <;> simp [Rule.rank] at hr
      case consent g p k _ _ h1 _ h2 =>
        refine ⟨(x, p, k, g), ⟨h1, h2⟩, fun h5 => h5.2 ?_⟩
        rw [PRun.at, he, mem_upd]
        simp
      case consentAgain h1 _ =>
        have := (L.inv n).atts_pos _ _ ((r.reqs L.wf n).again_ok _ _ _ h1).1
        omega
  · rintro n ⟨h1, h3⟩
    exact fun l hl => lt_of_le_of_ne (h1 l hl) fun e => h3 ⟨l, hl, e.symm⟩

theorem past_fifteen [Finite Ag] (L : Given S r) (h : Ev (Past r 14)) : Ev (Past r 15) := by
  refine past_rule L h (fun b => ∃ μ, b = .recd μ) ?_ ?_ ?_ (by simp) ?_ ?_
  · rintro b ⟨e, rfl⟩; exact id
  · rintro μ -; cases μ <;> simp [Msg.rank]
  · rintro μ; cases μ <;> simp [Msg.rank]
  · rintro n x l D N hf hr b ⟨e, rfl⟩
    cases hf <;> simp [toGuards, cancelHead, eq_sendTo, Rule.rank] at hr ⊢
  · rintro n x l D N hf hr
    cases hf <;> simp [Rule.rank] at hr
    case consentAgain => split at hr <;> simp at hr
    all_goals exact ⟨_, ⟨_, rfl⟩, by assumption, by simp, by simp⟩

theorem ends_of_three [Finite Ag] (L : Given S r) (h : Ev (Past r 3)) : ∃ n, r.label n = none := by
  obtain ⟨n, hn⟩ := past_fifteen L (past_fourteen L (past_thirteen L (past_twelve L (past_eleven L (past_ten L
    (past_nine L (past_eight L (past_seven L (past_six L (past_five L (past_four L (past_steady L h))))))))))))
  refine ⟨n, ?_⟩
  cases hl : r.label n with
  | none => rfl
  | some l =>
    have h := hn n le_rfl l hl
    exfalso
    cases l <;> simp [PLabel.rank] at h
    case communicate x μ y => cases μ <;> simp [Msg.rank] at h
    case loc x l => cases l <;> simp [Rule.rank] at h <;> split at h <;> simp at h

/-- Proposition (Rest).  "A correct run of `M(𝒢)` over `P` with finitely many transitions by Will and by Decide with the
commit is finite."
Difference: reading.  Decision 219. -/
theorem rest [Finite Ag] (wf : S.WF) (ha : Acts S) (hS : S.Finitary) (hr : r.CorrectWith ∅)
    (hw : Ev fun n => ∀ x v, r.label n ≠ some (.will x v))
    (hc : Ev fun n => ∀ x e g, r.label n ≠ some (.loc x (.commit e g))) : ∃ n, r.label n = none :=
  let L : Given S r := ⟨wf, hr.given⟩
  ends_of_three L (past_three L ha hS (past_two L (past_zero hw hc)))

/-- A run in which no agent wills or asks from some state on is finite: each commit ends a request. -/
theorem rest_of_no_ask [Finite Ag] (L : Given S r) (hw : Ev fun n => ∀ x v, r.label n ≠ some (.will x v))
    (ha : Ev fun n => ∀ x g, r.label n ≠ some (.loc x (.ask g))) : ∃ n, r.label n = none := by
  refine ends_of_three L (((past_two L (past_zero hw ?_)).and ha).mono ?_)
  · refine (ha.strict (C := fun n => ∃ x e g, r.label n = some (.loc x (.commit e g)))
      (Q := fun n => {q : Ag × ℕ | ∃ a g, .asked q.2 a g ∈ r.at n q.1}) (fun n => ?_) ?_ ?_).mono ?_
    · refine (((pairs_finite L.wf r n).preimage
        (f := fun q : Ag × ℕ × ℕ × A => (q.1, PAtom.asked q.2.1 q.2.2.1 q.2.2.2)) ?_).image
          fun q => (q.1, q.2.1)).subset ?_
      · intro a _ b _ h
        simp at h; exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
      · rintro ⟨x, k⟩ ⟨a, g, h⟩; exact ⟨(x, k, a, g), h, rfl⟩
    · rintro n h0 ⟨x, k⟩ ⟨a, g, h1⟩
      by_contra h2
      simp only [Set.mem_ofPred_eq, not_exists] at h2
      rcases r.gain (h2 a g) h1 id with ⟨μ, w, -, e', -⟩ | ⟨l, D, N', hl, hf, hN, -⟩
      · exact absurd e' (by simp)
      · cases hf <;> simp [toGuards, cancelHead, eq_sendTo] at hN
        case ask => exact h0 _ _ hl
        case attempt h4 _ _ _ => obtain ⟨rfl, -, rfl⟩ := hN; exact h2 _ _ h4
        case attemptNext h4 _ _ _ h5 _ => obtain ⟨rfl, -, rfl⟩ := hN; exact h2 _ _ h4
    · rintro n - ⟨x, e, g, hl⟩
      obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
      cases hf with
      | @commit _ k a h1 =>
        refine ⟨(x, k), ⟨a, g, h1⟩, ?_⟩
        rintro ⟨a', g', h2⟩
        rw [PRun.at, he, mem_upd] at h2
        simp at h2
        obtain ⟨h2, h3⟩ := h2
        obtain ⟨rfl, rfl⟩ := (L.inv n).asked_unique _ _ _ _ _ _ h1 h2
        simp at h3
    · rintro n ⟨-, h⟩ x e g hl; exact h ⟨x, e, g, hl⟩
  · rintro n ⟨h1, h2⟩ l hl
    refine lt_of_le_of_ne (h1 l hl) fun hr => ?_
    cases l <;> simp [PLabel.rank] at hr
    case communicate x μ y => cases μ <;> simp [Msg.rank] at hr
    case loc x l =>
      cases l <;> simp [Rule.rank] at hr
      case consent => split at hr <;> simp at hr
      case ask => exact h2 _ _ hl

end Grassroots.IVMAT
