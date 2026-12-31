/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4: the local state of an agent changes only
when it takes a transaction, and `unchanged(e)`.
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Unwilling

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} [LinearOrder Ag] {S : Sys Ag Atom Vol A} {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag}

/-- The agent `m` takes a transaction of the act `g` in transition `n`: "by Decide or by Close". -/
def PRun.TakesAt (r : PRun S) (n : ℕ) (m : Ag) (r₁ : Att Ag) (g : A) : Prop :=
  r.label n = some (.loc m (.commit r₁ g)) ∨ r.label n = some (.loc m (.closeCommit r₁ g))

/-- The local state that the transaction of `g` produces from `s` at `m`: it "removes and then adds
the literals of its `H_m`". -/
def Sys.effect (S : Sys Ag Atom Vol A) (m : Ag) (s : Set Atom) (g : A) : Set Atom :=
  (s \ S.del g m s) ∪ S.add g m s

/-- "The local state of `m` changes only when `m` takes a transaction, by Decide or by Close, which
removes and then adds the literals of its `H_m`." -/
theorem PRun.app_taken (r : PRun S) (wf : S.WF) (n : ℕ) (m : Ag) :
    ((r.at (n + 1) m).app = (r.at n m).app ∧ ∀ g r₁, ¬ r.TakesAt n m r₁ g) ∨
    ∃ r₁ g, r.TakesAt n m r₁ g ∧ m ∈ S.parts g ∧
      (r.at (n + 1) m).app = S.effect m (r.at n m).app g := by
  by_cases h : ∃ g, ∃ r₁, r.TakesAt n m r₁ g
  · right
    obtain ⟨g, r₁, h⟩ := h
    have I := (r.facts wf n).1
    refine ⟨r₁, g, h, ?_⟩
    rcases h with h | h
    · obtain ⟨D, N, hf, he, -⟩ := r.at_loc h
      cases hf with
      | commit h1 h2 h3 =>
        refine ⟨h1 ▸ wf.voters_parts _ (I.atts_voter _ _ (I.rec_att _ _ _ h2).1), ?_⟩
        ext b; simp only [Sys.effect, PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp
    · obtain ⟨D, N, hf, he, -⟩ := r.at_loc h
      cases hf with
      | closeVoter h1 h2 h3 h4 h5 h6 =>
        refine ⟨wf.voters_parts _ h1, ?_⟩
        ext b; simp only [Sys.effect, PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp
      | closeRecipient h1 h2 h3 =>
        refine ⟨h1, ?_⟩
        ext b; simp only [Sys.effect, PRun.at, he, mem_app, Set.mem_union, Set.mem_sdiff, mem_upd]; simp
  · left
    push Not at h
    refine ⟨?_, h⟩
    have hrule : ∀ l D N, r.label n = some (.loc m l) → Fires S m (r.at n m) l D N →
        ∀ a, PAtom.app a ∉ D ∧ PAtom.app a ∉ N := by
      intro l D N hl hf a
      cases hf <;> first
        | exact absurd (Or.inl hl) (h _ _)
        | exact absurd (Or.inr hl) (h _ _)
        | (constructor <;> simp)
    ext a
    simp only [mem_app]
    constructor
    · intro h2
      by_contra h1
      rcases r.gained h1 h2 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · exact (hrule l D N hl hf a).2 hN
    · intro h1
      by_contra h2
      rcases r.lost h1 h2 with ⟨μ, y, -, e⟩ | ⟨l, D, N, hl, hf, hD⟩
      · exact absurd e (by simp)
      · exact (hrule l D N hl hf a).1 hD

/-- A transaction that an agent takes removes each of its atoms of `unchanged`. -/
theorem PRun.TakesAt.changed {n : ℕ} {x : Ag} {r₂ : Att Ag} {g : A} (h : r.TakesAt n x r₂ g) (r₁ : Att Ag) :
    .unchanged r₁ ∉ r.at (n + 1) x := by
  intro h'
  rcases h with h | h <;> obtain ⟨D, N, hf, he, -⟩ := r.at_loc h <;> rw [PRun.at, he, mem_upd] at h' <;>
    cases hf <;> simp at h'

/-- The agent has a vote no on the attempt in its record, or has a refusal of it by itself. -/
def Refuses (g : A) (r₁ : Att Ag) (x : Ag) (s : PLoc Ag Atom Vol A) : Prop :=
  x ≠ r₁.by_ ∧ .recd (.no r₁ g x) ∈ s ∨ x = r₁.by_ ∧ .refused g r₁ x ∈ s

theorem PRun.unchanged_new (L : Live S M Δ r T) {n : ℕ} {x : Ag} {r₁ : Att Ag} {g : A}
    (h : .unchanged r₁ ∈ r.at (n + 1) x) (hr : Refuses g r₁ x (r.at (n + 1) x))
    (hno : ¬ (.unchanged r₁ ∈ r.at n x ∧ Refuses g r₁ x (r.at n x))) :
    ¬ S.cond g x (r.at n x).app ∧ Free S g x (r.at n x) := by
  have I := r.inv L n; have K := r.msgs L n; have R := r.refs L n
  -- who adds the vote or the refusal
  have add : ¬ Refuses g r₁ x (r.at n x) → ¬ S.cond g x (r.at n x).app ∧ Free S g x (r.at n x) := by
    intro h0
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : .recd (.no r₁ g x) ∉ r.at n x := fun h3 => h0 (.inl ⟨h1, h3⟩)
      rcases r.gained h3 h2 id with ⟨μ, y, -, e, h4⟩ | ⟨l, D, N, hl, hf, hN⟩
      · simp only [PAtom.recd.injEq] at e; subst e; exact absurd (R.no_from _ _ _ _ _ h4).2 h1
      · cases hf <;> simp at hN
        case voteNo a1 a2 a3 a4 a5 a6 a7 => obtain ⟨rfl, rfl⟩ := hN; exact ⟨a5, a6⟩
    · have h3 : .refused g r₁ x ∉ r.at n x := fun h3 => h0 (.inr ⟨h1, h3⟩)
      rcases r.gained h3 h2 id with ⟨μ, y, -, e, h4⟩ | ⟨l, D, N, hl, hf, hN⟩
      · exact absurd e (by simp)
      · cases hf <;> simp at hN
        case abortNo a1 a2 a3 a4 a5 =>
          obtain ⟨rfl, rfl, rfl⟩ := hN; exact absurd h1 (K.no_rec _ _ _ _ a5).2.2
        case dropNo a1 a2 a3 a4 a5 => obtain ⟨rfl, -⟩ := hN; exact ⟨a3, a4⟩
  by_cases h0 : Refuses g r₁ x (r.at n x)
  · -- the vote or the refusal is there: it is a vote on the same act
    have h3 : .unchanged r₁ ∉ r.at n x := fun h3 => hno ⟨h3, h0⟩
    rcases r.gained h3 h id with ⟨μ, y, -, e, h4⟩ | ⟨l, D, N, hl, hf, hN⟩
    · exact absurd e (by simp)
    · cases hf <;> simp at hN
      case voteNo a1 a2 a3 a4 a5 a6 a7 =>
        subst hN
        rcases h0 with ⟨-, b2⟩ | ⟨b1, -⟩
        · have e := I.atts_fun _ _ _ (K.no_rec _ _ _ _ b2).1 (I.rec_att _ _ _ a3).1
          subst e; exact ⟨a5, a6⟩
        · exact absurd b1 a2
      case dropNo a1 a2 a3 a4 a5 =>
        subst hN
        rcases h0 with ⟨b1, -⟩ | ⟨-, b2⟩
        · exact absurd rfl b1
        · exact absurd a1 ((R.refused_num _ _ _ _ b2).1 _ _)
  · exact add h0

/-- An agent with `unchanged(e)` has in its local state what it had when it voted no on `e`, or removed the
proposal of `e` with a refusal.  So a condition of the act still fails there. -/
theorem PRun.unchanged_cond (L : Live S M Δ r T) (n : ℕ) {x : Ag} {r₁ : Att Ag} {g : A}
    (h : .unchanged r₁ ∈ r.at n x) (hr : Refuses g r₁ x (r.at n x)) : ¬ S.cond g x (r.at n x).app := by
  induction n with
  | zero => simp [PRun.at, r.init, PState.initial] at h
  | succ n ih =>
    have e : (r.at (n + 1) x).app = (r.at n x).app :=
      (r.app_taken L.wf n x).elim (fun h1 => h1.1) fun ⟨_, _, h1, _⟩ => absurd h (h1.changed r₁)
    rw [e]
    by_cases h0 : .unchanged r₁ ∈ r.at n x ∧ Refuses g r₁ x (r.at n x)
    · exact ih h0.1 h0.2
    · exact (r.unchanged_new L h hr h0).1

/-- Attempt and the vote yes have `¬x:busy(e)` in their bodies (W5 of the Calculus).  It holds in each state of a
run in which their other atoms hold.  So `Fires` does not have it.  Decision 218. -/
theorem PRun.not_busy (L : Live S M Δ r T) {n : ℕ} {x : Ag} {g : A} :
    (∀ k a, .prop k a g ∈ r.at n x → .busy ⟨x, k, a + 1⟩ ∉ r.at n x) ∧
    ∀ e, x ∈ S.voters g → .recd (.att e g) ∈ r.at n x → Free S g x (r.at n x) → .busy e ∉ r.at n x := by
  have I := r.inv L n
  refine ⟨fun k a h hb => ?_, fun e hv h hf hb => hf e g hb h (L.wf.conflict_refl hv)⟩
  obtain ⟨g', h1, -⟩ := I.busy_rec _ _ hb
  exact absurd (I.atts_prop _ _ _ _ (I.rec_att _ _ _ h1).1 h).1 (by simp)

end Grassroots.IVMAT
