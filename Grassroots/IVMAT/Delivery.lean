/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): Lemma
(Termination), Lemma (Delivery), and that the conditions of an act come
to hold in the local state of each voter ((e) of the proof of Proposition Liveness in a Run with
Stopped Agents).
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Stay
import Grassroots.IVMAT.Refusals

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} [LinearOrder Ag] {M : Names S}
  {Δ : Ag → Set Atom} {r : PRun S} {T : Set Ag} {X : Set A}

theorem PRun.refs_of (wf : S.WF) (r : PRun S) (n : ℕ) : Refs S (r.state n).conf (r.hist n) := by
  induction n with
  | zero => rw [r.init]; exact Refs.initial
  | succ n ih =>
    have h := (r.facts wf n).1
    have K := (r.facts wf n).2
    show Refs S _ ((r.hist n).after _ (r.label n))
    cases hl : r.label n with
    | none => rw [(r.stop n hl).1]; exact ih
    | some l =>
      have hs := r.step n l hl
      generalize r.state n = s at *
      generalize r.state (n + 1) = s' at *
      cases hs with
      | will => exact ih
      | unwill => exact ih
      | join =>
        refine ih.other ?_
        intro y b hb
        simp only [Function.update_apply]
        split
        · subst_vars; cases b <;> simp_all [PAtom.Other]
        · rfl
      | meet =>
        refine ih.other ?_
        intro y b hb
        simp only [Function.update_apply]
        split
        · subst_vars; cases b <;> simp_all [PAtom.Other]
        · rfl
      | create => exact ih.other (by intro y b hb; cases b <;> simp_all [PAtom.Other])
      | communicate hxy _ _ hm => exact ih.communicate K h hxy hm
      | loc _ hf => rw [Hist.after_loc h hf]; exact ih.loc wf h K hf

theorem PRun.refs (L : Live S M Δ r T) (n : ℕ) : Refs S (r.state n).conf (r.hist n) :=
  r.refs_of L.wf n

/-- "Each proposal … ends", of an act that is not of `X`. -/
theorem ends [Finite Ag] (L : Live S M Δ r T) (hX : Holding r T X) {k : ℕ} {p : Ag} {g : A}
    (hact : ActOf r p k g) (hg : g ∉ X) (hp : p ∉ T) :
    Ev fun n => ∀ a g', .prop k a g' ∉ r.at n p := by
  obtain ⟨⟨B, hB⟩, h2, h3⟩ := stays L hX k p g hact hg
  refine (r.prop_ends L hact).resolve_left fun h => h3 hp (h.and ?_)
  refine (Ev.all (Set.finite_le_nat B) (P := fun a n => .recd (.att ⟨p, k, a⟩ g) ∉ r.at n p)
    fun a _ => (r.rec_ends L p _ _).resolve_left (h2 p hp a)).mono ?_
  intro n hn a g'' hh
  have hat := ((r.inv L n).rec_att _ _ _ hh).1
  have e := ActOf.unique L (r.atts_act L hat) hact
  subst e
  exact hn a (hB _ _ _ hat) hh

/-! ## Transactions that are due -/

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
      cases hf <;> simp at hD <;> simp [*]
      case clear h3 _ _ => subst hD; simp at h3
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

theorem due_ends (L : Live S M Δ r T) (q : Ag) (r₁ : Att Ag) (g : A) :
    Ev (fun n => Due (r.state n).conf q r₁ g) ∨ Ev (fun n => ¬ Due (r.state n).conf q r₁ g) := by
  by_cases h0 : ∃ n, Due (r.state n).conf q r₁ g
  · obtain ⟨n₀, h0⟩ := h0
    by_cases hall : ∃ N, N ≥ n₀ ∧ ¬ Due (r.state N).conf q r₁ g
    · obtain ⟨N, hN, h1⟩ := hall
      right
      refine ⟨N, fun n hn => ?_⟩
      have hcom : r₁ ∈ (r.hist N).com := (r.hist_mono hN).2.1 ((r.inv L n₀).due h0).2.1
      induction n, hn using Nat.le_induction with
      | base => exact h1
      | succ n hn ih =>
        have hc := (r.hist_mono hn).2.1 hcom
        have K := r.inv L n
        have M' := r.msgs L n
        unfold Due at ih ⊢
        push Not at ih ⊢
        constructor
        · intro h2
          rcases r.gained ih.1 h2 id with ⟨μ, y, -, e, h3⟩ | ⟨l, D, N, hl, hf, hN⟩
          · simp only [PAtom.recd.injEq] at e; subst e; exact ih.2 _ h3
          · cases hf <;> simp at hN
        · intro y h2
          rcases r.gained (ih.2 y) h2 id with ⟨μ, y, -, e, h3⟩ | ⟨l, D, N, hl, hf, hN⟩
          · exact absurd e (by simp)
          · cases hf <;> simp at hN
            case commit h3 h4 _ _ _ _ _ =>
              obtain ⟨-, -, rfl, rfl⟩ := hN
              exact ((K.rec_att _ _ _ h4).2.2 h3.symm).1 hc
    · push Not at hall
      exact .inl ⟨n₀, hall⟩
  · push Not at h0
    exact .inr ⟨0, fun n _ => h0 n⟩

/-- Lemma (Delivery), of a proposer that did not stop. -/
theorem due_taken (L : Live S M Δ r T) {q : Ag} {r₁ : Att Ag} {g : A} (hq : q ∉ T)
    (hp : r₁.by_ ∉ T) : ¬ Ev fun n => Due (r.state n).conf q r₁ g := by
  rintro ⟨N, h⟩
  -- it arrives
  obtain ⟨m, hm, h1⟩ : ∃ m ≥ N, .recd (.commit r₁ g) ∈ r.at m q := by
    rcases h N le_rfl with h1 | ⟨y, h1⟩
    · exact ⟨N, le_rfl, h1⟩
    · have e := ((r.inv L N).commit_send _ _ _ _ h1).1
      subst e
      exact L.correct.arrives L.wf M h1 hp hq
  obtain ⟨n, hn, g', hl⟩ := commit_closed L hq ((r.inv L m).due (.inl h1)).2.2.1 h1
  have h2 := h n (by omega)
  have h3 := h (n + 1) (by omega)
  obtain ⟨D, N', hf, he, -⟩ := r.at_loc hl
  have I := r.inv L n
  have hrec : .recd (.commit r₁ g') ∈ r.at n q := by cases hf <;> assumption
  obtain ⟨h4, -, -, -, -, h5⟩ := I.commit_rec _ _ _ hrec
  have e := I.atts_fun _ _ _ (I.due h2).1 h4
  subst e
  rcases h3 with h3 | ⟨y, h3⟩
  · rw [he, mem_upd] at h3
    cases hf <;> simp at h3
  · by_cases h6 : .send (.commit r₁ g) q ∈ r.at n y
    · exact h5 _ h6
    · rcases r.gained h6 h3 id with ⟨μ, y, -, e, -⟩ | ⟨l, D, N, hl', hf', hN⟩
      · exact absurd e (by simp)
      · rw [hl] at hl'
        simp only [Option.some.injEq, PLabel.loc.injEq] at hl'
        obtain ⟨rfl, rfl⟩ := hl'
        cases hf' <;> simp at hN

/-- Lemma (Delivery).  "Let `q` and `m` be agents that are not in `S`.  Each transaction of an attempt by `q`
that is due at `m` is taken by `m`."
Difference: none. -/
theorem delivery (L : Live S M Δ r T) {n : ℕ} {q : Ag} {r₁ : Att Ag} {g : A} (hp : r₁.by_ ∉ T)
    (hq : q ∉ T) (h : Due (r.state n).conf q r₁ g) :
    ∃ m ≥ n, r.label m = some (.loc q (.closeCommit r₁ g)) := by
  by_contra hno
  push Not at hno
  refine due_taken (g := g) L hq hp ⟨n, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact by_contra fun h' => hno m hm (due_lost L ih h')

/-! ## The acts that the stopped agents hold in a run -/

/-- "The acts that `S` holds in `r` are the least set of acts of `𝒢` over `P` with three properties.  It has
each act with a voter in `S` and with an attempt to which one agent that is not in `S` agreed in every state
of a suffix of `r`.  It has each act with a voter in `S` and with a transaction that is due at one agent that
is not in `S` in every state of a suffix of `r`.  Let an act `g` conflict, at a voter of `g` that is not in
`S`, with an act of the set.  The set has `g` if `g` has a proposal, or an attempt in the record of one agent
that is not in `S`, that is there in every state of a suffix of `r`."
Difference: none. -/
inductive Holds (r : PRun S) (T : Set Ag) : A → Prop
  | agreed {m r₁ g v} : m ∉ T →
      Ev (fun n => .busy r₁ ∈ r.at n m ∧ .recd (.att r₁ g) ∈ r.at n m) → v ∈ S.voters g → v ∈ T →
      Holds r T g
  | due {m r₁ g v} : m ∉ T → Ev (fun n => Due (r.state n).conf m r₁ g) → v ∈ S.voters g → v ∈ T →
      Holds r T g
  | waits {g g' q} : Holds r T g' → q ∈ S.voters g → q ∉ T → S.conflict g' g q → Lasts r T g → Holds r T g

/-- "An act is free in `r` if none of its voters is in `S` and it conflicts at none of them with an act that
`S` holds in `r`."
Difference: none. -/
def FreeIn (r : PRun S) (T : Set Ag) (g : A) : Prop :=
  (∀ v ∈ S.voters g, v ∉ T) ∧ ∀ v ∈ S.voters g, ∀ g', S.conflict g' g v → ¬ Holds r T g'

/-- An act that is free in `r` is not one that `S` holds in `r`: it conflicts with itself at its voters. -/
theorem FreeIn.not_holds {g : A} (h : FreeIn r T g) (wf : S.WF) : ¬ Holds r T g := by
  obtain ⟨v, hv⟩ : (S.voters g).Nonempty := by
    by_cases hg : S.guards g = ∅
    · exact ⟨_, wf.proposer_voter g hg⟩
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hg
      exact ⟨x, wf.guards_voters g hx⟩
  exact h.2 v hv g (wf.conflict_refl hv)

theorem holding_holds : Holding r T {g | Holds r T g} where
  lasts g g' q h hl hq hT hc h' := h (.waits h' hq hT hc hl)
  agreed m hm r₁ g h hg v hv ht := hg (.agreed hm h hv ht)

/-- A transaction that is due without end at an agent that did not stop is of an attempt by an agent of `S`. -/
theorem holds_due (L : Live S M Δ r T) {q : Ag} (hq : q ∉ T) {r₁ : Att Ag} {g : A}
    (h : Ev fun n => Due (r.state n).conf q r₁ g) : Holds r T g := by
  by_cases hp : r₁.by_ ∈ T
  · obtain ⟨N, h1⟩ := id h
    exact .due hq h ((r.inv L N).atts_voter _ _ ((r.inv L N).due (h1 N le_rfl)).1) hp
  · exact (due_taken L hq hp h).elim

/-- Agents of the empty set hold no act. -/
theorem not_holds_empty (g : A) : ¬ Holds r ∅ g := by
  intro h
  induction h with
  | agreed _ _ _ h => exact h
  | due _ _ _ h => exact h
  | waits _ _ _ _ _ ih => exact ih

/-- Lemma (Termination), items 1 to 3, of the proposal `k` of `p`, of an act that `S` does not hold in `r`. -/
theorem termination [Finite Ag] (L : Live S M Δ r T) {p : Ag} {k : ℕ} {g : A} (hact : ActOf r p k g)
    (hg : ¬ Holds r T g) :
    (∃ B, ∀ n a g', ((⟨p, k, a⟩ : Att Ag), g') ∈ (r.hist n).atts → a ≤ B) ∧
    (∀ m ∉ T, ∀ a, ¬ Ev fun n => .recd (.att ⟨p, k, a⟩ g) ∈ r.at n m) ∧
    (p ∉ T → Ev fun n => ∀ a g', .prop k a g' ∉ r.at n p) := by
  obtain ⟨h1, h2, -⟩ := stays L (holding_holds (r := r)) k p g hact hg
  exact ⟨h1, h2, ends L holding_holds hact hg⟩

end Grassroots.IVMAT
