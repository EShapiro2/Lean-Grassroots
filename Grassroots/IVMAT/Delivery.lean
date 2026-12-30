/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): Lemma
(Termination), Lemma (Delivery), Lemma (Attempts that Stay), and that the conditions of an act come
to hold in the local state of each voter ((e) of the proof of Proposition Liveness in a Run with
Stopped Agents).
Source: EShapiro2/IVMAT, commit 1b3d719, sections/cvgi-correct.tex.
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

/-! ## The agents that the stopped agents may hold -/

/-- "The agents that `S` may hold are the least set of agents that has `S` and that has, with a
voter of an act of `𝒢` over `P`, each participant of that act."
Difference: none. -/
inductive MayHold (S : Sys Ag Atom Vol A) (T : Set Ag) : Ag → Prop
  | stop {x} : x ∈ T → MayHold S T x
  | part {g q x} : q ∈ S.voters g → MayHold S T q → x ∈ S.parts g → MayHold S T x

/-- "An act of `𝒢` over `P` is free of `S` if `S` may hold none of its voters."
Difference: none. -/
def FreeOf (S : Sys Ag Atom Vol A) (T : Set Ag) (g : A) : Prop := ∀ v ∈ S.voters g, ¬ MayHold S T v

theorem holding_mayHold : Holding r T {g | ¬ FreeOf S T g} where
  part g g' q h hq hq' := by
    simp only [FreeOf, Set.mem_ofPred_eq, not_forall, not_not] at h ⊢
    obtain ⟨v, h1, h2⟩ := h
    exact ⟨q, hq', .part h1 h2 hq⟩
  agreed m _ r₁ g _ hg v hv ht := by
    simp only [Set.mem_ofPred_eq, not_not] at hg
    exact hg v hv (.stop ht)

/-- Lemma (Termination), item 3, for the acts with a voter that `S` may hold: a proposal in `r` of an
act that is free of `S` ends. -/
theorem termination [Finite Ag] (L : Live S M Δ r T) {n k a : ℕ} {p : Ag} {g : A}
    (h : .prop k a g ∈ r.at n p) (hg : FreeOf S T g) : ∃ N, ∀ m ≥ N, ∀ a g', .prop k a g' ∉ r.at m p :=
  ends L (holding_mayHold (r := r)) ⟨n, a, h⟩ (by simpa using hg)
    fun ht => hg _ ((r.inv L n).prop_voter _ _ _ _ h) (.stop ht)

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

/-- Lemma (Delivery): "Each transaction of an act that is free of `S` that is due at an agent that
is not in `S` is taken by that agent." -/
theorem delivery (L : Live S M Δ r T) {n : ℕ} {q : Ag} {r₁ : Att Ag} {g : A} (hg : FreeOf S T g)
    (hq : q ∉ T) (h : Due (r.state n).conf q r₁ g) :
    ∃ m ≥ n, r.label m = some (.loc q (.closeCommit r₁ g)) := by
  have hp : r₁.by_ ∉ T := fun ht =>
    hg _ ((r.inv L n).atts_voter _ _ ((r.inv L n).due h).1) (.stop ht)
  by_contra hno
  push Not at hno
  refine due_taken (g := g) L hq hp ⟨n, fun m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact by_contra fun h' => hno m hm (due_lost L ih h')

/-! ## The acts that the stopped agents hold in a run -/

/-- "The acts of `𝒢` over `P` that `S` holds in `r` are the least set of acts with three
properties."
Difference: none. -/
inductive Holds (r : PRun S) (T : Set Ag) : A → Prop
  | agreed {m r₁ g} : m ∉ T →
      Ev (fun n => .busy r₁ ∈ r.at n m ∧ .recd (.att r₁ g) ∈ r.at n m) → Holds r T g
  | due {m r₁ g} : m ∉ T → Ev (fun n => Due (r.state n).conf m r₁ g) → Holds r T g
  | part {g g' q} : Holds r T g → q ∈ S.parts g → q ∈ S.voters g' → Holds r T g'

/-- "An act is free in `r` if none of its voters is in `S` and `S` does not hold it in `r`."
Difference: none. -/
def FreeIn (r : PRun S) (T : Set Ag) (g : A) : Prop := (∀ v ∈ S.voters g, v ∉ T) ∧ ¬ Holds r T g

theorem holding_holds : Holding r T {g | Holds r T g} where
  part g g' q h hq hq' := .part h hq hq'
  agreed m hm r₁ g h hg := absurd (.agreed hm h) hg

/-- Lemma (Attempts that Stay). -/
theorem attempts_that_stay [Finite Ag] (L : Live S M Δ r T) {p : Ag} {k : ℕ} {g : A}
    (hact : ActOf r p k g) :
    ((¬ ∃ B, ∀ n a g', ((⟨p, k, a⟩ : Att Ag), g') ∈ (r.hist n).atts → a ≤ B) → Holds r T g) ∧
    (p ∉ T → Ev (fun n => (∃ a, .prop k a g ∈ r.at n p) ∧
      ∀ a g', .recd (.att ⟨p, k, a⟩ g') ∉ r.at n p) → Holds r T g) ∧
    ∀ m ∉ T, ∀ a, Ev (fun n => .recd (.att ⟨p, k, a⟩ g) ∈ r.at n m) → Holds r T g := by
  have h := fun hg => stays L (holding_holds (r := r)) k p g hact hg
  refine ⟨fun h1 => ?_, fun hp h1 => ?_, fun m hm a h1 => ?_⟩ <;> by_contra hg
  · exact h1 (h hg).1
  · exact (h hg).2.2 hp h1
  · exact (h hg).2.1 m hm a h1

/-- An act that is free of `S` is free in `r`. -/
theorem FreeOf.freeIn [Finite Ag] (L : Live S M Δ r T) {g : A} (h : FreeOf S T g) : FreeIn r T g := by
  refine ⟨fun v hv ht => h v hv (.stop ht), fun hh => ?_⟩
  have key : ¬ FreeOf S T g := by
    clear h
    induction hh with
    | @agreed m r₁ g hm h =>
      intro hg
      obtain ⟨N, h0⟩ := id h
      have hat := ((r.inv L N).rec_att _ _ _ (h0 N le_rfl).2).1
      exact (stays L (holding_mayHold (r := r)) r₁.num r₁.by_ g (r.atts_act L hat)
        (by simpa using hg)).2.1 m hm r₁.try_ (h.mono fun n h => h.2)
    | @due m r₁ g hm h =>
      intro hg
      obtain ⟨N, h0⟩ := id h
      exact due_taken L hm (fun ht => hg _ ((r.inv L N).atts_voter _ _
        ((r.inv L N).due (h0 N le_rfl)).1) (.stop ht)) h
    | part _ hq hq' ih => exact (holding_mayHold (r := r)).part _ _ _ ih hq hq'
  exact key h

end Grassroots.IVMAT
