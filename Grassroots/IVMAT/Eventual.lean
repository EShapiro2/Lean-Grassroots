/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 5 (Eventual Consistency):
Proposition (Eventual Consistency).
Source: EShapiro2/IVMAT, commit 1b3d719, sections/eventual-consistency.tex.
-/
import Grassroots.IVMAT.Liveness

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

open Classical in
/-- The acts of the transactions that `m` took in the first `n` transitions, in the order in which `m`
took them. -/
noncomputable def PRun.taken (r : PRun S) (m : Ag) : ℕ → List A
  | 0 => []
  | n + 1 => r.taken m n ++
      (if h : ∃ g, ∃ r₁, r.TakesAt n m r₁ g then [Classical.choose h] else [])

theorem PRun.TakesAt.unique {n : ℕ} {m : Ag} {r₁ r₂ : Att Ag} {g g' : A} (h : r.TakesAt n m r₁ g)
    (h' : r.TakesAt n m r₂ g') : g = g' := by
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h] at h' <;> simp at h' <;> exact h'.2

theorem PRun.taken_of_takes {n : ℕ} {m : Ag} {r₁ : Att Ag} {g : A} (h : r.TakesAt n m r₁ g) :
    r.taken m (n + 1) = r.taken m n ++ [g] := by
  have hex : ∃ g, ∃ r₁, r.TakesAt n m r₁ g := ⟨g, r₁, h⟩
  obtain ⟨r₂, h2⟩ := Classical.choose_spec hex
  simp only [PRun.taken, dite_eq_left hex, h2.unique h]

theorem PRun.taken_of_not {n : ℕ} {m : Ag} (h : ∀ g r₁, ¬ r.TakesAt n m r₁ g) :
    r.taken m (n + 1) = r.taken m n := by
  have hex : ¬ ∃ g, ∃ r₁, r.TakesAt n m r₁ g := fun ⟨g, r₁, h'⟩ => h g r₁ h'
  simp only [PRun.taken, dite_eq_right hex, List.append_nil]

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

theorem PRun.taken_parts (r : PRun S) (wf : S.WF) (n : ℕ) (m : Ag) :
    (∀ g ∈ r.taken m n, m ∈ S.parts g) ∧ (r.taken m n).foldl (S.effect m) ∅ = (r.at n m).app := by
  induction n with
  | zero =>
    refine ⟨by simp [PRun.taken], ?_⟩
    ext a
    simp [PRun.taken, PRun.at, r.init, PState.initial, PLoc.app]
  | succ n ih =>
    rcases r.app_taken wf n m with ⟨h1, h2⟩ | ⟨r₁, g, h1, h2, h3⟩
    · rw [PRun.taken_of_not h2, h1]; exact ih
    · rw [PRun.taken_of_takes h1, h3, List.foldl_append, ih.2]
      refine ⟨fun g' hg' => ?_, rfl⟩
      rcases List.mem_append.1 hg' with h | h
      · exact ih.1 g' h
      · rw [List.mem_singleton.1 h]; exact h2

omit [LinearOrder Ag] in
/-- "A transaction of an act that `m` is a recipient of adds deliveries at `m`, and each act that `m` is a
voter of changes no delivery at `m`." -/
theorem effect_union (hΔ : S.HasDeliveries Δ) {m : Ag} {g : A} (hg : m ∈ S.voters g) {s D : Set Atom}
    (hD : D ⊆ Δ m) : S.effect m (s ∪ D) g = S.effect m s g ∪ D := by
  obtain ⟨h1, h2⟩ := hΔ.voter_same g m hg s D hD
  rw [Sys.effect, h1, h2, Sys.effect]
  ext a
  have := fun ha : a ∈ S.del g m s => fun hd : a ∈ D => hΔ.voter_del g m hg s a ha (hD hd)
  simp only [Set.mem_union, Set.mem_sdiff]
  tauto

omit [LinearOrder Ag] in
theorem effect_recipient (hΔ : S.HasDeliveries Δ) {m : Ag} {g : A} (hp : m ∈ S.parts g)
    (hg : m ∉ S.voters g) (s : Set Atom) : S.effect m s g = s ∪ S.add g m ∅ := by
  rw [Sys.effect, hΔ.recipient_del g m s hp hg, Set.sdiff_empty, hΔ.recipient_same g m s ∅ hp hg]

open Classical in
/-- A sequence of transactions produces what those of the acts that `m` is a voter of produce, with the
deliveries that the others add. -/
theorem foldl_effect (hΔ : S.HasDeliveries Δ) {m : Ag} : ∀ (l : List A) (s : Set Atom),
    (∀ g ∈ l, m ∈ S.parts g) → l.foldl (S.effect m) s =
      (l.filter (fun g => decide (m ∈ S.voters g))).foldl (S.effect m) s ∪
        {a | ∃ g ∈ l, m ∉ S.voters g ∧ a ∈ S.add g m ∅} := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro s _; simp
  | append_singleton l g ih =>
    intro s hl
    have ih := ih s fun g hg => hl g (List.mem_append_left _ hg)
    have hD : {a | ∃ g ∈ l, m ∉ S.voters g ∧ a ∈ S.add g m ∅} ⊆ Δ m := by
      rintro a ⟨g, hg, hv, ha⟩
      exact hΔ.recipient_add g m ∅ (hl g (List.mem_append_left _ hg)) hv ha
    rw [List.foldl_append, ih, List.filter_append, List.foldl_append]
    by_cases hg : m ∈ S.voters g
    · simp only [List.foldl_cons, List.foldl_nil, List.filter_cons, hg, decide_true, ite_true,
        List.filter_nil]
      rw [effect_union hΔ hg hD]
      congr 1
      ext a
      simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨g', h, h'⟩ => ⟨g', .inl h, h'⟩, fun ⟨g', h, h'⟩ =>
        ⟨g', h.resolve_right (fun e => h'.1 (e ▸ hg)), h'⟩⟩
    · simp only [List.foldl_cons, List.foldl_nil, List.filter_cons, hg, decide_false,
        List.filter_nil, Bool.false_eq_true, ite_false]
      rw [effect_recipient hΔ (hl g (by simp)) hg, Set.union_assoc]
      congr 1
      ext a
      simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, Set.mem_union]
      constructor
      · rintro (⟨g', h, h'⟩ | h)
        · exact ⟨g', .inl h, h'⟩
        · exact ⟨g, .inr rfl, hg, h⟩
      · rintro ⟨g', h | rfl, h'⟩
        · exact .inl ⟨g', h, h'⟩
        · exact .inr h'.2

open Classical in
/-- Proposition (Eventual Consistency), item 2.
"Let `m` be an agent in a state of a run of `𝒢^P` over `P`.  Let a sequence have the transactions that `m`
took, with those of the acts that `m` is a voter of in the order in which `m` took them.  Then the
sequence produces the local state of `m` from the empty set."
Difference: reading.  Decision 146. -/
theorem eventual_consistency_state (wf : S.WF) (hΔ : S.HasDeliveries Δ) (r : PRun S) (n : ℕ) (m : Ag)
    {l : List A} (hl : l.Perm (r.taken m n))
    (hv : l.filter (fun g => decide (m ∈ S.voters g)) =
      (r.taken m n).filter (fun g => decide (m ∈ S.voters g))) :
    l.foldl (S.effect m) ∅ = (r.at n m).app := by
  obtain ⟨h1, h2⟩ := r.taken_parts wf n m
  rw [← h2, foldl_effect hΔ _ _ h1, foldl_effect hΔ l _ fun g hg => h1 g (hl.mem_iff.1 hg), hv]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, hl.mem_iff]

omit [LinearOrder Ag] in
/-- With no stopped agent each act is free. -/
theorem freeOf_empty (g : A) : FreeOf S ∅ g := by
  rintro v - h
  induction h with
  | stop h => exact h
  | part _ _ _ ih => exact ih

/-- Proposition (Eventual Consistency), item 1.
"In a correct run of `𝒢^P` over `P`, each transaction that is decided is taken by each participant of its
act."
Difference: none. -/
theorem eventual_consistency_taken [Finite Ag] (L : Live S M Δ r ∅) {n : ℕ} {p : Ag} {r₁ : Att Ag}
    {g : A} (h : r.label n = some (.loc p (.commit r₁ g))) {q : Ag} (hq : q ∈ S.parts g) :
    ∃ m ≥ n, r.TakesAt m q r₁ g := by
  by_cases hqp : q = p
  · subst hqp; exact ⟨n, le_refl n, .inl h⟩
  · obtain ⟨D, N, hf, he, -⟩ := r.at_loc h
    have hdue : Due (r.state (n + 1)).conf q r₁ g := by
      cases hf with
      | commit h1 h2 h3 =>
        refine .inr ⟨p, ?_⟩
        rw [he, mem_upd]
        simp [hq, hqp]
    obtain ⟨m, hm, hl⟩ := delivery L (freeOf_empty g) (by simp) hdue
    exact ⟨m, by omega, .inr hl⟩

end Grassroots.IVMAT
