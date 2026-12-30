/-
The examples that show where a statement or a definition of GLP or IGLP fails, and the repaired
one on the same example.
Sources: EShapiro2/GLP-ICLP-2026, commit 23f5421, sections/glp.tex and appendix-proofs.tex;
EShapiro2/CGLP, commit f0baae5, sections/concurrent-glp.tex and dglp.tex.
-/
import Grassroots.GLP.Semantics

namespace Grassroots.GLP.Faults

/-- `f(t₁,…,tₙ)`. -/
def app (f : String) (ts : List Term) : Term := .fn f (ts.foldr .pair .nil)

abbrev W (n : Nat) : Term := .var (.w n)
abbrev R (n : Nat) : Term := .var (.r n)

/-- "acyclic": the readers can be ranked so that each reader has a higher rank than those in the
term assigned to it. -/
def Acyclic (s : Asg) : Prop :=
  ∃ rank : Nat → Nat, ∀ p ∈ s, ∀ k, p.2.occ (.r k) ≠ 0 → rank k < rank p.1

/-- The configurations of the runs from `c₀` in which each Reduce is acyclic. -/
inductive AReach (P : List Clause) (c₀ : Config) : Config → Prop where
  | init : AReach P c₀ c₀
  | reduce {c c'} : AReach P c₀ c → Reduce P c c' → Acyclic c'.sub → AReach P c₀ c'
  | communicate {c c'} : AReach P c₀ c → Communicate c c' → AReach P c₀ c'

/-! ### Monotonicity -/

/-- `p(f(X?), X).  q(g(X?), X).` -/
def monP : List Clause := [⟨app "p" [app "f" [R 0], W 0], [], false⟩, ⟨app "q" [app "g" [R 0], W 0], [], false⟩]

/-- `p(Y, Z?), q(Z, Y?)`, with `Y` the variable 1 and `Z` the variable 2. -/
def mon₀ : Config := ⟨[app "p" [W 1, R 2], app "q" [W 2, R 1]], []⟩

/-- After `p` is reduced: `q(Z, Y?)`, and `Y? := f(Z?)`. -/
def mon₁ : Config := ⟨[app "q" [W 2, R 1]], [(1, app "f" [R 2])]⟩

/-- After `Y?` is communicated: `q(Z, f(Z?))`. -/
def mon₂ : Config := ⟨[app "q" [W 2, app "f" [R 2]]], [(1, app "f" [R 2])]⟩

theorem mon_reduce_p : Reduce monP mon₀ mon₁ ∧ Acyclic mon₁.sub := by
  constructor
  · refine Reduce.mk [] [app "q" [W 2, R 1]] (app "p" [W 1, R 2]) [] [] _
      ⟨app "p" [app "f" [R 0], W 0], [], false⟩ (· + 3)
      ⟨[(1, app "f" [R 3])], [(3, R 2)]⟩ rfl (by simp) (by intro i j h; simpa using h) ?_ rfl
    intro v hv
    cases v <;> rename_i k <;>
      simp [Clause.occ, Clause.ren, app, Term.bind, renV, Term.occ, occs] at hv <;> subst hv <;>
      decide
  · exact ⟨fun n => if n = 1 then 1 else 0, by
      intro p hp k hk
      simp [mon₁] at hp; subst hp
      simp [app, Term.occ] at hk; subst hk; decide⟩

theorem mon_reduce_q : ∃ c, Reduce monP mon₀ c ∧ Acyclic c.sub ∧ c.goals = [app "p" [W 1, R 2]] := by
  refine ⟨⟨[app "p" [W 1, R 2]], [(2, app "g" [R 1])]⟩, ?_, ?_, rfl⟩
  · refine Reduce.mk [app "p" [W 1, R 2]] [] (app "q" [W 2, R 1]) []
      [⟨app "p" [app "f" [R 0], W 0], [], false⟩] [] ⟨app "q" [app "g" [R 0], W 0], [], false⟩ (· + 3)
      ⟨[(2, app "g" [R 3])], [(3, R 1)]⟩ rfl ?_ (by intro i j h; simpa using h) ?_ rfl
    · intro C' hC ρ'
      simp at hC; subst hC
      simp [Clause.ren, app, Term.bind, tmatch]
    · intro v hv
      cases v <;> rename_i k <;>
        simp [Clause.occ, Clause.ren, app, Term.bind, renV, Term.occ, occs] at hv <;> subst hv <;>
        decide
  · exact ⟨fun n => if n = 2 then 1 else 0, by
      intro p hp k hk
      simp at hp; subst hp
      simp [app, Term.occ] at hk; subst hk; decide⟩

theorem mon_stuck {c c' : Config} (h : c = mon₁ ∨ c = mon₂) (s : Reduce monP c c') :
    ¬ Acyclic c'.sub := by
  obtain ⟨G₁, G₂, A, σ, P₁, P₂, C, ρ, m, eP, hf, inj, fr, hm⟩ := s
  have hC : C ∈ monP := by rw [eP]; simp
  rintro ⟨rank, hr⟩
  have hA : (A = app "q" [W 2, R 1] ∨ A = app "q" [W 2, app "f" [R 2]]) ∧
      σ = [(1, app "f" [R 2])] := by
    rcases h with h | h <;> simp only [mon₁, mon₂, Config.mk.injEq] at h <;>
      obtain ⟨h, rfl⟩ := h <;> cases G₁ <;> simp at h <;> simp [h]
  obtain ⟨hA, rfl⟩ := hA
  simp only [monP, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hA with rfl | rfl <;> rcases hC with rfl | rfl <;>
    simp [Clause.ren, app, Term.bind, renV, tmatch] at hm <;> subst hm
  · have a := hr (1, app "f" [R 2]) (by simp) 2 (by decide)
    have b := hr (2, app "g" [R 1]) (by
      simp [Asg.close, app, Term.bind, Asg.onR, look]) 1 (by decide)
    simp only at a b; omega
  · have b := hr (2, app "g" [app "f" [R 2]]) (by
      simp [Asg.close, app, Term.bind, Asg.onR, look]) 2 (by decide)
    simp only at b; omega

/-- Proposition (Monotonicity): "if unit goal `A` can reduce with clause `C` at step `i`, then
either an instance of `A` has been reduced by step `j > i`, or an instance of `A` can still reduce
with `C` at step `j`."  It fails.  In `p(Y, Z?), q(Z, Y?)` each of the two unit goals can be
reduced; after `p` is reduced, `q` is never reduced: each Reduce of it is cyclic.
Difference: none.  Decision 119. -/
theorem monotonicity_fails :
    (∃ c, Reduce monP mon₀ c ∧ Acyclic c.sub ∧ c.goals = [app "p" [W 1, R 2]]) ∧
    (Reduce monP mon₀ mon₁ ∧ Acyclic mon₁.sub) ∧
    ∀ c, AReach monP mon₁ c → c.goals ≠ [] ∧ ∀ c', Reduce monP c c' → ¬ Acyclic c'.sub := by
  refine ⟨mon_reduce_q, mon_reduce_p, ?_⟩
  have key : ∀ c, AReach monP mon₁ c → c = mon₁ ∨ c = mon₂ := by
    intro c r
    induction r with
    | init => exact .inl rfl
    | reduce _ s a ih => exact absurd a (mon_stuck ih s)
    | communicate _ s ih =>
      obtain ⟨G, σ, n, T, hT, hn⟩ := s
      rcases ih with h | h <;> simp only [mon₁, mon₂, Config.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> simp at hT <;> obtain ⟨rfl, rfl⟩ := hT
      · right; rfl
      · exact absurd (by decide) hn
  intro c r
  refine ⟨?_, fun c' s => mon_stuck (key c r) s⟩
  rcases key c r with rfl | rfl <;> simp [mon₁, mon₂]

/-- The second reason: Reduce takes "the first clause for which the GLP reduction of `A` with `C`
succeeds".  With `p(a).  p(X).`, the goal `p(Y?)` reduces with the second clause, and its instance
`p(a)` with the first one.
Difference: none.  Decision 119. -/
theorem first_clause_changes :
    tmatch (app "p" [R 1]) (app "p" [app "a" []]) = none ∧
    tmatch (app "p" [R 1]) (app "p" [W 0]) ≠ none ∧
    tmatch (app "p" [app "a" []]) (app "p" [app "a" []]) ≠ none := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### SO Preservation, with the clause renamed apart from the unit goal -/

/-- Reduce as the paper has it: "`H :- B` being the result of the GLP renaming of `C` apart from
`A`".  For a clause with no variable in its head the two forms of the result agree. -/
inductive ReduceA (P : List Clause) : Config → Config → Prop where
  | mk (G₁ G₂ : List Term) (A : Term) (σ : Asg) (C : Clause) (ρ : Nat → Nat) (m : MGU) :
      P = [C] →
      (∀ i j, ρ i = ρ j → i = j) →
      (∀ v, (C.ren ρ).occ v ≠ 0 → A.occ (.w v.name) = 0 ∧ A.occ (.r v.name) = 0) →
      tmatch A (C.ren ρ).head = some m →
      ReduceA P ⟨G₁ ++ A :: G₂, σ⟩
        ⟨G₁ ++ ((C.ren ρ).body.map (Term.bind m.head.onR) ++ G₂), σ ++ m.goal.close m.head⟩

/-- Proposition (SO Preservation) fails for that Reduce.  The clause is `p :- s(X, X?).` and the
goal `p, r(Z), t(Z?)`; the clause renamed with `Z` for `X` is apart from the unit goal `p`, and the
next goal has `Z` twice.  The run has one transition, so it is proper.
Difference: none.  Decision 117. -/
theorem so_preservation_fails_apart_from_goal :
    ∃ (C : Clause) (c c' : Config), C.SO ∧ GoalSO c.goals ∧ ReduceA [C] c c' ∧
      ¬ GoalSO c'.goals := by
  refine ⟨⟨app "p" [], [app "s" [W 0, R 0]], false⟩, ⟨[app "p" [], app "r" [W 0], app "t" [R 0]], []⟩,
    ⟨[app "s" [W 0, R 0], app "r" [W 0], app "t" [R 0]], []⟩, ?_, ?_, ?_, ?_⟩
  · intro v; cases v <;> simp [Clause.occ, app, Term.occ, occs] <;> split <;> simp
  · intro v; cases v <;> simp [app, Term.occ, occs] <;> split <;> simp
  · exact ReduceA.mk [] [app "r" [W 0], app "t" [R 0]] (app "p" []) [] _ id ⟨[], []⟩ rfl
      (fun _ _ h => h) (fun v _ => by simp [app, Term.occ]) rfl
  · intro h; exact absurd (h (.w 0)) (by decide)

/-! ### Composition of the assignments -/

/-- `σ ∘ τ` of readers substitutions: `τ` applied to the terms of `σ`, and the assignments of `τ`
to the variables that `σ` does not assign. -/
def compR (σ τ : Asg) : Asg :=
  σ.map (fun p => (p.1, p.2.bind τ.onR)) ++ τ.filter (fun p => (look σ p.1).isNone)

/-- `σ ∘ τ` of writers substitutions. -/
def compW (σ τ : Asg) : Asg :=
  σ.map (fun p => (p.1, p.2.bind τ.onW)) ++ τ.filter (fun p => (look σ p.1).isNone)

/-- "A variable occurs in at most one term `σ` assigns" (proof of SO Preservation).  It fails for
`σ′ = σ ∘ τ`: with `X? := f(Y?)` and then `Y? := g(Z?)`, `Z?` is in the terms of `X?` and of `Y?`.
In the union it is once.
Difference: none.  Decision 118. -/
theorem composition_repeats :
    compR [(1, app "f" [R 2])] [(2, app "g" [R 3])] =
      [(1, app "f" [app "g" [R 3]]), (2, app "g" [R 3])] ∧
    occA (.r 3) (compR [(1, app "f" [R 2])] [(2, app "g" [R 3])]) = 2 ∧
    occA (.r 3) ([(1, app "f" [R 2])] ++ [(2, app "g" [R 3])]) = 1 := by
  refine ⟨by decide, by decide, by decide⟩

/-- `mk(f(Z?)) :- q(Z).  cp(V, V?).` -/
def cpP : List Clause :=
  [⟨app "mk" [app "f" [R 0]], [app "q" [W 0]], false⟩, ⟨app "cp" [W 0, R 0], [], false⟩]

/-- With the union too, `σ` may have a variable in two terms, one of an assignment that was
communicated: the goal `mk(X), cp(X?, W)` gives `X? := f(Z?)` and then `W? := f(Z?)`.  So "a variable
occurs in at most one term `σ` assigns" holds of the assignments yet to be communicated (`InvL`), and
"assignments that jointly satisfy SO" does not hold of `σ`.
Difference: none.  Decision 118. -/
theorem union_repeats : ∃ c, (∀ C ∈ cpP, C.SO) ∧ GoalSO [app "mk" [W 1], app "cp" [R 1, W 2]] ∧
    Reach cpP ⟨[app "mk" [W 1], app "cp" [R 1, W 2]], []⟩ c ∧ occA (.r 3) c.sub = 2 := by
  refine ⟨⟨[app "q" [W 3]], [(1, app "f" [R 3]), (2, app "f" [R 3])]⟩, ?_, ?_, ?_, by decide⟩
  · intro C hC v
    simp [cpP] at hC
    rcases hC with rfl | rfl <;> cases v <;> simp [Clause.occ, app, Term.occ, occs] <;> split <;> simp
  · intro v; cases v <;> simp [app, Term.occ, occs] <;> grind
  · have r₁ : Reduce cpP ⟨[app "mk" [W 1], app "cp" [R 1, W 2]], []⟩
        ⟨[app "q" [W 3], app "cp" [R 1, W 2]], [(1, app "f" [R 3])]⟩ := by
      refine Reduce.mk [] [app "cp" [R 1, W 2]] (app "mk" [W 1]) [] [] _
        ⟨app "mk" [app "f" [R 0]], [app "q" [W 0]], false⟩ (· + 3)
        ⟨[(1, app "f" [R 3])], []⟩ rfl (by simp) (by intro i j h; simpa using h) ?_ rfl
      intro v hv
      cases v <;> rename_i k <;>
        simp [Clause.occ, Clause.ren, app, Term.bind, renV, Term.occ, occs] at hv <;> subst hv <;>
        decide
    have r₂ : Communicate ⟨[app "q" [W 3], app "cp" [R 1, W 2]], [(1, app "f" [R 3])]⟩
        ⟨[app "q" [W 3], app "cp" [app "f" [R 3], W 2]], [(1, app "f" [R 3])]⟩ :=
      Communicate.mk _ _ 1 (app "f" [R 3]) (by simp) (by decide)
    have r₃ : Reduce cpP ⟨[app "q" [W 3], app "cp" [app "f" [R 3], W 2]], [(1, app "f" [R 3])]⟩
        ⟨[app "q" [W 3]], [(1, app "f" [R 3]), (2, app "f" [R 3])]⟩ := by
      refine Reduce.mk [app "q" [W 3]] [] (app "cp" [app "f" [R 3], W 2]) [(1, app "f" [R 3])]
        [⟨app "mk" [app "f" [R 0]], [app "q" [W 0]], false⟩] [] ⟨app "cp" [W 0, R 0], [], false⟩ (· + 4)
        ⟨[(2, R 4)], [(4, app "f" [R 3])]⟩ rfl ?_ (by intro i j h; simpa using h) ?_ rfl
      · intro C hC ρ'
        simp at hC; subst hC
        simp [Clause.ren, app, Term.bind, tmatch]
      · intro v hv
        cases v <;> rename_i k <;>
          simp [Clause.occ, Clause.ren, app, Term.bind, renV, Term.occ, occs] at hv <;> subst hv <;>
          decide
    exact .reduce (.communicate (.reduce .init r₁) r₂) r₃

/-- IGLP, Lemma (Disjoint Substitution Commutativity): "Let `σ̂₁` and `σ̂₂` be writers substitutions
produced by two cGLP Reduce transitions on distinct goals `A₁` and `A₂` in the same run.  Then `σ̂₁`
and `σ̂₂` assign disjoint sets of variables, and `σ̂₁ ∘ σ̂₂ = σ̂₂ ∘ σ̂₁`."  The equality fails: the goal
`p(X), r(X?)` with `p(f(Y)) :- q(Y?).` and `r(f(a)).` has `X := f(Y)` and then `Y := a`.
Difference: none.  Decision 120. -/
theorem composition_not_commutative :
    tmatch (app "p" [W 1]) (app "p" [app "f" [W 2]]) = some ⟨[(1, app "f" [W 2])], []⟩ ∧
    tmatch (app "r" [app "f" [W 2]]) (app "r" [app "f" [app "a" []]]) =
      some ⟨[(2, app "a" [])], []⟩ ∧
    look (compW [(1, app "f" [W 2])] [(2, app "a" [])]) 1 = some (app "f" [app "a" []]) ∧
    look (compW [(2, app "a" [])] [(1, app "f" [W 2])]) 1 = some (app "f" [W 2]) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### dGLP -/

/-- dGLP, Reduce: "`Q′ = (Q_r · B · R)σ̂σ̂?`".  The body `B` with the writer mgu and then its readers
counterpart, each applied once. -/
def dglpBody (m : MGU) (B : List Term) : List Term :=
  B.map fun t => (t.bind (Asg.onW (m.goal ++ m.head))).bind (Asg.onR (m.goal ++ m.head))

/-- The formula loses a value.  The goal `p(Y, Y?)` and the clause `p(a, W) :- q(W?).` give in dGLP
the body `q(Y?)`, with `Y` nowhere, which suspends for ever with the clause `q(a).`; in cGLP the
value `a` of `Y?` reaches it.
Difference: none.  Decision 121. -/
theorem dglp_loses_value :
    ∃ m, tmatch (app "p" [W 1, R 1]) (app "p" [app "a" [], W 0]) = some m ∧
      dglpBody m [app "q" [R 0]] = [app "q" [R 1]] ∧
      tmatch (app "q" [R 1]) (app "q" [app "a" []]) = none ∧
      (dglpBody m [app "q" [R 0]]).map (Term.bind (Asg.onR (m.goal ++ m.head))) =
        [app "q" [app "a" []]] ∧
      tmatch (app "q" [app "a" []]) (app "q" [app "a" []]) ≠ none :=
  ⟨⟨[(1, app "a" [])], [(0, R 1)]⟩, by decide, by decide, by decide, by decide, by decide⟩

/-- A term with no variable. -/
def Ground (t : Term) : Prop := ∀ v, t.occ v = 0

/-- IGLP, Definition (Reduction Suspension and Failure), "for some ground substitution `θ`": the
goal `p(X?)` with the head `p(value(S?))`.  No ground term for `X?` matches, so by the definition
the reduction fails; the term `value(V)`, with `V` a writer, matches, so it has to suspend.
Difference: none.  Decision 122. -/
theorem ground_suspension_fails :
    (∀ t, Ground t → tmatch (app "p" [t]) (app "p" [app "value" [R 0]]) = none) ∧
    tmatch (app "p" [app "value" [W 1]]) (app "p" [app "value" [R 0]]) ≠ none := by
  refine ⟨?_, by decide⟩
  intro t ht
  cases e : tmatch (app "p" [t]) (app "p" [app "value" [R 0]]) with
  | none => rfl
  | some m =>
    exfalso
    have M := Match.of_tmatch e
    generalize m.goal = g at M
    generalize m.head = h at M
    simp only [app, List.foldr] at M
    have wr : ∀ u, Ground u → ∀ g h, ¬ Match u (R 0) g h := by
      intro u hu g h M
      cases M with
      | gw x _ _ => exact absurd (hu (.w x)) (by simp [Term.occ])
    cases M with
    | fn _ M =>
      cases M with
      | pair M _ =>
        cases M with
        | gw x _ _ => exact absurd (ht (.w x)) (by simp [Term.occ])
        | fn _ M =>
          cases M with
          | gw x _ _ => exact absurd (ht (.w x)) (by simp [Term.occ])
          | pair M _ =>
            exact wr _ (fun v => by have := ht v; simp only [Term.occ] at this; omega) _ _ M

end Grassroots.GLP.Faults
