/-
GLP, Section 2.1 (Syntax), Appendix "Term Matching", and the reduction of Section 2.2.
Source: EShapiro2/GLP-ICLP-2026, commit 23f5421, sections/glp.tex and
sections/appendix-term-matching.tex.
-/

namespace Grassroots.GLP

/-- "Let `𝒱` denote the set of LP variables …, henceforth called writers. Define
`𝒱? = {X? ∣ X ∈ 𝒱}`, called readers."  `w n` is the writer number `n` and `r n` its reader.
Difference: none.  Decision 114. -/
inductive Var where
  | w (n : Nat)
  | r (n : Nat)
  deriving DecidableEq, Repr

/-- The number that a writer and its reader share. -/
def Var.name : Var → Nat
  | .w n => n
  | .r n => n

/-- "A term is a variable, a constant …, or a compound term `f(T₁,…,Tₙ)`."  `fn f a` is the
functor `f` with the list `a` of its arguments, which `nil` and `pair` make; a constant has the
list `nil`.  Unit goals are terms.
Difference: representation.  Decision 114. -/
inductive Term where
  | var (v : Var)
  | nil
  | fn (f : String) (a : Term)
  | pair (t u : Term)
  deriving DecidableEq, Repr

namespace Term

/-- How many times a variable occurs in a term. -/
def occ (v : Var) : Term → Nat
  | var u => if u = v then 1 else 0
  | nil => 0
  | fn _ a => occ v a
  | pair t u => occ v t + occ v u

/-- The term is not a writer: "`T ∉ 𝒱`" of a writer or a reader assignment. -/
def NotWriter : Term → Prop
  | var (.w _) => False
  | _ => True

/-- The simultaneous substitution of terms for writers and for readers, applied once. -/
def bind (s : Var → Term) : Term → Term
  | var v => s v
  | nil => nil
  | fn f a => fn f (bind s a)
  | pair t u => pair (bind s t) (bind s u)

end Term

/-- A set of assignments, each of a term to a writer, or to its reader. -/
abbrev Asg := List (Nat × Term)

/-- How many times a variable occurs in the terms of a list. -/
def occs (v : Var) : List Term → Nat
  | [] => 0
  | t :: ts => t.occ v + occs v ts

/-- How many times a variable occurs in the assigned terms. -/
def occA (v : Var) : Asg → Nat
  | [] => 0
  | (_, t) :: s => t.occ v + occA v s

/-- The term assigned to `X`, if any. -/
def look (s : Asg) (n : Nat) : Option Term :=
  match s with
  | [] => none
  | (m, t) :: s => if m = n then some t else look s n

/-- The assignments as a substitution for writers. -/
def Asg.onW (s : Asg) : Var → Term
  | .w n => (look s n).getD (.var (.w n))
  | .r n => .var (.r n)

/-- The assignments as a substitution for readers: the readers counterpart "`σ?`, … defined by
`X?σ? = Xσ`." -/
def Asg.onR (s : Asg) : Var → Term
  | .w n => .var (.w n)
  | .r n => (look s n).getD (.var (.r n))

/-- The result of a term matching: the assignments to the writers of the goal, and those to the
writers of the head. -/
structure MGU where
  goal : Asg
  head : Asg
  deriving DecidableEq, Repr

/-- Definition (Term Matching), the table.  The first term is of the goal and the second of the
head.  `none` is fail or suspend.  "The writer mgu is the union of all writer assignments if no
fail was encountered and the suspension set is empty."
Difference: representation.  Decision 115. -/
def tmatch : Term → Term → Option MGU
  | .var (.w _), .var (.w _) => none
  | .var (.r _), .var (.r _) => none
  | .var (.r x), .var (.w y) => some ⟨[], [(y, .var (.r x))]⟩
  | .var (.r _), .nil => none
  | .var (.r _), .fn _ _ => none
  | .var (.r _), .pair _ _ => none
  | .var (.w x), .var (.r y) => some ⟨[(x, .var (.r y))], []⟩
  | .var (.w x), .nil => some ⟨[(x, .nil)], []⟩
  | .var (.w x), .fn f a => some ⟨[(x, .fn f a)], []⟩
  | .var (.w x), .pair t u => some ⟨[(x, .pair t u)], []⟩
  | .nil, .var (.w y) => some ⟨[], [(y, .nil)]⟩
  | .fn f a, .var (.w y) => some ⟨[], [(y, .fn f a)]⟩
  | .pair t u, .var (.w y) => some ⟨[], [(y, .pair t u)]⟩
  | .nil, .nil => some ⟨[], []⟩
  | .fn f a, .fn g b => if f = g then tmatch a b else none
  | .pair t u, .pair t' u' =>
    match tmatch t t', tmatch u u' with
    | some m, some m' => some ⟨m.goal ++ m'.goal, m.head ++ m'.head⟩
    | _, _ => none
  | _, _ => none

/-- An induction for `tmatch`: the cases in which it succeeds. -/
inductive Match : Term → Term → Asg → Asg → Prop where
  | gw (x : Nat) (t : Term) : t.NotWriter → Match (.var (.w x)) t [(x, t)] []
  | hw (y : Nat) (t : Term) : t.NotWriter → Match t (.var (.w y)) [] [(y, t)]
  | nil : Match .nil .nil [] []
  | fn (f : String) {a b : Term} {g h : Asg} : Match a b g h → Match (.fn f a) (.fn f b) g h
  | pair {t u t' u' : Term} {g h g' h' : Asg} : Match t t' g h → Match u u' g' h' →
      Match (.pair t u) (.pair t' u') (g ++ g') (h ++ h')

theorem Match.of_tmatch {A H : Term} : ∀ {m : MGU}, tmatch A H = some m →
    Match A H m.goal m.head := by
  induction A generalizing H with
  | var v =>
    intro m e
    cases v <;> cases H <;> (try rename_i v; cases v) <;> simp [tmatch] at e <;> subst e
    all_goals first
      | exact .gw _ _ trivial
      | exact .hw _ _ trivial
  | nil =>
    intro m e
    cases H <;> (try rename_i v; cases v) <;> simp [tmatch] at e <;> subst e
    · exact .hw _ _ trivial
    · exact .nil
  | fn f a ih =>
    intro m e
    cases H with
    | var v => cases v <;> simp [tmatch] at e; subst e; exact .hw _ _ trivial
    | nil => simp [tmatch] at e
    | pair _ _ => simp [tmatch] at e
    | fn g b =>
      simp [tmatch] at e
      obtain ⟨rfl, e⟩ := e
      exact .fn f (ih e)
  | pair t u iht ihu =>
    intro m e
    cases H with
    | var v => cases v <;> simp [tmatch] at e; subst e; exact .hw _ _ trivial
    | nil => simp [tmatch] at e
    | fn _ _ => simp [tmatch] at e
    | pair t' u' =>
      simp only [tmatch] at e
      split at e
      · rename_i m₁ m₂ e₁ e₂
        cases e
        exact .pair (iht e₁) (ihu e₂)
      · cases e

theorem Match.to_tmatch {A H : Term} {g h : Asg} (m : Match A H g h) :
    tmatch A H = some ⟨g, h⟩ := by
  induction m with
  | gw x t ht =>
    cases t with
    | var v => cases v with
      | w _ => exact ht.elim
      | r _ => rfl
    | _ => rfl
  | hw y t ht =>
    cases t with
    | var v => cases v with
      | w _ => exact ht.elim
      | r _ => rfl
    | _ => rfl
  | nil => rfl
  | fn f _ ih => simp [tmatch, ih]
  | pair _ _ i₁ i₂ => simp [tmatch, i₁, i₂]

/-! ### Counting -/

theorem occs_append (v : Var) (a b : List Term) : occs v (a ++ b) = occs v a + occs v b := by
  induction a with
  | nil => simp [occs]
  | cons t a ih => simp [occs, ih]; omega

theorem occA_append (v : Var) (a b : Asg) : occA v (a ++ b) = occA v a + occA v b := by
  induction a with
  | nil => simp [occA]
  | cons t a ih => obtain ⟨n, t⟩ := t; simp [occA, ih]; omega

/-- How many assignments of `s` are to `n`. -/
def doms (n : Nat) : Asg → Nat
  | [] => 0
  | (m, _) :: s => (if m = n then 1 else 0) + doms n s

theorem doms_append (n : Nat) (a b : Asg) : doms n (a ++ b) = doms n a + doms n b := by
  induction a with
  | nil => simp [doms]
  | cons t a ih => obtain ⟨m, t⟩ := t; simp [doms, ih]; omega

/-- The terms that the writers of the head take are disjoint parts of the goal, and the terms that
the writers of the goal take are disjoint parts of the head. -/
theorem Match.occ_le {A H : Term} {g h : Asg} (m : Match A H g h) (v : Var) :
    occA v h ≤ A.occ v ∧ occA v g ≤ H.occ v := by
  induction m with
  | gw x t _ => simp [occA]
  | hw y t _ => simp [occA]
  | nil => simp [occA]
  | fn _ _ ih => simpa [Term.occ] using ih
  | pair _ _ i₁ i₂ => simp only [occA_append, Term.occ]; omega

/-- A writer that takes a term is in no term that a writer takes. -/
theorem Match.dom_le {A H : Term} {g h : Asg} (m : Match A H g h) (n : Nat) :
    occA (.w n) h + doms n g ≤ A.occ (.w n) ∧ occA (.w n) g + doms n h ≤ H.occ (.w n) := by
  induction m with
  | gw x t _ => simp [occA, doms, Term.occ]
  | hw y t _ => simp [occA, doms, Term.occ]
  | nil => simp [occA, doms]
  | fn _ _ ih => simpa [Term.occ] using ih
  | pair _ _ i₁ i₂ => simp only [occA_append, doms_append, Term.occ]; omega

theorem Match.notWriter {A H : Term} {g h : Asg} (m : Match A H g h) :
    (∀ p ∈ g, p.2.NotWriter) ∧ (∀ p ∈ h, p.2.NotWriter) := by
  induction m with
  | gw x t ht => simp [ht]
  | hw y t ht => simp [ht]
  | nil => simp
  | fn _ _ ih => exact ih
  | pair _ _ i₁ i₂ =>
    simp only [List.mem_append]
    exact ⟨fun p hp => hp.elim (i₁.1 p) (i₂.1 p), fun p hp => hp.elim (i₁.2 p) (i₂.2 p)⟩

theorem look_mem {s : Asg} {n : Nat} {t : Term} (e : look s n = some t) : (n, t) ∈ s := by
  induction s with
  | nil => simp [look] at e
  | cons p s ih =>
    obtain ⟨m, u⟩ := p
    simp only [look] at e
    split at e
    · rename_i h; cases e; subst h; simp
    · exact List.mem_cons_of_mem _ (ih e)

theorem look_none {s : Asg} {n : Nat} : look s n = none ↔ doms n s = 0 := by
  induction s with
  | nil => simp [look, doms]
  | cons p s ih =>
    obtain ⟨m, u⟩ := p
    by_cases h : m = n <;> simp [look, doms, h, ih]

theorem doms_pos {s : Asg} {n : Nat} {t : Term} (h : (n, t) ∈ s) : 0 < doms n s := by
  induction s with
  | nil => simp at h
  | cons p s ih =>
    obtain ⟨m, u⟩ := p
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [doms]; omega
    · have := ih h; simp only [doms]; omega

theorem look_of_mem {s : Asg} {n : Nat} {t : Term} (h : (n, t) ∈ s) (d : doms n s ≤ 1) :
    look s n = some t := by
  induction s with
  | nil => simp at h
  | cons p s ih =>
    obtain ⟨m, u⟩ := p
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [look]
    · have p := doms_pos h
      simp only [doms] at d
      have hm : m ≠ n := by intro e; simp [e] at d; omega
      simp only [look, hm, ite_false]
      exact ih h (by omega)

/-- `Σ occ (X?) t * occ v T` over the assignments `X := T`. -/
def cross (v : Var) (o : Nat → Nat) : Asg → Nat
  | [] => 0
  | (n, t) :: s => o n * t.occ v + cross v o s

theorem cross_add (v : Var) (o o' : Nat → Nat) (s : Asg) :
    cross v (fun n => o n + o' n) s = cross v o s + cross v o' s := by
  induction s with
  | nil => rfl
  | cons p s ih => obtain ⟨n, t⟩ := p; simp only [cross, ih, Nat.add_mul]; omega

theorem cross_le (v : Var) (o : Nat → Nat) (s : Asg) (h : ∀ p ∈ s, o p.1 ≤ 1) :
    cross v o s ≤ occA v s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons p s ih =>
    obtain ⟨n, t⟩ := p
    have h₁ := h (n, t) (by simp)
    have h₂ := ih fun p hp => h p (by simp [hp])
    have : o n * t.occ v ≤ 1 * t.occ v := Nat.mul_le_mul_right _ h₁
    simp only [cross, occA]; omega

theorem cross_look {v : Var} {o : Nat → Nat} {s : Asg} {n : Nat} {t : Term}
    (e : look s n = some t) : o n * t.occ v ≤ cross v o s := by
  induction s with
  | nil => simp [look] at e
  | cons p s ih =>
    obtain ⟨m, u⟩ := p
    simp only [look] at e
    split at e
    · rename_i h; cases e; subst h; simp only [cross]; omega
    · have := ih e; simp only [cross]; omega

/-- The occurrences of a variable after the readers take their terms. -/
theorem occ_bind_onR (v : Var) (s : Asg) (t : Term) :
    (t.bind s.onR).occ v ≤ t.occ v + cross v (fun n => t.occ (.r n)) s := by
  induction t with
  | var u =>
    cases u with
    | w n => simp [Term.bind, Asg.onR]
    | r n =>
      simp only [Term.bind, Asg.onR]
      cases e : look s n with
      | none => simp
      | some T =>
        have := cross_look (v := v) (o := fun m => (Term.var (.r n)).occ (.r m)) e
        simp [Term.occ] at this ⊢
        omega
  | nil => simp [Term.bind, Term.occ]
  | fn f a ih => simpa [Term.bind, Term.occ] using ih
  | pair t u iht ihu =>
    simp only [Term.bind, Term.occ, cross_add]; omega

/-- A reader that takes a term is gone, but for its occurrences in the terms taken. -/
theorem occ_bind_onR_self (s : Asg) (n : Nat) (h : look s n ≠ none) (t : Term) :
    (t.bind s.onR).occ (.r n) ≤ cross (.r n) (fun m => t.occ (.r m)) s := by
  induction t with
  | var u =>
    cases u with
    | w m => simp [Term.bind, Asg.onR, Term.occ]
    | r m =>
      simp only [Term.bind, Asg.onR]
      cases e : look s m with
      | none =>
        have : m ≠ n := fun h' => h (h' ▸ e)
        simp [Term.occ, this]
      | some T =>
        have := cross_look (v := .r n) (o := fun k => (Term.var (.r m)).occ (.r k)) e
        simpa [Term.occ] using this
  | nil => simp [Term.bind, Term.occ]
  | fn f a ih => simpa [Term.bind, Term.occ] using ih
  | pair t u iht ihu =>
    simp only [Term.bind, Term.occ, cross_add]; omega

/-! ### Term matching gives the writer mgu -/

/-- No writer of the terms is one that `s` assigns: the terms are left as they are. -/
theorem bind_onW_id {s : Asg} {t : Term} (h : ∀ n, look s n ≠ none → t.occ (.w n) = 0) :
    t.bind s.onW = t := by
  induction t with
  | var v =>
    cases v with
    | r n => rfl
    | w n =>
      simp only [Term.bind, Asg.onW]
      cases e : look s n with
      | none => rfl
      | some T => have := h n (by simp [e]); simp [Term.occ] at this
  | nil => rfl
  | fn f a ih => simp only [Term.bind, ih h]
  | pair t u iht ihu =>
    have h' := fun n hn => h n hn
    simp only [Term.occ] at h'
    simp only [Term.bind]
    rw [iht fun n hn => by have := h' n hn; omega, ihu fun n hn => by have := h' n hn; omega]

/-- Definition (Writer MGU), "a writers substitution `σ` such that `Aσ = Hσ`": the writers of the
goal and of the head being distinct, the term matching of the two gives such a substitution.
Difference: none. -/
theorem tmatch_unifies {A H : Term} {m : MGU} (e : tmatch A H = some m)
    (so : ∀ n, A.occ (.w n) + H.occ (.w n) ≤ 1) :
    A.bind (Asg.onW (m.goal ++ m.head)) = H.bind (Asg.onW (m.goal ++ m.head)) := by
  have M := Match.of_tmatch e
  generalize m.goal = g at M ⊢
  generalize m.head = h at M ⊢
  clear e
  -- a larger set of assignments, in which each writer is assigned once
  suffices key : ∀ s : Asg, (∀ p, p ∈ g ++ h → p ∈ s) → (∀ n, doms n s ≤ 1) →
      (∀ n, look s n ≠ none → occA (.w n) g + occA (.w n) h = 0) →
      A.bind s.onW = H.bind s.onW by
    refine key _ (fun p hp => hp) (fun n => ?_) (fun n hn => ?_)
    · have := M.dom_le n; have := so n; rw [doms_append]; omega
    · have h0 : doms n (g ++ h) ≠ 0 := fun h => hn (look_none.2 h)
      have := M.dom_le n; have := so n; rw [doms_append] at h0; omega
  intro s hs hd hz
  induction M with
  | gw x t ht =>
    have e := look_of_mem (hs (x, t) (by simp)) (hd x)
    rw [bind_onW_id (t := t) fun n hn => by have := hz n hn; simp [occA] at this; exact this]
    simp [Term.bind, Asg.onW, e]
  | hw y t ht =>
    have e := look_of_mem (hs (y, t) (by simp)) (hd y)
    rw [bind_onW_id (t := t) fun n hn => by have := hz n hn; simp [occA] at this; exact this]
    simp [Term.bind, Asg.onW, e]
  | nil => rfl
  | fn f _ ih => simp only [Term.bind, ih so hs hz]
  | pair _ _ i₁ i₂ =>
    simp only [Term.occ] at so
    simp only [occA_append] at hz
    simp only [List.mem_append] at hs
    simp only [Term.bind]
    rw [i₁ (fun n => by have := so n; omega)
          (fun p hp => hs p (by rcases List.mem_append.1 hp with h | h <;> simp [h]))
          (fun n hn => by have := hz n hn; omega),
        i₂ (fun n => by have := so n; omega)
          (fun p hp => hs p (by rcases List.mem_append.1 hp with h | h <;> simp [h]))
          (fun n hn => by have := hz n hn; omega)]

/-- "and `σ` is most general among such substitutions": each writers substitution `θ` with
`Aθ = Hθ` is an instance of the one that the term matching gives, `Xθ = (Xσ)θ`.
Difference: none. -/
theorem tmatch_most_general {A H : Term} {m : MGU} (e : tmatch A H = some m) {θ : Var → Term}
    (u : A.bind θ = H.bind θ) :
    ∀ p ∈ m.goal ++ m.head, θ (.w p.1) = p.2.bind θ := by
  have M := Match.of_tmatch e
  generalize m.goal = g at M ⊢
  generalize m.head = h at M ⊢
  clear e
  induction M with
  | gw x t _ => simpa [Term.bind] using u
  | hw y t _ => simpa [Term.bind] using u.symm
  | nil => simp
  | fn f _ ih => exact ih (by simpa [Term.bind] using u)
  | pair _ _ i₁ i₂ =>
    simp only [Term.bind, Term.pair.injEq] at u
    intro p hp
    have a₁ := i₁ u.1 p
    have a₂ := i₂ u.2 p
    simp only [List.mem_append] at hp a₁ a₂
    rcases hp with (h | h) | (h | h) <;> simp_all

end Grassroots.GLP
