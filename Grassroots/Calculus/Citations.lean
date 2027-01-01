/-
Grassroots Contracts Calculus, of Section 2.2 Definition (Acts and citations of a contract), and of
Section 4.2 the step of the proof of Proposition (The operations commute) on the citations.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit 64788e3b, sections/01a-english.tex and of its branch revision,
sections/01c2-english-operations.tex.
-/
import Grassroots.Calculus.Realising
import Grassroots.Calculus.Operations

namespace Grassroots.Calculus

variable {TS : TypeSystem}

/-- What a citation adds: "the conditions `K`, the agents `A` and the effects `E`".
Difference: representation.  Decision 155. -/
structure Additions where
  conditions : List Condition
  guards : List Var
  effects : List Effect

/-- "A sentence '`N`: `T′:n N′`, only if `K`, with the consent of `A`, and then `E`.' of `T` cites the one
named act `N′` of clause `n` of `T′`, or the one named act of the clause if `N′` is left out.  It adds the
conditions `K`, the agents `A` and the effects `E` to each sentence of the named act, and names it `N`."  This is a sentence of the named act with the
additions `a`, and `ty` is the type of each name.  "Two names of an
act of the full text of `T` are possibly one if and only if they are so in its origin."
Difference: representation.  Decision 155. -/
def ActBody.add (A : ActBody TS) (a : Additions) (ty : Var → TS.Ty) : ActBody TS where
  guards := A.guards ++ a.guards
  effects := A.effects ++ a.effects
  conditions := A.conditions ++ a.conditions
  ty := ty
  one := A.one

namespace Lexicon
variable (L : Lexicon TS)

/-- "By Definition (Implication of an act), the implication of an act that `T` cites has the literals and the
guards of the act and of the additions of its citations."
Difference: none. -/
theorem impOf_add (A : ActBody TS) (a : Additions) (ty : Var → TS.Ty) :
    L.impOf (A.add a ty) =
      { head := (L.impOf A).head ++ a.effects.map L.effLit
        body := (L.impOf A).body ++ a.conditions.map L.condLit
        guards := (L.impOf A).guards ++ a.guards
        ty := ty
        one := (L.impOf A).one } := by
  simp [impOf, ActBody.add]

/-- The variable `x` is in the condition `k`. -/
def InCond (k : Condition) (x : Var) : Prop :=
  (L.condLit k).agent = x ∨ ∃ t ∈ (L.condLit k).atom.args, t.Occurs (some x)

variable {L}

/-- The implication of `a` with the additions of its citations augments that of `a`, `C`.  For an act with
guards this holds if
and only if no agent that the act creates is an added agent or in an added condition.
Decision 156. -/
theorem add_augments {A : ActBody TS} (hA : A.guards ≠ []) (a : Additions) (ty : Var → TS.Ty) :
    (L.impOf (A.add a ty)).Augments (L.impOf A) ↔
      ∀ x, (L.impOf A).Creates x → x ∉ a.guards ∧ ∀ k ∈ a.conditions, ¬ L.InCond k x := by
  rw [impOf_add]
  constructor
  · rintro ⟨-, -, -, h⟩ x hx
    obtain ⟨-, -, hg, hb⟩ := (h x hx.2.1).2 hx
    refine ⟨fun h' => hg (List.mem_append_right _ h'), fun k hk hin => hb ?_⟩
    exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hk), hin⟩
  · intro h
    refine ⟨fun l hl => List.mem_append_left _ hl, fun l hl => List.mem_append_left _ hl,
      fun x hx => List.mem_append_left _ hx, fun x hx => ⟨?_, ?_⟩⟩
    · rintro ⟨-, -, hg, hb⟩
      refine ⟨hA, hx, fun h' => hg (List.mem_append_left _ h'), ?_⟩
      rintro ⟨l, hl, hin⟩
      exact hb ⟨l, List.mem_append_left _ hl, hin⟩
    · intro hc
      obtain ⟨h1, h2⟩ := h x hc
      refine ⟨by simp [show (L.impOf A).guards ≠ [] from hA], ?_, ?_, ?_⟩
      · exact hc.2.1.imp (fun ⟨l, hl, e⟩ => ⟨l, List.mem_append_left _ hl, e⟩)
          (fun ⟨l, hl, e⟩ => ⟨l, List.mem_append_left _ hl, e⟩)
      · intro h'
        rcases List.mem_append.1 h' with h' | h'
        · exact hc.2.2.1 h'
        · exact h1 h'
      · rintro ⟨l, hl, hin⟩
        rcases List.mem_append.1 hl with hl | hl
        · exact hc.2.2.2 ⟨l, hl, hin⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
          exact h2 k hk hin

/-- A gap of the proof.  The act `A` augments its origin `O`, and creates an agent `x` that its origin
does not have.  A citation adds the condition `k`, which has `x` and no agent that `O` creates.  Then the
act with the condition augments its origin, as C3 requires, and does not augment the act that is cited, as
the operation Augmenting requires.  Decision 156. -/
theorem add_not_augments {A : ActBody TS} {O : Imp TS} (hO : (L.impOf A).Augments O) {x : Var}
    (hx : (L.impOf A).Creates x) {k : Condition} (hk : L.InCond k x)
    (hn : ∀ y, O.Creates y → ¬ L.InCond k y) (ty : Var → TS.Ty) :
    (L.impOf (A.add ⟨[k], [], []⟩ ty)).Augments O ∧
      ¬ (L.impOf (A.add ⟨[k], [], []⟩ ty)).Augments (L.impOf A) := by
  have hA : A.guards ≠ [] := hx.1
  refine ⟨?_, fun h => ((add_augments hA _ ty).1 h x hx).2 k (by simp) hk⟩
  obtain ⟨h1, h2, h3, h4⟩ := hO
  rw [impOf_add]
  refine ⟨fun l hl => List.mem_append_left _ (h1 l hl), fun l hl => List.mem_append_left _ (h2 l hl),
    fun y hy => List.mem_append_left _ (h3 y hy), fun y hy => ?_⟩
  rw [← h4 y hy]
  have hin : y ∈ (L.impOf A).agents := hy.imp (fun ⟨l, hl, e⟩ => ⟨l, h1 l hl, e⟩)
    (fun ⟨l, hl, e⟩ => ⟨l, h2 l hl, e⟩)
  constructor
  · rintro ⟨-, -, hg, hb⟩
    refine ⟨hA, hin, fun h' => hg (List.mem_append_left _ h'), ?_⟩
    rintro ⟨l, hl, hi⟩
    exact hb ⟨l, List.mem_append_left _ hl, hi⟩
  · intro hc
    have hOc := (h4 y hy).1 hc
    refine ⟨by simp [show (L.impOf A).guards ≠ [] from hA], ?_, by simpa using hc.2.2.1, ?_⟩
    · exact hin.imp (fun ⟨l, hl, e⟩ => ⟨l, List.mem_append_left _ hl, e⟩)
        (fun ⟨l, hl, e⟩ => ⟨l, List.mem_append_left _ hl, e⟩)
    · rintro ⟨l, hl, hi⟩
      rcases List.mem_append.1 hl with hl | hl
      · exact hc.2.2.2 ⟨l, hl, hi⟩
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
        subst hl
        exact hn y hOc hi

end Lexicon

end Grassroots.Calculus
