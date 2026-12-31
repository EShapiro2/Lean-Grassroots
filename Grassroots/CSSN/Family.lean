/-
Child-Safe Social Networking: a run in which the propositions of Section 4.4 and the claims of Section 4.7 have an
instance.  Alice and Bob are friends, each with a child, and the children are friends and in groups.
Source: EShapiro2/SGLP, commit 0f7c5ba, sections/child-safe.tex and sections/browsing.tex, over EShapiro2/Children,
commit bf6abfd.
-/
import Grassroots.CSSN.Contracts
import Grassroots.CSSN.Play

namespace Grassroots.CSSN

open Grassroots.Calculus Grassroots.Calculus.Examples

/-- Alice, Bob, and the children Wendy of Alice and Will of Bob. -/
def alice : ℕ := 0
def bob : ℕ := 2
def wendy : ℕ := 1
def will : ℕ := 5
def family : List ℕ := [alice, bob, wendy, will]

/-- The values of the agent variables. -/
def who (a b w x : ℕ) : Vals := [("Alice", .ag a), ("Bob", .ag b), ("Wendy", .ag w), ("Will", .ag x)]
/-- The values, with the group `g`. -/
def inGroup (g : String) (v : Vals) : Vals := ("Grupo", .str g) :: v

/-- The acts: Alice and Bob become friends, each makes a child, and the children come to know and to befriend the
other parent and each other; Bob and Wendy each create a group, and the others join. -/
def acts : List (FImp × Vals) :=
  [(children14, who 0 2 1 5), (children1, who 0 2 1 5),               -- Acquaint, Befriend
   (children16, who 0 2 1 5), (children16, who 2 0 5 1),              -- Enter, of Wendy and of Will
   (children25, who 0 2 1 5), (children26, who 0 2 1 5),              -- Child acquaint, Child befriend: Wendy and Bob
   (children25, who 2 0 5 1),                                         -- Child acquaint: Will and Alice
   (children30, who 0 2 1 5), (children31, who 0 2 1 5),              -- Children acquaint, Children befriend
   (children4, inGroup "g" (who 2 0 1 5)), (children41, inGroup "g" (who 0 2 1 5)),   -- Create, Child join
   (children38, inGroup "h" (who 0 2 1 5)), (children43, inGroup "h" (who 0 2 1 5))]  -- Child create, Children join

/-- The atoms after the acts, of a contract that has them. -/
def atoms (F : FContract) (l : List (FImp × Vals)) : List Row := ((plays F family l ([alice, bob], [])).getD ([], [])).2

/-- What holds of the two children, in the configuration `c`. -/
structure Family (F : FContract) (c : Config ℕ) : Prop where
  children : Is F c "child" wendy ∧ ¬ Is F c "retired" wendy ∧ Is F c "child" will ∧ ¬ Is F c "retired" will
  guardians : Rel F c "guardian" alice wendy ∧ Rel F c "guardian" bob will ∧ ¬ Rel F c "guardian" bob wendy
  friends : Rel F c "friend" wendy bob ∧ Rel F c "friend" wendy will ∧ Knows F c alice bob ∧ Knows F c alice will
  groups : Has F c wendy "member" [Tm.const (.str "g"), Tm.leaf bob] ∧
    Has F c wendy "member" [Tm.const (.str "h"), Tm.leaf wendy] ∧ Has F c will "member" [Tm.const (.str "h"), Tm.leaf wendy]

theorem family_of {F : FContract} {c : Config ℕ} {db : List Row}
    (h : ∀ p t ts, t ≠ "undertake" → (Has F c p t ts ↔ ∃ as, (p, t, as) ∈ db ∧ ts = as.map Arg.tm))
    (h1 : ∀ r ∈ [(1, "child", []), (5, "child", []), (0, "guardian", [.ag 1]), (2, "guardian", [.ag 5]),
      (1, "friend", [.ag 2]), (1, "friend", [.ag 5]), (0, "knows", [.ag 2]), (0, "knows", [.ag 5]),
      (1, "member", [.str "g", .ag 2]), (1, "member", [.str "h", .ag 1]), (5, "member", [.str "h", .ag 1])], r ∈ db)
    (h2 : ∀ r ∈ [(1, "retired", []), (5, "retired", []), (2, "guardian", [.ag 1])], r ∉ db) : Family F c := by
  have yes : ∀ {p t} (as : List Arg), t ≠ "undertake" → (p, t, as) ∈ db → Has F c p t (as.map Arg.tm) :=
    fun as ht hm => (h _ _ _ ht).2 ⟨as, hm, rfl⟩
  have not : ∀ {p t} (as : List Arg), t ≠ "undertake" → (p, t, as) ∉ db → ¬ Has F c p t (as.map Arg.tm) := by
    intro p t as ht hm h3
    obtain ⟨as', h4, h5⟩ := (h _ _ _ ht).1 h3
    exact hm (List.map_injective_iff.2 Arg.tm_inj h5 ▸ h4)
  simp only [List.forall_mem_cons] at h1 h2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -⟩ := h1
  obtain ⟨b1, b2, b3, -⟩ := h2
  exact ⟨⟨yes _ (by decide) a1, not _ (by decide) b1, yes _ (by decide) a2, not _ (by decide) b2⟩,
    ⟨yes _ (by decide) a3, yes _ (by decide) a4, not _ (by decide) b3⟩,
    ⟨yes _ (by decide) a5, yes _ (by decide) a6, Or.inr (yes _ (by decide) a7), Or.inr (yes _ (by decide) a8)⟩,
    yes _ (by decide) a9, yes _ (by decide) a10, yes _ (by decide) a11⟩

theorem exists_atoms {F : FContract} (hF : F.Ok) {l : List (FImp × Vals)}
    (e : (plays F family l ([alice, bob], [])).isSome = true) :
    ∃ (r : Run (world F) F.set {p | p ∈ family}) (n : ℕ), ∀ p t ts, t ≠ "undertake" →
      (Has F (r.state n).conf p t ts ↔ ∃ as, (p, t, as) ∈ atoms F l ∧ ts = as.map Arg.tm) := by
  obtain ⟨S, e⟩ := Option.isSome_iff_exists.1 e
  have h : atoms F l = S.2 := by rw [atoms, e]; rfl
  rw [h]
  exact exists_run hF (by decide) e

/-- There is a run of Children with two children, not retired, their guardians, friends and groups.  The world is one
of the Calculus, by `world_setting`. -/
theorem children_family : ∃ (r : Run (world children) children.set {p | p ∈ family}) (n : ℕ),
    Family children (r.state n).conf := by
  obtain ⟨r, n, h⟩ := exists_atoms children_safe.ok (l := acts) (by decide +kernel)
  exact ⟨r, n, family_of h (by decide +kernel) (by decide +kernel)⟩

/-- There is a run of Children in which Wendy is retired. -/
theorem children_retired : ∃ (r : Run (world children) children.set {p | p ∈ family}) (n : ℕ),
    Is children (r.state n).conf "retired" wendy := by
  obtain ⟨r, n, h⟩ := exists_atoms children_safe.ok (l := acts ++ [(children17, who 0 2 1 5)]) (by decide +kernel)
  exact ⟨r, n, (h _ _ _ (by decide)).2 ⟨[], by decide +kernel, rfl⟩⟩

/-- There is a run of Child Browsing with the same family, in which Wendy has a site. -/
theorem browsing_family : ∃ (r : Run (world browsing) browsing.set {p | p ∈ family}) (n : ℕ),
    Family browsing (r.state n).conf ∧ Has browsing (r.state n).conf wendy "site" [Tm.const (.str "site")] := by
  obtain ⟨r, n, h⟩ := exists_atoms browsing_safe.ok (l := acts ++ [(browsing58, ("Site", .str "site") :: who 0 2 1 5)])
    (by decide +kernel)
  exact ⟨r, n, family_of h (by decide +kernel) (by decide +kernel),
    (h _ _ _ (by decide)).2 ⟨[.str "site"], by decide +kernel, rfl⟩⟩

end Grassroots.CSSN
