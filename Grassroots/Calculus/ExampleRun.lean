/-
Grassroots Contracts Calculus, Section 3.2: the run of eight steps of Identity, Acquaintance and
Friendship over two persons, as theorems.
Source: EShapiro2/GCC-Grassroots-Contracts-Calculus, commit b0fd3ecf,
sections/01b-contract-object.tex.
-/
import Grassroots.Calculus.Examples
import Grassroots.Calculus.Meeting

namespace Grassroots.Calculus.Examples

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Grassroots.Calculus

noncomputable section

/-- "`P = {p, q}`, two persons": here `p` is 0 and `q` is 2. -/
def P : Set ℕ := {0, 2}

theorem person_0 : W.person 0 := rfl
theorem person_2 : W.person 2 := rfl
theorem mem_P_0 : (0 : ℕ) ∈ P := Or.inl rfl
theorem mem_P_2 : (2 : ℕ) ∈ P := Or.inr rfl

/-! ## The acts of two agents -/

/-- The values: `x` for Alice and `y` for every other variable. -/
def val2 (x y : ℕ) : Var → Tm ℕ := fun v => if v = "Alice" then Tm.leaf x else Tm.leaf y

/-- "Acquaint is taken with `p` for `Alice` and `q` for `Bob`." -/
def acqAct (x y : ℕ) : Act TS ℕ := ⟨acquaintance, acquaintI, val2 x y⟩
/-- "Befriend, with `p` for `Alice` and `q` for `Bob`." -/
def befAct (x y : ℕ) : Act TS ℕ := ⟨friendship, befriend, val2 x y⟩
/-- "Unfriend, with `p` for `Alice` and `q` for `Bob`." -/
def unfAct (x y : ℕ) : Act TS ℕ := ⟨friendship, unfriend, val2 x y⟩

/-- The ground atom `φ(y)`. -/
def gAtom (φ : Pred) (y : ℕ) : GAtom ℕ := ⟨φ, [Tm.leaf y]⟩

theorem gAtom_up (φ : Pred) (y : ℕ) : (gAtom φ y).up = ⟨φ, [Tm.leaf (some y)]⟩ := by
  simp [Atom.up, gAtom, Tm.map]

theorem acqAct_head {x y : ℕ} (h : x ≠ y) : (acqAct x y).head W (sig 𝒢) =
    [⟨false, x, (gAtom knows y).up⟩, ⟨false, y, (gAtom knows x).up⟩] := by
  simp [Act.head, Act.bodyLit, acqAct, acquaintI, acquaint, knImp, aAtom, val2, gAtom_up, bodyVal,
    Tm.map, Lit.IsReflexive, h, Ne.symm h]

theorem befAct_head {x y : ℕ} (h : x ≠ y) : (befAct x y).head W (sig 𝒢) =
    [⟨false, x, (gAtom friend y).up⟩, ⟨false, y, (gAtom friend x).up⟩] := by
  simp [Act.head, Act.bodyLit, befAct, befriend, aAtom, val2, gAtom_up, bodyVal, Tm.map,
    Lit.IsReflexive, h, Ne.symm h]

theorem unfAct_head (x y : ℕ) : (unfAct x y).head W (sig 𝒢) =
    [⟨true, x, (gAtom friend y).up⟩, ⟨true, y, (gAtom friend x).up⟩] := by
  simp [Act.head, Act.bodyLit, unfAct, unfriend, nhAtom, val2, gAtom_up, bodyVal, Tm.map,
    Lit.IsReflexive]

theorem uAct_head (K : Contract TS) (x : ℕ) : (undertakeAct K x).head W (sig 𝒢) =
    [⟨false, x, (undertakeAtom K.text).up⟩] := by
  rw [undertakeAct_head wf_𝒢]
  simp [Atom.up, undertakeAtom, textTm, Tm.map]

/-- No predicate of `𝒢` is counted. -/
theorem mem_prod {c : Config ℕ} {h : List (GLit ℕ)} {p : ℕ} {A : GAtom ℕ} :
    A ∈ produce (sig 𝒢) c h p ↔ (A ∈ c p ∧ ∀ l ∈ h, l.neg = true → l.agent = p →
      ¬ Atom.IsInstance l.atom A) ∨ (⟨false, p, A.up⟩ : GLit ℕ) ∈ h :=
  mem_produce_iff (fun _ _ _ _ => not_counted _)

theorem inst_up {A B : GAtom ℕ} : Atom.IsInstance A.up B ↔ B = A :=
  ⟨fun h => h.eq_of_up, fun h => h ▸ Atom.isInstance_up _⟩

theorem up_eq {A B : GAtom ℕ} : A.up = B.up ↔ A = B := Atom.up_injective.eq_iff

/-- The body literal `x:φ(y)` of a ground instance. -/
def pLit (n : Bool) (x : ℕ) (φ : Pred) (y : ℕ) : PLit ℕ := ⟨n, x, ⟨φ, [Tm.leaf (some y)]⟩⟩
/-- The body literal `x:person` of a ground instance. -/
def persLit (x : ℕ) : PLit ℕ := ⟨false, x, ⟨Pred.person, []⟩⟩

theorem acqAct_body (x y : ℕ) : (acqAct x y).body W = [persLit x, persLit y] := by
  simp [Act.body, Act.bodyLit, acqAct, acquaintI, acquaint, knImp, Imp.personLit, val2, persLit]

theorem befAct_body (x y : ℕ) : (befAct x y).body W =
    [pLit true x friend y, pLit true y friend x, persLit x, persLit y, pLit false x knows y,
      pLit false y knows x] := by
  simp [Act.body, Act.bodyLit, befAct, befriend, Imp.personLit, aAtom, nbAtom, val2, persLit, pLit,
    bodyVal, Tm.map]

theorem unfAct_body (x y : ℕ) : (unfAct x y).body W =
    [persLit x, persLit y, pLit false x friend y, pLit false y friend x] := by
  simp [Act.body, Act.bodyLit, unfAct, unfriend, Imp.personLit, aAtom, val2, persLit, pLit,
    bodyVal, Tm.map]

theorem parts2 {a : Act TS ℕ} {x y : ℕ} (hv : a.val = val2 x y)
    (ha : ∀ v, v ∈ a.imp.agents ↔ v = "Alice" ∨ v = "Bob") : a.participants W = {x, y} := by
  ext z
  simp only [Act.participants, Set.mem_ofPred_eq, ha, hv, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, rfl | rfl, rfl⟩ <;> simp [val2]
  · rintro (rfl | rfl)
    · exact ⟨"Alice", Or.inl rfl, by simp [val2]⟩
    · exact ⟨"Bob", Or.inr rfl, by simp [val2]⟩

theorem acqAct_parts (x y : ℕ) : (acqAct x y).participants W = {x, y} :=
  parts2 rfl fun _ => agents_acquaintI
theorem befAct_parts (x y : ℕ) : (befAct x y).participants W = {x, y} :=
  parts2 rfl fun _ => agents_befriend
theorem unfAct_parts (x y : ℕ) : (unfAct x y).participants W = {x, y} :=
  parts2 rfl fun _ => agents_unfriend

theorem acqAct_guards (x y : ℕ) : (acqAct x y).guards W = {x, y} := by
  ext z; simp [Act.guards, acqAct, acquaintI, acquaint, knImp, val2, eq_comm]
theorem befAct_guards (x y : ℕ) : (befAct x y).guards W = {x, y} := by
  ext z; simp [Act.guards, befAct, befriend, val2, eq_comm]
/-- "Unfriend with `p` for `Alice` and `q` for `Bob` is guarded by `p`". -/
theorem unfAct_guards (x y : ℕ) : (unfAct x y).guards W = {x} := by
  ext z; simp [Act.guards, unfAct, unfriend, val2, eq_comm]

theorem isAct2 {G : Contract TS} {C : Imp TS} {name : String} {x y : ℕ} (hG : G ∈ 𝒢)
    (hC : own G.name name C ∈ G.imps) (hnc : ∀ v, ¬ C.Creates v) (hty : C.ty = fun _ => ExTy.agent)
    (hvars : ∀ v, v ∈ C.vars → v = "Alice" ∨ v = "Bob") (hxy : x ≠ y) :
    (⟨G, C, val2 x y⟩ : Act TS ℕ).IsAct W 𝒢 := by
  refine Act.IsAct.of_injective wf_𝒢 hG
    (Or.inr ⟨_, hC, (Contract.withUndertakings_of_not_creates _ hnc).symm⟩) ?_ ?_
  · intro v _
    show W.hasType (val2 x y v) (C.ty v)
    rw [hty]
    unfold val2
    split <;> exact ⟨_, rfl⟩
  · intro a ha b hb _ _ hne
    show val2 x y a ≠ val2 x y b
    rcases hvars a ha with rfl | rfl <;> rcases hvars b hb with rfl | rfl <;>
      simp [val2, hxy, Ne.symm hxy] at hne ⊢

theorem acqAct_isAct {x y : ℕ} (hxy : x ≠ y) : (acqAct x y).IsAct W 𝒢 :=
  isAct2 (name := "Acquaint") (mem_𝒢.2 (Or.inr (Or.inl rfl))) (by simp [acquaintance])
    not_creates_acquaintI rfl (fun _ => vars_acquaintI) hxy
theorem befAct_isAct {x y : ℕ} (hxy : x ≠ y) : (befAct x y).IsAct W 𝒢 :=
  isAct2 (name := "Befriend") (mem_𝒢.2 (Or.inr (Or.inr rfl))) (by simp [friendship])
    not_creates_befriend rfl (fun _ => vars_befriend) hxy
theorem unfAct_isAct {x y : ℕ} (hxy : x ≠ y) : (unfAct x y).IsAct W 𝒢 :=
  isAct2 (name := "Unfriend") (mem_𝒢.2 (Or.inr (Or.inr rfl))) (by simp [friendship])
    not_creates_unfriend rfl (fun _ => vars_unfriend) hxy

/-! ## Truth of the literals -/

theorem holds_pers {c : Config ℕ} {x : ℕ} (hx : W.person x) :
    (((persLit x).neg = false → TrueAt W (sig 𝒢) c (persLit x).agent (persLit x).atom) ∧
      ((persLit x).neg = true → ¬ TrueAt W (sig 𝒢) c (persLit x).agent (persLit x).atom)) :=
  ⟨fun _ => trueAt_person hx, fun h => by cases h⟩

theorem trueAt_g {c : Config ℕ} {x y : ℕ} {φ : Pred} (hφ : (sig 𝒢).primitive φ)
    (h : gAtom φ y ∈ c x) : TrueAt W (sig 𝒢) c x ⟨φ, [Tm.leaf (some y)]⟩ :=
  trueAt_of_mem hφ h (by rw [← gAtom_up]; exact Atom.isInstance_up _)

theorem not_trueAt_friend {c : Config ℕ} {x y : ℕ} (h : gAtom friend y ∉ c x) :
    ¬ TrueAt W (sig 𝒢) c x ⟨friend, [Tm.leaf (some y)]⟩ := by
  rw [trueAt_primitive wf_𝒢 prim_friend, ← gAtom_up]
  rintro (⟨A, hA, hi⟩ | ⟨hc, -⟩)
  · obtain rfl := hi.eq_of_up
    rcases hA with hA | ⟨hA, -⟩ | ⟨-, hA, -⟩
    · exact h hA
    · simp [refl_iff, gAtom, friend, knows, TA, TF] at hA
    · simp [gAtom, friend] at hA
  · exact not_counted _ hc

theorem holds_pos {c : Config ℕ} {x y : ℕ} {φ : Pred} (hφ : (sig 𝒢).primitive φ)
    (h : gAtom φ y ∈ c x) :
    (((pLit false x φ y).neg = false → TrueAt W (sig 𝒢) c (pLit false x φ y).agent
        (pLit false x φ y).atom) ∧
      ((pLit false x φ y).neg = true → ¬ TrueAt W (sig 𝒢) c (pLit false x φ y).agent
        (pLit false x φ y).atom)) :=
  ⟨fun _ => trueAt_g hφ h, fun h => by cases h⟩

theorem holds_neg {c : Config ℕ} {x y : ℕ} (h : gAtom friend y ∉ c x) :
    (((pLit true x friend y).neg = false → TrueAt W (sig 𝒢) c (pLit true x friend y).agent
        (pLit true x friend y).atom) ∧
      ((pLit true x friend y).neg = true → ¬ TrueAt W (sig 𝒢) c (pLit true x friend y).agent
        (pLit true x friend y).atom)) :=
  ⟨fun h => Bool.noConfusion h, fun _ => not_trueAt_friend h⟩

/-! ## The acts are ready -/

theorem no_undertakes {a : Act TS ℕ} {C : Imp TS} (hC : a.imp = C)
    (h : ∀ l ∈ C.head, l.atom.pred ≠ Pred.undertake)
    (z : ℕ) (T : String) : ¬ a.Undertakes W (sig 𝒢) z T := by
  intro hu
  obtain ⟨l, hl, he, -⟩ := Act.mem_head.1 hu
  exact h l (hC ▸ hl) (congrArg (fun L : GLit ℕ => L.atom.pred) he)

theorem no_created {a : Act TS ℕ} (h : ∀ v, ¬ a.imp.Creates v) : a.created W = ∅ := by
  ext z
  simp only [Act.created, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨v, hv, -⟩
  exact h v hv

theorem acqAct_ready {c : Config ℕ} {x y : ℕ} (hx : W.person x) (hy : W.person y)
    (h1 : gAtom knows y ∉ c x) (h2 : gAtom knows x ∉ c y) (ux : Undertaken c x TA)
    (uy : Undertaken c y TA) : Ready W 𝒢 c (acqAct x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [acqAct_body] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact holds_pers hx
    · exact holds_pers hy
  · intro z hz
    rw [acqAct_parts] at hz
    rcases hz with rfl | rfl
    · exact Or.inl ux
    · exact Or.inl uy
  · intro z hz
    rw [no_created not_creates_acquaintI] at hz
    exact hz.elim
  · intro z T hu
    exact absurd hu (no_undertakes rfl (fun l hl => by rw [(head_acquaintI hl).1]; simp [knows]) z T)

theorem befAct_ready {c : Config ℕ} {x y : ℕ} (hx : W.person x) (hy : W.person y)
    (k1 : gAtom knows y ∈ c x) (k2 : gAtom knows x ∈ c y)
    (h1 : gAtom friend y ∉ c x) (h2 : gAtom friend x ∉ c y) (ux : Undertaken c x TF)
    (uy : Undertaken c y TF) : Ready W 𝒢 c (befAct x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [befAct_body] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact holds_neg h1
    · exact holds_neg h2
    · exact holds_pers hx
    · exact holds_pers hy
    · exact holds_pos prim_knows k1
    · exact holds_pos prim_knows k2
  · intro z hz
    rw [befAct_parts] at hz
    rcases hz with rfl | rfl
    · exact Or.inl ux
    · exact Or.inl uy
  · intro z hz
    rw [no_created not_creates_befriend] at hz
    exact hz.elim
  · intro z T hu
    exact absurd hu (no_undertakes rfl (fun l hl => by rw [(head_befriend hl).1]; simp [friend]) z T)

theorem unfAct_ready {c : Config ℕ} {x y : ℕ} (hx : W.person x) (hy : W.person y)
    (h1 : gAtom friend y ∈ c x) (h2 : gAtom friend x ∈ c y) (ux : Undertaken c x TF)
    (uy : Undertaken c y TF) : Ready W 𝒢 c (unfAct x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [unfAct_body] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact holds_pers hx
    · exact holds_pers hy
    · exact holds_pos prim_friend h1
    · exact holds_pos prim_friend h2
  · intro z hz
    rw [unfAct_parts] at hz
    rcases hz with rfl | rfl
    · exact Or.inl ux
    · exact Or.inl uy
  · intro z hz
    rw [no_created not_creates_unfriend] at hz
    exact hz.elim
  · intro z T hu
    exact absurd hu (no_undertakes rfl (fun l hl => by rw [(head_unfriend hl).1]; simp [friend]) z T)

/-- The volition of an act of two agents of `P` is over `P`. -/
theorem over2 {a : Act TS ℕ} {n : Bool} {φ : Pred} {x y : ℕ} (hp : a.participants W = {x, y})
    (hh : a.head W (sig 𝒢) = [⟨n, x, (gAtom φ y).up⟩, ⟨n, y, (gAtom φ x).up⟩]) (hx : x ∈ P) (hy : y ∈ P) :
    (a.volition W (sig 𝒢)).Over P := by
  constructor
  · show a.participants W ⊆ P
    rw [hp]
    rintro z (rfl | rfl) <;> assumption
  · intro l hl t ht z hz
    have hl' : l ∈ a.head W (sig 𝒢) := hl
    rw [hh] at hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl <;> simp [gAtom_up] at ht <;> subst ht <;> simp at hz <;> subst hz <;>
      assumption

/-! ## The states of the run -/

/-- The state after `x` wills the volition of `a`. -/
def willS (s : State TS ℕ) (x : ℕ) (a : Act TS ℕ) : State TS ℕ :=
  ⟨s.conf, insert (x, a.volition W (sig 𝒢)) s.wills⟩

/-- The state after `a` is taken. -/
def actS (s : State TS ℕ) (a : Act TS ℕ) : State TS ℕ :=
  ⟨produce (sig 𝒢) s.conf (a.head W (sig 𝒢)), {z ∈ s.wills | z.2 ≠ a.volition W (sig 𝒢)}⟩

theorem will_step {s : State TS ℕ} {x : ℕ} {a : Act TS ℕ} (ha : a.IsAct W 𝒢)
    (ho : (a.volition W (sig 𝒢)).Over P) (hx : x ∈ a.guards W) (pers : W.person x)
    (hn : (x, a.volition W (sig 𝒢)) ∉ s.wills) :
    Step W 𝒢 P s (.will x (a.volition W (sig 𝒢))) (willS s x a) := Step.will ⟨a, ha, rfl, hx⟩ ho (Or.inl pers) hn

theorem act_step {s : State TS ℕ} {a : Act TS ℕ} (h : MayBeTaken W 𝒢 P s a) :
    Step W 𝒢 P s (.act a) (actS s a) := Step.act h

theorem actS_wills {s : State TS ℕ} {a : Act TS ℕ} (h : ∀ z ∈ s.wills, z.2 = a.volition W (sig 𝒢)) :
    (actS s a).wills = ∅ := by
  ext z
  simp only [actS, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hz, hne⟩
  exact hne (h z hz)

theorem willS_empty {s : State TS ℕ} {x : ℕ} {a : Act TS ℕ} (h : s.wills = ∅) :
    (willS s x a).wills = {(x, a.volition W (sig 𝒢))} := by simp [willS, h]

theorem willS_single {s : State TS ℕ} {x y : ℕ} {a : Act TS ℕ} (h : s.wills = {(y, a.volition W (sig 𝒢))}) :
    (willS s x a).wills = {(x, a.volition W (sig 𝒢)), (y, a.volition W (sig 𝒢))} := by simp [willS, h]

theorem actS_single {s : State TS ℕ} {x : ℕ} {a : Act TS ℕ} (h : s.wills = {(x, a.volition W (sig 𝒢))}) :
    (actS s a).wills = ∅ := actS_wills (by
  intro z hz; rw [h] at hz; rw [Set.mem_singleton_iff.1 hz])

theorem actS_pair {s : State TS ℕ} {x y : ℕ} {a : Act TS ℕ}
    (h : s.wills = {(x, a.volition W (sig 𝒢)), (y, a.volition W (sig 𝒢))}) : (actS s a).wills = ∅ :=
  actS_wills (by
    intro z hz; rw [h] at hz
    rcases hz with hz | hz
    · rw [hz]
    · rw [Set.mem_singleton_iff.1 hz])

/-- The implied undertaking of Identity, of Acquaintance and of Friendship, with `x` for `x`. -/
abbrev uI (x : ℕ) : Act TS ℕ := undertakeAct identity x
abbrev uA (x : ℕ) : Act TS ℕ := undertakeAct acquaintance x
abbrev uF (x : ℕ) : Act TS ℕ := undertakeAct friendship x

theorem mI : identity ∈ 𝒢 := mem_𝒢.2 (Or.inl rfl)
theorem mA : acquaintance ∈ 𝒢 := mem_𝒢.2 (Or.inr (Or.inl rfl))
theorem mF : friendship ∈ 𝒢 := mem_𝒢.2 (Or.inr (Or.inr rfl))

theorem und_will {s : State TS ℕ} {K : Contract TS} (hK : K ∈ 𝒢) {x : ℕ} (hx : x ∈ P)
    (pers : W.person x) (hn : (x, (undertakeAct K x).volition W (sig 𝒢)) ∉ s.wills) :
    Step W 𝒢 P s (.will x ((undertakeAct K x).volition W (sig 𝒢))) (willS s x (undertakeAct K x)) :=
  will_step (undertakeAct_isAct wf_𝒢 hK x) (undertakeAct_volition_over wf_𝒢 K hx)
    (by rw [undertakeAct_guards]; rfl) pers hn

theorem und_may {s : State TS ℕ} {K : Contract TS} (hK : K ∈ 𝒢) {x : ℕ} (hx : x ∈ P)
    (pers : W.person x) (hsup : ∀ T ∈ K.supers, Undertaken s.conf x T)
    (hnot : ¬ Undertaken s.conf x K.text) (hw : (x, (undertakeAct K x).volition W (sig 𝒢)) ∈ s.wills) :
    MayBeTaken W 𝒢 P s (undertakeAct K x) :=
  ⟨undertakeAct_isAct wf_𝒢 hK x, by rw [undertakeAct_participants]; rintro _ rfl; exact hx,
    undertakeAct_ready wf_𝒢 hK pers hsup hnot, by
      intro g hg; rw [undertakeAct_guards] at hg; cases hg; exact hw⟩

def s0 : State TS ℕ := State.initial
def s1 : State TS ℕ := willS s0 0 (uI 0)
def s2 : State TS ℕ := actS s1 (uI 0)
def s3 : State TS ℕ := willS s2 2 (uI 2)
def s4 : State TS ℕ := actS s3 (uI 2)
def s5 : State TS ℕ := willS s4 0 (uA 0)
def s6 : State TS ℕ := actS s5 (uA 0)
def s7 : State TS ℕ := willS s6 2 (uA 2)
def s8 : State TS ℕ := actS s7 (uA 2)
def s9 : State TS ℕ := willS s8 0 (acqAct 0 2)
def s10 : State TS ℕ := willS s9 2 (acqAct 0 2)
def s11 : State TS ℕ := actS s10 (acqAct 0 2)
def s12 : State TS ℕ := willS s11 0 (uF 0)
def s13 : State TS ℕ := actS s12 (uF 0)
def s14 : State TS ℕ := willS s13 2 (uF 2)
def s15 : State TS ℕ := actS s14 (uF 2)
def s16 : State TS ℕ := willS s15 0 (befAct 0 2)
def s17 : State TS ℕ := willS s16 2 (befAct 0 2)
def s18 : State TS ℕ := actS s17 (befAct 0 2)
def s19 : State TS ℕ := willS s18 0 (unfAct 0 2)
def s20 : State TS ℕ := actS s19 (unfAct 0 2)

theorem w0 : s0.wills = ∅ := rfl
theorem w1 : s1.wills = {(0, (uI 0).volition W (sig 𝒢))} := willS_empty w0
theorem w2 : s2.wills = ∅ := actS_single w1
theorem w3 : s3.wills = {(2, (uI 2).volition W (sig 𝒢))} := willS_empty w2
theorem w4 : s4.wills = ∅ := actS_single w3
theorem w5 : s5.wills = {(0, (uA 0).volition W (sig 𝒢))} := willS_empty w4
theorem w6 : s6.wills = ∅ := actS_single w5
theorem w7 : s7.wills = {(2, (uA 2).volition W (sig 𝒢))} := willS_empty w6
theorem w8 : s8.wills = ∅ := actS_single w7
theorem w9 : s9.wills = {(0, (acqAct 0 2).volition W (sig 𝒢))} := willS_empty w8
theorem w10 : s10.wills = {(2, (acqAct 0 2).volition W (sig 𝒢)), (0, (acqAct 0 2).volition W (sig 𝒢))} := willS_single w9
theorem w11 : s11.wills = ∅ := actS_pair w10
theorem w12 : s12.wills = {(0, (uF 0).volition W (sig 𝒢))} := willS_empty w11
theorem w13 : s13.wills = ∅ := actS_single w12
theorem w14 : s14.wills = {(2, (uF 2).volition W (sig 𝒢))} := willS_empty w13
theorem w15 : s15.wills = ∅ := actS_single w14
theorem w16 : s16.wills = {(0, (befAct 0 2).volition W (sig 𝒢))} := willS_empty w15
theorem w17 : s17.wills = {(2, (befAct 0 2).volition W (sig 𝒢)), (0, (befAct 0 2).volition W (sig 𝒢))} := willS_single w16
theorem w18 : s18.wills = ∅ := actS_pair w17
theorem w19 : s19.wills = {(0, (unfAct 0 2).volition W (sig 𝒢))} := willS_empty w18
theorem w20 : s20.wills = ∅ := actS_single w19

/-- The local states of the run, by their members. -/
macro "conf_tac" : tactic => `(tactic|
  simp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, willS, actS, State.initial, mem_prod, inst_up, up_eq, uAct_head, acqAct_head, befAct_head,
    unfAct_head, undertakeAtom, textTm, gAtom, identity, acquaintance, friendship, TI, TA, TF,
    knows, friend, Undertaken])

/-! ## The transitions of the run -/

theorem parts_P {x y : ℕ} (hx : x ∈ P) (hy : y ∈ P) : ({x, y} : Set ℕ) ⊆ P := by
  rintro z (rfl | rfl) <;> assumption

theorem step_0 : Step W 𝒢 P s0 (.will 0 ((uI 0).volition W (sig 𝒢))) s1 :=
  und_will mI mem_P_0 person_0 (by rw [w0]; simp)

theorem may_1 : MayBeTaken W 𝒢 P s1 (uI 0) :=
  und_may mI mem_P_0 person_0 (by intro T hT; simp [identity] at hT) (by conf_tac)
    (by rw [w1]; simp)

theorem step_1 : Step W 𝒢 P s1 (.act (uI 0)) s2 := act_step may_1

theorem step_2 : Step W 𝒢 P s2 (.will 2 ((uI 2).volition W (sig 𝒢))) s3 :=
  und_will mI mem_P_2 person_2 (by rw [w2]; simp)

theorem may_3 : MayBeTaken W 𝒢 P s3 (uI 2) :=
  und_may mI mem_P_2 person_2 (by intro T hT; simp [identity] at hT) (by conf_tac)
    (by rw [w3]; simp)

theorem step_3 : Step W 𝒢 P s3 (.act (uI 2)) s4 := act_step may_3

theorem step_4 : Step W 𝒢 P s4 (.will 0 ((uA 0).volition W (sig 𝒢))) s5 :=
  und_will mA mem_P_0 person_0 (by rw [w4]; simp)

theorem may_5 : MayBeTaken W 𝒢 P s5 (uA 0) :=
  und_may mA mem_P_0 person_0 (by intro T hT; simp [acquaintance] at hT; subst hT; conf_tac) (by conf_tac)
    (by rw [w5]; simp)

theorem step_5 : Step W 𝒢 P s5 (.act (uA 0)) s6 := act_step may_5

theorem step_6 : Step W 𝒢 P s6 (.will 2 ((uA 2).volition W (sig 𝒢))) s7 :=
  und_will mA mem_P_2 person_2 (by rw [w6]; simp)

theorem may_7 : MayBeTaken W 𝒢 P s7 (uA 2) :=
  und_may mA mem_P_2 person_2 (by intro T hT; simp [acquaintance] at hT; subst hT; conf_tac) (by conf_tac)
    (by rw [w7]; simp)

theorem step_7 : Step W 𝒢 P s7 (.act (uA 2)) s8 := act_step may_7

theorem step_8 : Step W 𝒢 P s8 (.will 0 ((acqAct 0 2).volition W (sig 𝒢))) s9 :=
  will_step (acqAct_isAct (by decide)) (over2 (acqAct_parts 0 2) (acqAct_head (by decide)) mem_P_0 mem_P_2)
    (by rw [acqAct_guards]; simp) person_0 (by rw [w8]; simp)

theorem step_9 : Step W 𝒢 P s9 (.will 2 ((acqAct 0 2).volition W (sig 𝒢))) s10 :=
  will_step (acqAct_isAct (by decide)) (over2 (acqAct_parts 0 2) (acqAct_head (by decide)) mem_P_0 mem_P_2)
    (by rw [acqAct_guards]; simp) person_2 (by rw [w9]; simp)

theorem may_10 : MayBeTaken W 𝒢 P s10 (acqAct 0 2) :=
  ⟨acqAct_isAct (by decide), by rw [acqAct_parts]; exact parts_P mem_P_0 mem_P_2,
    acqAct_ready person_0 person_2 (by conf_tac) (by conf_tac) (by conf_tac) (by conf_tac),
    by intro g hg; rw [acqAct_guards] at hg; rw [w10]; rcases hg with rfl | rfl <;> simp⟩

theorem step_10 : Step W 𝒢 P s10 (.act (acqAct 0 2)) s11 := act_step may_10

theorem step_11 : Step W 𝒢 P s11 (.will 0 ((uF 0).volition W (sig 𝒢))) s12 :=
  und_will mF mem_P_0 person_0 (by rw [w11]; simp)

theorem may_12 : MayBeTaken W 𝒢 P s12 (uF 0) :=
  und_may mF mem_P_0 person_0 (by
      intro T hT; simp [friendship] at hT
      rcases hT with rfl | rfl <;> conf_tac) (by conf_tac)
    (by rw [w12]; simp)

theorem step_12 : Step W 𝒢 P s12 (.act (uF 0)) s13 := act_step may_12

theorem step_13 : Step W 𝒢 P s13 (.will 2 ((uF 2).volition W (sig 𝒢))) s14 :=
  und_will mF mem_P_2 person_2 (by rw [w13]; simp)

theorem may_14 : MayBeTaken W 𝒢 P s14 (uF 2) :=
  und_may mF mem_P_2 person_2 (by
      intro T hT; simp [friendship] at hT
      rcases hT with rfl | rfl <;> conf_tac) (by conf_tac)
    (by rw [w14]; simp)

theorem step_14 : Step W 𝒢 P s14 (.act (uF 2)) s15 := act_step may_14

theorem step_15 : Step W 𝒢 P s15 (.will 0 ((befAct 0 2).volition W (sig 𝒢))) s16 :=
  will_step (befAct_isAct (by decide)) (over2 (befAct_parts 0 2) (befAct_head (by decide)) mem_P_0 mem_P_2)
    (by rw [befAct_guards]; simp) person_0 (by rw [w15]; simp)

theorem step_16 : Step W 𝒢 P s16 (.will 2 ((befAct 0 2).volition W (sig 𝒢))) s17 :=
  will_step (befAct_isAct (by decide)) (over2 (befAct_parts 0 2) (befAct_head (by decide)) mem_P_0 mem_P_2)
    (by rw [befAct_guards]; simp) person_2 (by rw [w16]; simp)

theorem may_17 : MayBeTaken W 𝒢 P s17 (befAct 0 2) :=
  ⟨befAct_isAct (by decide), by rw [befAct_parts]; exact parts_P mem_P_0 mem_P_2,
    befAct_ready person_0 person_2 (by conf_tac) (by conf_tac) (by conf_tac) (by conf_tac) (by conf_tac) (by conf_tac),
    by intro g hg; rw [befAct_guards] at hg; rw [w17]; rcases hg with rfl | rfl <;> simp⟩

theorem step_17 : Step W 𝒢 P s17 (.act (befAct 0 2)) s18 := act_step may_17

theorem step_18 : Step W 𝒢 P s18 (.will 0 ((unfAct 0 2).volition W (sig 𝒢))) s19 :=
  will_step (unfAct_isAct (by decide)) (over2 (unfAct_parts 0 2) (unfAct_head 0 2) mem_P_0 mem_P_2)
    (by rw [unfAct_guards]; simp) person_0 (by rw [w18]; simp)

theorem may_19 : MayBeTaken W 𝒢 P s19 (unfAct 0 2) :=
  ⟨unfAct_isAct (by decide), by rw [unfAct_parts]; exact parts_P mem_P_0 mem_P_2,
    unfAct_ready person_0 person_2 (by conf_tac) (by conf_tac) (by conf_tac) (by conf_tac),
    by intro g hg; rw [unfAct_guards] at hg; rw [w19]; rw [Set.mem_singleton_iff] at hg; subst hg; simp⟩

theorem step_19 : Step W 𝒢 P s19 (.act (unfAct 0 2)) s20 := act_step may_19

/-! ## The run -/

/-- The labels of the twenty transitions of the eight steps. -/
def labels : List (Label TS ℕ) :=
  [.will 0 ((uI 0).volition W (sig 𝒢)),
    .act (uI 0),
    .will 2 ((uI 2).volition W (sig 𝒢)),
    .act (uI 2),
    .will 0 ((uA 0).volition W (sig 𝒢)),
    .act (uA 0),
    .will 2 ((uA 2).volition W (sig 𝒢)),
    .act (uA 2),
    .will 0 ((acqAct 0 2).volition W (sig 𝒢)),
    .will 2 ((acqAct 0 2).volition W (sig 𝒢)),
    .act (acqAct 0 2),
    .will 0 ((uF 0).volition W (sig 𝒢)),
    .act (uF 0),
    .will 2 ((uF 2).volition W (sig 𝒢)),
    .act (uF 2),
    .will 0 ((befAct 0 2).volition W (sig 𝒢)),
    .will 2 ((befAct 0 2).volition W (sig 𝒢)),
    .act (befAct 0 2),
    .will 0 ((unfAct 0 2).volition W (sig 𝒢)),
    .act (unfAct 0 2)]

/-- The states of the run; the last state is repeated. -/
def states : ℕ → State TS ℕ
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | 5 => s5
  | 6 => s6
  | 7 => s7
  | 8 => s8
  | 9 => s9
  | 10 => s10
  | 11 => s11
  | 12 => s12
  | 13 => s13
  | 14 => s14
  | 15 => s15
  | 16 => s16
  | 17 => s17
  | 18 => s18
  | 19 => s19
  | _ + 20 => s20

theorem run_step : ∀ (n : ℕ) (l : Label TS ℕ), labels[n]? = some l →
    Step W 𝒢 P (states n) l (states (n + 1))
  | 0, l, h => by simp [labels] at h; subst h; exact step_0
  | 1, l, h => by simp [labels] at h; subst h; exact step_1
  | 2, l, h => by simp [labels] at h; subst h; exact step_2
  | 3, l, h => by simp [labels] at h; subst h; exact step_3
  | 4, l, h => by simp [labels] at h; subst h; exact step_4
  | 5, l, h => by simp [labels] at h; subst h; exact step_5
  | 6, l, h => by simp [labels] at h; subst h; exact step_6
  | 7, l, h => by simp [labels] at h; subst h; exact step_7
  | 8, l, h => by simp [labels] at h; subst h; exact step_8
  | 9, l, h => by simp [labels] at h; subst h; exact step_9
  | 10, l, h => by simp [labels] at h; subst h; exact step_10
  | 11, l, h => by simp [labels] at h; subst h; exact step_11
  | 12, l, h => by simp [labels] at h; subst h; exact step_12
  | 13, l, h => by simp [labels] at h; subst h; exact step_13
  | 14, l, h => by simp [labels] at h; subst h; exact step_14
  | 15, l, h => by simp [labels] at h; subst h; exact step_15
  | 16, l, h => by simp [labels] at h; subst h; exact step_16
  | 17, l, h => by simp [labels] at h; subst h; exact step_17
  | 18, l, h => by simp [labels] at h; subst h; exact step_18
  | 19, l, h => by simp [labels] at h; subst h; exact step_19
  | n + 20, l, h => by simp [labels] at h

/-- "The following is a run of `𝒢` over `P`": the eight steps, of
twenty transitions. -/
def theRun : Run W 𝒢 P where
  state := states
  label n := labels[n]?
  init := rfl
  step := run_step
  stop := by
    intro n h
    have hn : 20 ≤ n := by simpa [labels] using h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 20 := ⟨n - 20, by omega⟩
    exact ⟨rfl, List.getElem?_eq_none (by simp [labels])⟩

/-- An implication of a contract of `𝒢` has a guard. -/
theorem imp_guards {G : Contract TS} (hG : G ∈ 𝒢) {C : Imp TS} (hC : G.ImpIn C) :
    ∃ v, v ∈ C.guards := by
  rcases hC with rfl | ⟨n, hn, rfl⟩
  · exact ⟨_, List.mem_singleton_self _⟩
  · rcases mem_𝒢.1 hG with rfl | rfl | rfl
    · simp [identity] at hn
    · simp [acquaintance, own] at hn
      rcases hn with rfl | rfl <;> exact ⟨"Alice", by simp [acquaintI, acquaint, knImp, introduce]⟩
    · simp [friendship, own] at hn
      rcases hn with rfl | rfl <;> exact ⟨"Alice", by simp [befriend, unfriend]⟩

/-- No act may be taken in a state with no will. -/
theorem not_may_of_wills_empty {s : State TS ℕ} (h : s.wills = ∅) (a : Act TS ℕ) :
    ¬ MayBeTaken W 𝒢 P s a := by
  intro hm
  obtain ⟨v, hv⟩ := imp_guards hm.isAct.mem hm.isAct.impIn
  have := hm.willed _ ⟨v, hv, rfl⟩
  rw [h] at this
  exact this

/-- "No act may be taken in the last state." -/
theorem last_not_may (a : Act TS ℕ) : ¬ MayBeTaken W 𝒢 P s20 a := not_may_of_wills_empty w20 a

/-- "So the run is correct." -/
theorem theRun_correct : theRun.Correct :=
  fun a n h => absurd (h (n + 20) (by omega)) (last_not_may a)

/-! ## The local states that the paper names -/

/-- After step 2: "Then `c_p = {undertake(T)}`, and `W_p` is empty." -/
theorem conf_s2 : s2.conf 0 = {undertakeAtom TI} := by
  ext a; conf_tac

/-- After step 3: "Then `c_p = c_q = {undertake(T), undertake(T')}`." -/
theorem conf_s8 : s8.conf 0 = {undertakeAtom TI, undertakeAtom TA} ∧
    s8.conf 2 = {undertakeAtom TI, undertakeAtom TA} := by
  refine ⟨?_, ?_⟩ <;> ext a <;> conf_tac

/-- After step 5: "Then `c_p` has `knows(q)`, `c_q` has `knows(p)`, and `W_p` and `W_q` are
empty." -/
theorem conf_s11 : s11.conf 0 = {undertakeAtom TI, undertakeAtom TA, gAtom knows 2} ∧
    s11.conf 2 = {undertakeAtom TI, undertakeAtom TA, gAtom knows 0} ∧ s11.wills = ∅ := by
  refine ⟨?_, ?_, w11⟩ <;> ext a <;> conf_tac <;> tauto

/-- After step 6: "Then `c_p` and `c_q` have `undertake(T'')`." -/
theorem conf_s15 : undertakeAtom TF ∈ s15.conf 0 ∧ undertakeAtom TF ∈ s15.conf 2 := by
  constructor <;> conf_tac

/-- After step 8: "Then `c_p` and `c_q` are as after step 6." -/
theorem conf_s20 : s20.conf 0 = s15.conf 0 ∧ s20.conf 2 = s15.conf 2 := by
  constructor <;> ext a <;> conf_tac <;> constructor
  all_goals first | tauto | (rintro (((h | h) | h) | h) <;> subst h <;> simp)

/-! ## After step 4 -/

/-- "`i₂ = ⟨Acquaint, {p, q} ⊢ p:knows(q), q:knows(p)⟩`", the volition of Acquaint with `p` for `Alice` and
`q` for `Bob`. -/
theorem i2_eq : (acqAct 0 2).volition W (sig 𝒢) =
    ⟨(acqAct 0 2).imp, {0, 2}, {l | l ∈ [(⟨false, 0, (gAtom knows 2).up⟩ : GLit ℕ), ⟨false, 2, (gAtom knows 0).up⟩]}⟩ := by
  unfold Act.volition
  rw [acqAct_parts, acqAct_head (by decide)]

/-- "`p` wills `i₂`.  No act with the volition `i₂` may be taken, since `q` does not will it": the
state is `s9`, after step 4. -/
theorem i2_not_may {a : Act TS ℕ} (hv : a.volition W (sig 𝒢) = (acqAct 0 2).volition W (sig 𝒢)) :
    ¬ MayBeTaken W 𝒢 P s9 a := by
  intro hm
  have hg : ∀ g ∈ a.guards W, g = 0 := by
    intro g hg
    have h := hm.willed g hg
    rw [w9, hv] at h
    exact congrArg Prod.fst (Set.mem_singleton_iff.1 h)
  have hp : a.participants W = {0, 2} := (congrArg Volition.parts hv).trans (acqAct_parts 0 2)
  have hh : ∀ l, l ∈ a.head W (sig 𝒢) ↔ l ∈ (acqAct 0 2).head W (sig 𝒢) :=
    fun l => Set.ext_iff.1 (congrArg Volition.head hv) l
  have h1 : (⟨false, 0, (gAtom knows 2).up⟩ : GLit ℕ) ∈ a.head W (sig 𝒢) := (hh _).2 (by rw [acqAct_head (by decide)]; simp)
  have h2 : (⟨false, 2, (gAtom knows 0).up⟩ : GLit ℕ) ∈ a.head W (sig 𝒢) := (hh _).2 (by rw [acqAct_head (by decide)]; simp)
  have hk : ∃ l ∈ a.imp.head, l.atom.pred = knows := by
    obtain ⟨l, hl, he, -⟩ := Act.mem_head.1 h1
    exact ⟨l, hl, congrArg (fun L : GLit ℕ => L.atom.pred) he⟩
  obtain ⟨l, hl, hlp⟩ := hk
  rcases hm.isAct.impIn with hC | ⟨n, hn, hC⟩
  · rw [hC] at hl
    simp [Contract.impliedUndertaking] at hl
    subst hl
    simp [Contract.undLit, undertakeAtom, knows] at hlp
  · rcases mem_𝒢.1 hm.isAct.mem with hG | hG | hG <;> rw [hG] at hn hC
    · simp [identity] at hn
    · simp [acquaintance, own] at hn
      rcases hn with rfl | rfl
      · rw [Contract.withUndertakings_of_not_creates _ not_creates_acquaintI] at hC
        have h2P : (2 : ℕ) ∈ a.participants W := by rw [hp]; simp
        obtain ⟨v, hv', he⟩ := h2P
        rw [hC, agents_acquaintI] at hv'
        have : (2 : ℕ) = 0 := hg 2 ⟨v, by rw [hC]; simpa [acquaintI, acquaint, knImp] using hv', he⟩
        omega
      · rw [Contract.withUndertakings_of_not_creates _ not_creates_introduce] at hC
        obtain ⟨l1, g1, e1, -⟩ := Act.mem_head.1 h1
        obtain ⟨l2, g2, e2, -⟩ := Act.mem_head.1 h2
        rw [hC] at g1 g2
        have : l1 = l2 := (List.mem_singleton.1 g1).trans (List.mem_singleton.1 g2).symm
        have := congrArg (fun L : GLit ℕ => L.agent) (e1.symm.trans (this ▸ e2))
        simp at this
    · simp [friendship, own] at hn
      rcases hn with rfl | rfl
      · rw [Contract.withUndertakings_of_not_creates _ not_creates_befriend] at hC
        rw [hC] at hl
        have := (head_befriend hl).1
        rw [hlp] at this
        simp [knows, friend, TA, TF] at this
      · rw [Contract.withUndertakings_of_not_creates _ not_creates_unfriend] at hC
        rw [hC] at hl
        have := (head_unfriend hl).1
        rw [hlp] at this
        simp [knows, friend, TA, TF] at this

/-! ## A run that is not correct -/

/-- The run of one transition: `p` wills `i₁`, the volition of the implied undertaking of
Identity, and no act is taken. -/
def badRun : Run W 𝒢 P where
  state n := match n with
    | 0 => s0
    | _ + 1 => s1
  label n := match n with
    | 0 => some (.will 0 ((uI 0).volition W (sig 𝒢)))
    | _ + 1 => none
  init := rfl
  step := by
    intro n l h
    cases n with
    | zero => simp at h; subst h; exact step_0
    | succ n => simp at h
  stop := by
    intro n h
    cases n with
    | zero => simp at h
    | succ n => exact ⟨rfl, rfl⟩

/-- The run is not correct: the implied undertaking of Identity may be taken in its last state, and no
act is taken. -/
theorem badRun_not_correct : ¬ badRun.Correct := by
  intro h
  obtain ⟨m, hm, b, ht, -⟩ := h (uI 0) 1 (by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact may_1)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [Run.Takes, badRun] at ht

end

end Grassroots.Calculus.Examples
