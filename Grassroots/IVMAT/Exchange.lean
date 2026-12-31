/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): the transactions that are
due at an agent, one after the other, in each order; and Lemma (Invariants), items 3 and 4, with no assumption that the
voters suffice.
Source: EShapiro2/IVMAT, commit 3d5c123, sections/cvgi-correct.tex; and its next commit for the assumption of "The proposer" and
the exchange, by the mail of Distributed #21 of 2026-12-31 12:11 UTC (decision 223).
-/
import Grassroots.IVMAT.Contracts

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type} {S : Sys Ag Atom Vol A} {Δ : Ag → Set Atom} {x : Ag}

namespace Sys

/-- `s` is a local state, and has only atoms of predicates that are neither functional nor counted if it has no
undertaking. -/
def Sound (S : Sys Ag Atom Vol A) (s : Set Atom) : Prop :=
  S.isLocal s ∧ ((∀ a ∈ s, ¬ S.undertaking a) → ∀ a ∈ s, S.loose a)

theorem Sound.put (wf : S.WF) {s : Set Atom} {g : A} (hx : x ∈ S.voters g) (h : S.Sound s) (hc : S.cond g x s) :
    S.Sound (S.put x s g) :=
  ⟨wf.local_put g x s hx h.1 h.2 hc, fun h' => by
    obtain ⟨a, h1, h2⟩ := wf.undertaken_put g x s hx hc
    exact absurd h2 (h' a h1)⟩

theorem Sound.union (hΔ : S.HasDeliveries Δ) (wf : S.WF) {s D : Set Atom} (h : S.Sound s) (hf : D.Finite)
    (hD : D ⊆ Δ x) : S.Sound (s ∪ D) :=
  ⟨hΔ.local_union wf h.1 hf hD, fun h' a ha => ha.elim (h.2 (fun b hb => h' b (.inl hb)) a)
    fun hd => hΔ.loose x a (hD hd)⟩

/-- Of two acts that do not conflict at `x`, one changes the same there before and after the other, and its conditions
hold before if and only if they hold after. -/
theorem WF.put_same (wf : S.WF) {g h : A} (hg : x ∈ S.voters g) (hh : x ∈ S.voters h) (hn : ¬ S.conflict h g x)
    (s : Set Atom) : (S.cond g x (S.put x s h) ↔ S.cond g x s) ∧ S.add g x (S.put x s h) = S.add g x s ∧
      S.del g x (S.put x s h) = S.del g x s := by
  have hi : S.Indiff g x s (S.put x s h) := by
    intro a ha
    refine ⟨h, s, hh, hn, ?_⟩
    simp only [put, changes, Set.mem_union, Set.mem_sdiff] at ha ⊢
    tauto
  obtain ⟨h1, -, h2, h3⟩ := wf.indiff g x hg _ _ hi
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-- Two acts that do not conflict at `x` produce there the same in their two orders. -/
theorem WF.put_comm (wf : S.WF) {g h : A} (hg : x ∈ S.voters g) (hh : x ∈ S.voters h) (hn : ¬ S.conflict h g x)
    (s : Set Atom) : S.put x (S.put x s g) h = S.put x (S.put x s h) g := by
  have hn' : ¬ S.conflict g h x := fun hc => hn (wf.conflict_symm _ _ _ hc)
  obtain ⟨-, h1, h2⟩ := wf.put_same hg hh hn s
  obtain ⟨-, h3, h4⟩ := wf.put_same hh hg hn' s
  have ap := wf.apart g h x hg hh hn s s
  ext a
  have := ap a
  simp only [changes, Set.mem_union, not_or] at this
  rw [put, h3, h4, put, put, h1, h2, put]
  simp only [Set.mem_union, Set.mem_sdiff]
  tauto

/-- The transactions of the acts of a list, one after the other. -/
def puts (S : Sys Ag Atom Vol A) (x : Ag) (s : Set Atom) (l : List A) : Set Atom := l.foldl (S.put x) s

@[simp] theorem puts_nil (s : Set Atom) : S.puts x s [] = s := rfl
@[simp] theorem puts_cons (s : Set Atom) (g : A) (l : List A) : S.puts x s (g :: l) = S.puts x (S.put x s g) l := rfl
theorem puts_append (s : Set Atom) (l l' : List A) : S.puts x s (l ++ l') = S.puts x (S.puts x s l) l' :=
  List.foldl_append

/-- The acts of a list of which `x` is a voter of each, and no two of which conflict at `x`. -/
def Apart (S : Sys Ag Atom Vol A) (x : Ag) (l : List A) : Prop :=
  (∀ g ∈ l, x ∈ S.voters g) ∧ l.Pairwise fun g h => ¬ S.conflict g h x

theorem Apart.of_cons {g : A} {l : List A} (h : S.Apart x (g :: l)) : S.Apart x l :=
  ⟨fun k hk => h.1 k (.tail _ hk), (List.pairwise_cons.1 h.2).2⟩

/-- An act that conflicts with none of the acts of a list may be moved past them. -/
theorem WF.puts_comm (wf : S.WF) {g : A} (hg : x ∈ S.voters g) {l : List A} (hl : ∀ h ∈ l, x ∈ S.voters h ∧ ¬ S.conflict h g x)
    (s : Set Atom) : S.puts x (S.put x s g) l = S.put x (S.puts x s l) g := by
  induction l generalizing s with
  | nil => rfl
  | cons h l ih =>
    obtain ⟨h1, h2⟩ := hl h (.head _)
    rw [puts_cons, wf.put_comm hg h1 h2, ih (fun k hk => hl k (.tail _ hk)), puts_cons]

theorem WF.puts_same (wf : S.WF) {g : A} (hg : x ∈ S.voters g) {l : List A} (hl : ∀ h ∈ l, x ∈ S.voters h ∧ ¬ S.conflict h g x)
    (s : Set Atom) : S.cond g x (S.puts x s l) ↔ S.cond g x s := by
  induction l generalizing s with
  | nil => exact Iff.rfl
  | cons h l ih =>
    obtain ⟨h1, h2⟩ := hl h (.head _)
    rw [puts_cons, ih (fun k hk => hl k (.tail _ hk)), (wf.put_same hg h1 h2 s).1]

/-- "in each order": a list of acts that do not conflict at `x` produces there the same in each order. -/
theorem WF.puts_perm (wf : S.WF) {l l' : List A} (hp : l.Perm l') (h : S.Apart x l) (s : Set Atom) :
    S.puts x s l = S.puts x s l' := by
  induction hp generalizing s with
  | nil => rfl
  | cons g _ ih => exact ih h.of_cons _
  | swap g k l =>
    have h1 := (List.pairwise_cons.1 h.2).1 g (.head _)
    simp only [puts_cons]
    rw [wf.put_comm (h.1 k (.head _)) (h.1 g (.tail _ (.head _))) fun hc => h1 (wf.conflict_symm _ _ _ hc)]
  | trans h1 _ ih1 ih2 =>
    rw [ih1 h, ih2 ⟨fun g hg => h.1 g (h1.mem_iff.2 hg), h.2.perm h1 fun hc hc' => hc (wf.conflict_symm _ _ _ hc')⟩]

/-- The acts of the list are ready at `x` in `s`, which is sound. -/
structure Rdy (S : Sys Ag Atom Vol A) (x : Ag) (s : Set Atom) (l : List A) : Prop where
  sound : S.Sound s
  cond : ∀ g ∈ l, S.cond g x s
  apart : S.Apart x l

/-- Then the acts after the first are ready in what the first produces. -/
theorem Rdy.tail (wf : S.WF) {s : Set Atom} {g : A} {l : List A} (h : S.Rdy x s (g :: l)) : S.Rdy x (S.put x s g) l :=
  ⟨h.sound.put wf (h.apart.1 g (.head _)) (h.cond g (.head _)), fun k hk =>
    (wf.put_same (h.apart.1 k (.tail _ hk)) (h.apart.1 g (.head _)) ((List.pairwise_cons.1 h.apart.2).1 k hk) s).1.2
      (h.cond k (.tail _ hk)), h.apart.of_cons⟩

theorem Rdy.puts (wf : S.WF) {s : Set Atom} {l : List A} (h : S.Rdy x s l) : S.Sound (S.puts x s l) := by
  induction l generalizing s with
  | nil => exact h.sound
  | cons g l ih => exact ih (h.tail wf)

/-- Of a list in two parts, the first is ready, and the second is ready in what the first produces. -/
theorem Rdy.append (wf : S.WF) {s : Set Atom} {l l' : List A} (h : S.Rdy x s (l ++ l')) :
    S.Rdy x s l ∧ S.Rdy x (S.puts x s l) l' := by
  refine ⟨⟨h.sound, fun g hg => h.cond g (List.mem_append_left _ hg),
    fun g hg => h.apart.1 g (List.mem_append_left _ hg), (List.pairwise_append.1 h.apart.2).1⟩, ?_⟩
  induction l generalizing s with
  | nil => exact h
  | cons g l ih => exact ih (h.tail wf)

/-- Deliveries are the same before and after acts that `x` is a voter of. -/
theorem puts_union (hΔ : S.HasDeliveries Δ) {l : List A} (hl : ∀ g ∈ l, x ∈ S.voters g) {D : Set Atom} (hD : D ⊆ Δ x)
    (s : Set Atom) : S.puts x (s ∪ D) l = S.puts x s l ∪ D := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih =>
    have hv := hl g (.head _)
    obtain ⟨h1, h2⟩ := hΔ.voter_same g x hv s D hD
    have e : S.put x (s ∪ D) g = S.put x s g ∪ D := by
      rw [put, h1, h2]
      ext a
      have := fun ha hd => hΔ.voter_del g x hv s a ha (hD hd)
      simp only [put, Set.mem_union, Set.mem_sdiff]
      tauto
    rw [puts_cons, e, ih fun k hk => hl k (.tail _ hk), puts_cons]

/-- Acts that change no atom of `K` at `x` keep each atom of `K` as it was. -/
theorem puts_keeps {K : Set Atom} {l : List A} (hl : ∀ g ∈ l, ∀ s, ∀ d ∈ K, d ∉ S.changes g x s) (s : Set Atom) :
    ∀ d ∈ K, d ∈ S.puts x s l ↔ d ∈ s := by
  induction l generalizing s with
  | nil => exact fun _ _ => Iff.rfl
  | cons g l ih =>
    intro d hd
    rw [puts_cons, ih (fun k hk => hl k (.tail _ hk)) _ d hd]
    have := hl g (.head _) s d hd
    simp only [changes, put, Set.mem_union, Set.mem_sdiff] at this ⊢
    tauto

theorem Apart.perm (wf : S.WF) {l l' : List A} (hp : l.Perm l') (h : S.Apart x l) : S.Apart x l' :=
  ⟨fun g hg => h.1 g (hp.mem_iff.2 hg), h.2.perm hp fun hc hc' => hc (wf.conflict_symm _ _ _ hc')⟩

theorem Rdy.perm (wf : S.WF) {s : Set Atom} {l l' : List A} (hp : l.Perm l') (h : S.Rdy x s l) : S.Rdy x s l' :=
  ⟨h.sound, fun g hg => h.cond g (hp.mem_iff.2 hg), h.apart.perm wf hp⟩

/-- `F` holds after each prefix of the list. -/
def Along (S : Sys Ag Atom Vol A) (x : Ag) (F : Set Atom → Prop) (s : Set Atom) (l : List A) : Prop :=
  ∀ l₁ l₂, l = l₁ ++ l₂ → F (S.puts x s l₁)

theorem along_cons {F : Set Atom → Prop} {s : Set Atom} {g : A} {l : List A} :
    S.Along x F s (g :: l) ↔ F s ∧ S.Along x F (S.put x s g) l := by
  constructor
  · intro h
    exact ⟨h [] _ rfl, fun l₁ l₂ e => h (g :: l₁) l₂ (by rw [e]; rfl)⟩
  · rintro ⟨h1, h2⟩ l₁ l₂ e
    cases l₁ with
    | nil => exact h1
    | cons k l₁ =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h2 _ _ rfl

theorem along_snoc {F : Set Atom → Prop} {s : Set Atom} {g : A} {l : List A} (h : S.Along x F s l)
    (h' : F (S.puts x s (l ++ [g]))) : S.Along x F s (l ++ [g]) := by
  intro l₁ l₂ e
  rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₂, k, rfl⟩
  · rw [List.append_nil] at e; rw [← e]; exact h'
  · rw [List.concat_eq_append, ← List.append_assoc] at e
    obtain ⟨e, -⟩ := List.append_inj' e rfl
    exact h l₁ l₂ e

/-- "Let `a` be one of these atoms, and let two acts that change the state of `p` not conflict at `p`.  We assume that `a`
is true at `p` after the second alone, if it is true before the two, after the first, and after both."  Here `F s` is that
`a` is true in the local state `s`.
Difference: narrower.  Lean assumes it only of two acts that `x` is a voter of, and that are ready at `x`. -/
def Skips (S : Sys Ag Atom Vol A) (x : Ag) (F : Set Atom → Prop) : Prop :=
  ∀ g h s, x ∈ S.voters g → x ∈ S.voters h → ¬ S.conflict h g x → S.isLocal s → S.cond g x s → S.cond h x s →
    F s → F (S.put x s g) → F (S.put x (S.put x s g) h) → F (S.put x s h)

/-- "So we exchange neighbours until the acts whose transactions `m` took come first.  After each exchange `a` is still
true after each act, by the assumption": of one act `h` that is taken before those before it. -/
theorem Along.take (wf : S.WF) {F : Set Atom → Prop} (hF : S.Skips x F) {h : A} {l₁ l₂ : List A} {s : Set Atom}
    (hr : S.Rdy x s (l₁ ++ h :: l₂)) (ha : S.Along x F s (l₁ ++ h :: l₂)) : S.Along x F (S.put x s h) (l₁ ++ l₂) := by
  induction l₁ generalizing s with
  | nil => exact (along_cons.1 ha).2
  | cons g l₁ ih =>
    obtain ⟨h1, h2⟩ := along_cons.1 ha
    have ih := ih (hr.tail wf) h2
    have hv := hr.apart.1 g (.head _)
    have hv' := hr.apart.1 h (.tail _ (List.mem_append_right _ (.head _)))
    have hn := (List.pairwise_cons.1 hr.apart.2).1 h (List.mem_append_right _ (.head _))
    have hn' : ¬ S.conflict h g x := fun hc => hn (wf.conflict_symm _ _ _ hc)
    refine along_cons.2 ⟨hF g h s hv hv' hn' hr.sound.1 (hr.cond g (.head _))
      (hr.cond h (.tail _ (List.mem_append_right _ (.head _)))) h1 (h2 [] _ rfl) (ih [] _ rfl), ?_⟩
    rw [← wf.put_comm hv hv' hn']
    exact ih

end Sys

end Grassroots.IVMAT
