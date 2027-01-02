/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): where the requests and the
answers are, for the proof of Proposition (Liveness in a Run with Stopped Agents).
Source: EShapiro2/IVMAT, commit 32623e3, sections/cvgi-correct.tex.
-/
import Grassroots.IVMAT.Messages

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Grassroots.IVMAT

variable {Ag Atom Vol A : Type}

/-- `p` has counted to `k`. -/
def Cnt (c : PConf Ag Atom Vol A) (p : Ag) (k : ℕ) : Prop := ∃ n, .count n ∈ c p ∧ k ≤ n

theorem eq_sendTo [LinearOrder Ag] {x y : Ag} {μ : Msg Ag A} {b : PAtom Ag Atom Vol A} :
    b = sendTo x μ y ↔ (y = x ∧ b = .recd μ) ∨ (y ≠ x ∧ b = .send μ y) := by
  unfold sendTo; split_ifs with h <;> simp [h]

/-- Where the requests, their cancellations and their answers are. -/
structure Reqs [LinearOrder Ag] (S : Sys Ag Atom Vol A) (c : PConf Ag Atom Vol A) (H : Hist Ag A) : Prop where
  req_ok : ∀ x p k g y, .send (.req p k g) y ∈ c x → x = p ∧ y ∈ S.guards g ∧ y ≠ p ∧ .recd (.req p k g) ∉ c y ∧
    IsProposer S g p ∧ Cnt c p k
  rec_ok : ∀ p k g y, .recd (.req p k g) ∈ c y → y ∈ S.guards g ∧ y ≠ p ∧ IsProposer S g p ∧ Cnt c p k
  again_ok : ∀ x e g, .again e g ∈ c x → (e, g) ∈ H.atts ∧ x ∈ S.voters g ∧ x ≠ e.by_
  ready_le : ∀ x p k a y, .recd (.ready ⟨p, k, a⟩ y) ∈ c x ∨ (∃ z, .send (.ready ⟨p, k, a⟩ y) z ∈ c x) →
    Cnt c p k
  ready_from : ∀ x e y z, .send (.ready e y) z ∈ c x → x = y ∧ z = e.by_ ∧ y ≠ e.by_
  no_from : ∀ x e y z, .send (.no e y) z ∈ c x → x = y
  cancel_ok : ∀ x p k g, .recd (.cancel p k g) ∈ c x ∨ (∃ z, .send (.cancel p k g) z ∈ c x) →
    (∀ a g', .asked k a g' ∉ c p) ∧ Cnt c p k
  com_req : ∀ p k a, (⟨p, k, a⟩ : Att Ag) ∈ H.com → ∀ a' g, .asked k a' g ∉ c p
  act_one : ∀ p k g y a g', .send (.req p k g) y ∈ c p ∨ .recd (.req p k g) ∈ c y →
    .asked k a g' ∈ c p ∨ ((⟨p, k, a⟩ : Att Ag), g') ∈ H.atts → g' = g
  asked_req : ∀ p k a g y, .asked k a g ∈ c p → y ∈ S.guards g → y ≠ p → .recd (.req p k g) ∈ c y ∨
    a = 0 ∧ .send (.req p k g) y ∈ c p ∧ .recd (.ready ⟨p, k, 0⟩ y) ∉ c y ∧ .recd (.ready ⟨p, k, 0⟩ y) ∉ c p ∧
      .send (.ready ⟨p, k, 0⟩ y) p ∉ c y
  ended : ∀ p k g y, .send (.req p k g) y ∈ c p ∨ .recd (.req p k g) ∈ c y → (∃ a, .asked k a g ∈ c p) ∨
    .send (.cancel p k g) y ∈ c p ∨ .recd (.cancel p k g) ∈ c y ∨
      .recd (.req p k g) ∈ c y ∧ ∃ a, .send (.commit ⟨p, k, a⟩ g) y ∈ c p ∨ .recd (.commit ⟨p, k, a⟩ g) ∈ c y
  answered : ∀ p k g y, .asked k 0 g ∈ c p → y ≠ p → .recd (.ready ⟨p, k, 0⟩ y) ∈ c y →
    .send (.ready ⟨p, k, 0⟩ y) p ∈ c y ∨ .recd (.ready ⟨p, k, 0⟩ y) ∈ c p
  open_or : ∀ p k a g, .asked k a g ∈ c p → a ≠ 0 → (∃ y, .sent ⟨p, k, a⟩ y ∈ c p) ∨ ∃ z, .waits ⟨p, k, a⟩ z ∈ c p
  no_voted : ∀ e y, .recd (.no e y) ∈ c e.by_ ∨ .send (.no e y) e.by_ ∈ c y → e ∉ H.com → e ∉ H.abt →
    ∃ g, .voted e g ∈ c y
  voted_com : ∀ y e g, .voted e g ∈ c y → e ∉ H.com
  waits_at : ∀ p k a g z, .waits ⟨p, k, a⟩ z ∈ c p → .asked k a g ∈ c p → z ∈ S.voters g ∧ z ≠ p ∧
    (∀ x, .send (.abort ⟨p, k, a⟩) z ∉ c x) ∧ .recd (.abort ⟨p, k, a⟩) ∉ c z ∧
    (.voted ⟨p, k, a⟩ g ∈ c z ∧ (.send (.retry ⟨p, k, a⟩) z ∈ c p ∨ .recd (.retry ⟨p, k, a⟩) ∈ c z) ∨
      .again ⟨p, k, a⟩ g ∈ c z ∨ .send (.ready ⟨p, k, a⟩ z) p ∈ c z ∨ .recd (.ready ⟨p, k, a⟩ z) ∈ c p)

variable [LinearOrder Ag] {S : Sys Ag Atom Vol A} {c : PConf Ag Atom Vol A} {H : Hist Ag A}

theorem Reqs.initial : Reqs S (fun _ => ∅) (⟨∅, ∅, ∅⟩ : Hist Ag A) := by
  constructor <;> simp [Cnt]

/-- Atoms of other kinds may be added. -/
theorem Reqs.other (h : Reqs S c H) {c' : PConf Ag Atom Vol A}
    (hc : ∀ x b, ¬ b.Other → (b ∈ c' x ↔ b ∈ c x)) : Reqs S c' H := by
  have e1 : ∀ x k, Cnt c' x k ↔ Cnt c x k := fun x k => by simp only [Cnt, fun n => hc x (.count n) id]
  have e3 := fun x k a g => hc x (.asked k a g) id
  have e4 := fun x e y => hc x (.sent e y) id
  have e5 := fun x e y => hc x (.waits e y) id
  have e6 := fun x μ => hc x (.recd μ) id
  have e7 := fun x μ y => hc x (.send μ y) id
  have e8 := fun x e g => hc x (.voted e g) id
  have e9 := fun x e g => hc x (.again e g) id
  clear hc
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  constructor <;> simp only [e1, e3, e4, e5, e6, e7, e8, e9] <;> assumption

theorem Cnt.le (h : Inv S c H) {p : Ag} {k : ℕ} (hk : Cnt c p k) : ∀ n, .count n ∈ c p → k ≤ n := by
  obtain ⟨m, hm, hkm⟩ := hk
  intro n hn
  rwa [h.count_unique p n m hn hm]

theorem Cnt.loc (h : Inv S c H) {u : Ag} {l : Rule Ag Vol A} {D N : PLoc Ag Atom Vol A} (hf : Fires S u (c u) l D N)
    {p : Ag} {k : ℕ} (hk : Cnt c p k) : Cnt (Function.update c u ((c u \ D) ∪ N)) p k := by
  have hl := hk.le h
  obtain ⟨n, hn, hkn⟩ := hk
  have i := fun m => h.count_unique p m n
  clear h
  simp only [Cnt, mem_upd]
  cases hf <;> simp [clears, toGuards, cancelHead, eq_sendTo] <;> first | done | grind | skip
  rename_i g m _ _ hm _ _ _
  by_cases hp : p = u
  · subst hp
    exact ⟨m + 1, Or.inl ⟨rfl, Or.inr rfl⟩, by grind⟩
  · exact ⟨n, Or.inr ⟨hp, hn⟩, hkn⟩

theorem Cnt.comm {u v : Ag} (hxy : u ≠ v) {μ : Msg Ag A} {p : Ag} {k : ℕ} (hk : Cnt c p k) :
    Cnt (Function.update (Function.update c u (c u \ {.send μ v})) v (insert (.recd μ) (c v))) p k := by
  obtain ⟨n, hn, hkn⟩ := hk
  refine ⟨n, ?_, hkn⟩
  rw [mem_comm hxy]
  grind

end Grassroots.IVMAT
