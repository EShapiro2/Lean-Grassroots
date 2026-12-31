/-
Implementing Volition-Guarded Multiagent Atomic Transactions, Section 4 (Sufficient Voters): a system
that satisfies each hypothesis of Theorem (Sufficient Voters), item 1.  So the theorem is not vacuous.
-/
import Grassroots.IVMAT.Insufficient

namespace Grassroots.IVMAT.Example

/-- The atoms of the example: an undertaking, a friend, a message received, and a greeting done. -/
inductive At
  | und | friend | note | done
  deriving DecidableEq

instance : Finite At :=
  Finite.of_injective (fun a : At => match a with | .und => (0 : Fin 4) | .friend => 1 | .note => 2 | .done => 3)
    fun a b h => by cases a <;> cases b <;> simp at h ⊢

/-- The acts of two persons, `0` and `1`: each undertakes the contract, both become friends, `0`
sends a message, of which `1` is a recipient, and the two greet, with no guard. -/
inductive Act
  | undertake (x : Fin 2)
  | befriend
  | tell
  | greet

open At Act

def sys : Sys (Fin 2) At Act Act where
  person _ := True
  operated _ := False
  undertaking a := a = und
  isLocal s := s.Finite
  loose _ := True
  parts | undertake x => {x} | _ => Set.univ
  guards | undertake x => {x} | befriend => Set.univ | tell => {0} | greet => ∅
  voters | undertake x => {x} | befriend => Set.univ | tell => {0} | greet => Set.univ
  initiators | undertake x => {x} | befriend => Set.univ | tell => {0} | greet => {0}
  created _ := ∅
  starter _ := 0
  proposer | undertake x => x | _ => 0
  vol g := g
  add | undertake x => fun y _ => {a | y = x ∧ a = und} | befriend => fun _ _ => {friend}
      | tell => fun y _ => {a | y = 1 ∧ a = note} | greet => fun _ _ => {done}
  del _ _ _ := ∅
  cond | undertake _ => fun _ s => und ∉ s | befriend => fun _ s => und ∈ s ∧ friend ∉ s
       | tell => fun y s => und ∈ s ∧ (y = 0 → friend ∈ s)
       | greet => fun _ s => und ∈ s ∧ friend ∈ s ∧ done ∉ s
  condOther | tell => fun y s => y = 0 → friend ∈ s | _ => fun _ _ => True
  condInit | greet => fun _ s => und ∈ s ∧ friend ∈ s | _ => fun _ _ => True
  condHead _ _ _ := True
  unnamed | befriend => fun x => {z | z ≠ x} | _ => fun _ => ∅
  conflict _ _ _ := True

def del (_ : Fin 2) : Set At := {note}

theorem wf : sys.WF where
  guards_voters g := by cases g <;> simp [sys]
  voters_parts g := by cases g <;> simp [sys]
  creating g h := absurd rfl h
  initiators_parts g := by cases g <;> simp [sys]
  proposer g h := by cases g <;> simp [sys] at h ⊢
  proposer_voter g h := by cases g <;> simp [sys] at h ⊢
  vol_voters g g' h := by cases (show g = g' from h); rfl
  vol_parts g g' h := by cases (show g = g' from h); rfl
  vol_add g g' h := by cases (show g = g' from h); rfl
  vol_del g g' h := rfl
  add_parts g x _ h := by cases g <;> simp [sys] at h ⊢; simp [h]
  del_parts g x _ h := rfl
  permanent g x _ a h := absurd h id
  local_reach _ _ _ := Set.toFinite _
  local_subset _ _ _ _ := Set.toFinite _
  local_finite _ h := h
  local_loose _ _ _ _ := Set.toFinite _
  local_put _ _ _ _ _ _ _ := Set.toFinite _
  undertaken_put g x s hx h := by
    refine ⟨und, ?_, rfl⟩
    cases g with
    | undertake y => exact .inr ⟨hx, rfl⟩
    | befriend => exact .inl ⟨h.1, id⟩
    | tell => exact .inl ⟨h.1, id⟩
    | greet => exact .inl ⟨h.1, id⟩
  add_finite _ _ _ _ := Set.toFinite _
  conflict_symm _ _ _ _ := trivial
  conflict_vol _ _ _ _ _ := trivial
  apart _ _ _ _ _ h := absurd trivial h
  indiff g x _ s s' h := by
    obtain rfl : s = s' := Set.ext fun a => by
      by_contra h'
      obtain ⟨_, _, _, h, -⟩ := h a h'
      exact h trivial
    exact ⟨.rfl, .rfl, rfl, rfl⟩

theorem deliveries : sys.HasDeliveries del where
  recipient_del _ _ _ _ _ := rfl
  recipient_same g m _ _ _ _ := by cases g <;> rfl
  recipient_add g m _ h h' := by cases g <;> simp [sys, del] at h h' ⊢; exact absurd h h'
  voter_same g m _ _ _ _ := by cases g <;> exact ⟨rfl, rfl⟩
  voter_del _ _ _ _ _ ha := absurd ha id
  loose _ _ _ := trivial
  keeps g m h s _ d hd hc := by
    obtain rfl : d = note := hd
    cases g <;> simpa [sys] using hc

theorem heads : Heads sys del := ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

theorem acts : Acts sys where
  changes g h := by
    cases g with
    | greet => exact ⟨0, trivial, fun s _ hr e => hr.2.2 (e ▸ .inr rfl)⟩
    | befriend => simp [sys] at h
    | _ => simp [sys] at h
  guard_initiator g h := by cases g <;> simp [sys] at h ⊢
  init_cond g x s h hc := by cases g <;> simp [sys] at hc ⊢; exact ⟨hc.1, hc.2.1⟩
  undertaken g x s h _ hc := by
    cases g with
    | greet => exact ⟨und, hc.1⟩
    | _ => simp [sys] at h
  created_parts g := Set.empty_subset _

theorem firsts : Firsts sys where
  first g h := by
    cases g with
    | undertake x => exact ⟨x, rfl, rfl, fun h => absurd rfl h, fun z hz => absurd hz id⟩
    | befriend => exact ⟨0, trivial, trivial, fun h => absurd rfl h,
        fun z hz => ⟨hz, trivial, fun _ _ _ _ => ⟨trivial, trivial⟩⟩⟩
    | tell => exact ⟨0, rfl, rfl, fun h => absurd rfl h, fun z hz => absurd hz id⟩
    | greet => exact absurd rfl h
  other g x s h := by
    cases g with
    | tell => exact h.2
    | _ => trivial
  init g x s h := by cases g <;> simp [sys] at h ⊢; exact ⟨h.1, h.2.1⟩
  created _ _ _ h := absurd h id
  guarded _ _ := rfl
  creates _ _ h _ := absurd h id
  part g x s h hc := by
    cases g with
    | undertake => exact .inr (.inl h)
    | befriend => exact .inr (.inl trivial)
    | _ => exact .inr (.inr ⟨und, hc.1, rfl⟩)

def names : Names sys where
  occ | friend => Set.univ | _ => ∅
  names | undertake x => {x} | _ => Set.univ
  parts g := by cases g <;> exact subset_rfl
  add g x _ a h := by
    cases g <;> simp [sys] at h ⊢
    simp [h.2]
  other g x s hx hc z hz hzx := by
    cases g with
    | undertake y => exact absurd (hz.trans hx.symm) hzx
    | befriend => exact .inl hzx
    | tell => exact .inr (.inr ⟨friend, hc hx, trivial⟩)
    | greet => exact absurd hx id
  init g x s h hx hc z hz hzx := by
    cases g with
    | greet => exact ⟨friend, hc.2, trivial⟩
    | _ => simp [sys] at h

theorem friends {s : SState (Fin 2) At Act} (h : sys.Reach s) (x : Fin 2) :
    friend ∈ s.conf x → ∀ y, und ∈ s.conf y := by
  induction h generalizing x with
  | init => exact fun h => absurd h id
  | step _ hs ih =>
    cases hs with
    | will => exact ih x
    | unwill => exact ih x
    | @act _ g hm =>
      rintro (⟨h, -⟩ | h) y
      · exact .inl ⟨ih x h y, id⟩
      · cases g <;> simp [sys] at h
        exact .inl ⟨(hm.ready y trivial).1, id⟩

theorem suffice : sys.Suffice := by
  intro s h g _ hv x hx
  cases g with
  | tell =>
    refine ⟨friends h 0 ((hv 0 rfl).2 rfl) x, ?_⟩
    rintro rfl; exact (hv 0 rfl).2 rfl
  | _ => exact hv x hx

def tests : Tests sys del where
  atoms _ _ := ∅
  finite _ _ := Set.finite_empty
  tests g q _ s D hD _ hc _ := by
    have h1 : ∀ a, a ≠ note → (a ∈ s ∪ D ↔ a ∈ s) := fun a ha =>
      ⟨fun h => h.resolve_right fun h => ha (hD h), .inl⟩
    cases g <;> simpa [sys, h1] using hc
  conflict _ _ _ _ _ _ _ _ _ _ _ := trivial

def inits : Inits sys del where
  prims | greet => fun _ => {{und}, {friend}} | _ => fun _ => ∅
  comps _ _ := ∅
  prims_finite g _ := by cases g <;> exact Set.toFinite _
  comps_finite _ _ := Set.finite_empty
  of_all g p s _ _ h _ := by cases g <;> simp [sys] at h ⊢; exact h
  of_cond g p s _ _ h := by
    refine ⟨?_, by simp⟩
    cases g <;> simp [sys] at h ⊢
    exact ⟨h.1, h.2.1⟩
  prim_conflict _ _ _ _ _ _ _ _ _ _ _ := trivial
  comp_conflict _ _ _ _ h := absurd h id
  prim_apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  comp_apart _ _ _ _ h := absurd h id
  comp_only _ _ _ h := absurd h id
  comp_delivery _ _ _ _ h := absurd h id

instance : Countable Act := by
  have : Function.Injective fun g : Act => match g with
    | undertake x => x.val | befriend => 2 | tell => 3 | greet => 4 := by
    intro a b h
    cases a <;> cases b <;> simp at h ⊢ <;> omega
  exact this.countable

/-- Theorem (Sufficient Voters), item 1, of the example. -/
theorem example_implemented :
    (∀ r : PRun sys, sys.IsRun (induced r) (inducedLab r)) ∧
    (∀ r : PRun sys, r.CorrectWith ∅ → sys.CorrectFor (induced r) (inducedLab r) Set.univ) ∧
    ∀ ρ lab, sys.IsRun ρ lab → sys.CorrectFor ρ lab Set.univ →
      ∃ r : PRun sys, r.CorrectWith ∅ ∧ SameActs ρ lab (induced r) (inducedLab r) :=
  sufficient_voters wf heads deliveries ⟨acts, ⟨tests⟩, ⟨inits⟩, suffice⟩ firsts names

end Grassroots.IVMAT.Example
