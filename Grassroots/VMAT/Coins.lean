/-
Volition-Guarded Multiagent Atomic Transactions, Section 4.2: Grassroots Currencies.
Source: EShapiro2/Grassroots-atomic-transactions, commit 9a2957b,
sections/platform-coins.tex and sections/appendix-proofs.tex.
-/
import Grassroots.VMAT.Extending
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.DeriveCountable

namespace Grassroots.VMAT.GC

open Grassroots.Calculus (Closed SeqFinite SeqPrefix)
open Multiset (count)

variable {Ag : Type} [DecidableEq Ag]

/-! ## Definition (Coins, Lots)

"A `p`-coin is a unit of debt issued by `p ∈ Π`."  A coin is its issuer.  "Each agent `p` maintains
as its local state a multiset `c_p` of members of `𝓑(P)`, initially `∅`." -/

/-- "A lot is a multiset of `k ≥ 1` `u`-coins."
"A `p`-coin, denoted `¢_p`, is a unit of debt issued by `p ∈ Π`."  "We let `𝓑(P)` denote the coins
of agents `P ⊂ Π`."  "Each agent `p` maintains as its local state a multiset `c_p` of members of
`𝓑(P)`, initially `∅`; we write `∪` and `∖` for multiset union and difference."
Difference: representation.  Decision 82. -/
abbrev lot (k : ℕ) (u : Ag) : Multiset Ag := Multiset.replicate k u

/-- "Mint, over `{p}`: `c'_p := c_p ∪ ¢^k_p`, `k ≥ 1`.  Guarded by `p`."
Difference: representation.  Decision 82. -/
structure IsMint (p : Ag) (k : ℕ) (t : MTrans Ag (Multiset Ag)) : Prop where
  pos : 1 ≤ k
  parts : t.parts = {p}
  post : t.tgt p = t.src p + lot k p

/-- "Swap, over `{p,q}`: `c'_p := (c_p ∪ y) ∖ x`, `c'_q := (c_q ∪ x) ∖ y`, provided `x ⊆ c_p` and
`y ⊆ c_q` are lots", with `x` the lot of `k` `u`-coins and `y` the lot of `k'` `v`-coins.
Difference: representation.  Decision 82. -/
structure IsSwap (p q : Ag) (k : ℕ) (u : Ag) (k' : ℕ) (v : Ag) (t : MTrans Ag (Multiset Ag)) :
    Prop where
  ne : p ≠ q
  parts : t.parts = {p, q}
  pos : 1 ≤ k
  pos' : 1 ≤ k'
  hasp : lot k u ≤ t.src p
  hasq : lot k' v ≤ t.src q
  postp : t.tgt p = t.src p + lot k' v - lot k u
  postq : t.tgt q = t.src q + lot k u - lot k' v

/-- "Pay, over `{p,q}`: `c'_p := c_p ∖ ¢^k_q`, `c'_q := c_q ∪ ¢^k_q`, provided `¢^k_q ⊆ c_p`."
Difference: representation.  Decision 82. -/
structure IsPay (p q : Ag) (k : ℕ) (t : MTrans Ag (Multiset Ag)) : Prop where
  ne : p ≠ q
  parts : t.parts = {p, q}
  pos : 1 ≤ k
  has : lot k q ≤ t.src p
  postp : t.tgt p = t.src p - lot k q
  postq : t.tgt q = t.src q + lot k q

/-- "Redeem, over `{p,q}`: `c'_p := (c_p ∪ {¢_u}) ∖ {¢_q}`, `c'_q := (c_q ∪ {¢_q}) ∖ {¢_u}`,
provided `¢_q ∈ c_p` and `¢_u ∈ c_q`, a coin of any issuer `u`."
Difference: representation.  Decision 82. -/
structure IsRedeem (p q u : Ag) (t : MTrans Ag (Multiset Ag)) : Prop where
  ne : p ≠ q
  parts : t.parts = {p, q}
  hasp : q ∈ t.src p
  hasq : u ∈ t.src q
  postp : t.tgt p = t.src p + {u} - {q}
  postq : t.tgt q = t.src q + {q} - {u}

/-- The names of the transactions: a Mint by an agent of a lot, a Swap between a pair of two lots,
a Pay from a payer to a payee of a number of coins, a Redeem by a bearer from an issuer taking a
coin of an issuer. -/
inductive Kind (Ag : Type) where
  | mint (p : Ag) (k : ℕ)
  | swap (p q : Ag) (k : ℕ) (u : Ag) (k' : ℕ) (v : Ag)
  | pay (p q : Ag) (k : ℕ)
  | redeem (p q u : Ag)
  deriving Countable

/-- The machine transaction has the name. -/
def IsKind : Kind Ag → MTrans Ag (Multiset Ag) → Prop
  | .mint p k, t => IsMint p k t
  | .swap p q k u k' v, t => IsSwap p q k u k' v t
  | .pay p q k, t => IsPay p q k t
  | .redeem p q u, t => IsRedeem p q u t

/-- "Minting is guarded by the minter.  A swap is guarded by both parties.  Paying and redeeming
are guarded by the initiator."
Difference: none.  Decision 83. -/
def guardOf : Kind Ag → Set Ag
  | .mint p _ => {p}
  | .swap p q _ _ _ _ => {p, q}
  | .pay p _ _ => {p}
  | .redeem p _ _ => {p}

/-- The participants of the transactions of a name. -/
def partsOf : Kind Ag → Set Ag
  | .mint p _ => {p}
  | .swap p q _ _ _ _ => {p, q}
  | .pay p q _ => {p, q}
  | .redeem p q _ => {p, q}

omit [DecidableEq Ag] in
theorem guardOf_sub (κ : Kind Ag) : guardOf κ ⊆ partsOf κ := by
  cases κ with
  | mint p k => exact subset_rfl
  | swap p q k u k' v => exact subset_rfl
  | pay p q k => intro z hz; exact Or.inl hz
  | redeem p q u => intro z hz; exact Or.inl hz

omit [DecidableEq Ag] in
theorem guardOf_nonempty (κ : Kind Ag) : (guardOf κ).Nonempty := by
  cases κ with
  | mint p k => exact ⟨p, rfl⟩
  | swap p q k u k' v => exact ⟨p, Or.inl rfl⟩
  | pay p q k => exact ⟨p, rfl⟩
  | redeem p q u => exact ⟨p, rfl⟩

theorem IsKind.parts {κ : Kind Ag} {t : MTrans Ag (Multiset Ag)} (h : IsKind κ t) :
    t.parts = partsOf κ := by
  cases κ with
  | mint p k => exact IsMint.parts h
  | swap p q k u k' v => exact IsSwap.parts h
  | pay p q k => exact IsPay.parts h
  | redeem p q u => exact IsRedeem.parts h

theorem IsSwap.symm {p q : Ag} {k k' : ℕ} {u v : Ag} {t : MTrans Ag (Multiset Ag)}
    (h : IsSwap p q k u k' v t) : IsSwap q p k' v k u t :=
  ⟨h.ne.symm, by rw [h.parts, Set.pair_comm], h.pos', h.pos, h.hasq, h.hasp, h.postq, h.postp⟩

/-- "A redemption is also the swap of the same two coins." -/
theorem IsRedeem.isSwap {p q u : Ag} {t : MTrans Ag (Multiset Ag)} (h : IsRedeem p q u t) :
    IsSwap p q 1 q 1 u t :=
  ⟨h.ne, h.parts, le_rfl, le_rfl, by
    rw [lot, Multiset.replicate_one]; exact Multiset.singleton_le.2 h.hasp, by
    rw [lot, Multiset.replicate_one]; exact Multiset.singleton_le.2 h.hasq, by
    rw [lot, lot, Multiset.replicate_one, Multiset.replicate_one]; exact h.postp, by
    rw [lot, lot, Multiset.replicate_one, Multiset.replicate_one]; exact h.postq⟩

/-- "The grassroots coins volition-guarded transactions."
Difference: none. -/
def spec (Ag : Type) [DecidableEq Ag] : VSpec Ag (Multiset Ag) where
  vg := {g | ∃ κ, IsKind κ g.trans ∧ g.guard = guardOf κ}
  ite := ∅

/-- "With local-states function mapping each `P ⊂ Π` to the multisets of members of `𝓑(P)`."
Difference: representation.  Decision 82. -/
def localStates (Ag : Type) : LocalStates Ag (Multiset Ag) where
  S := fun P => {s | ∀ e, e ∈ s → e ∈ P}
  init := fun _ e he => absurd he (Multiset.notMem_zero e)
  mono := fun _ _ h _ hs e he => h (hs e he)

/-- "Equivalence `∼` the least equivalence on their machine transactions that identifies Mint
transactions by the same agent of the same lot, Swap transactions between the same pair exchanging
the same lots, Pay transactions from the same payer to the same payee of the same number of coins,
and Redeem transactions by the same bearer from the same issuer taking a coin of the same
issuer."
Difference: reading.  Decision 83. -/
def rel : MTrans Ag (Multiset Ag) → MTrans Ag (Multiset Ag) → Prop :=
  labelRel (fun κ : Kind Ag => {t | IsKind κ t})

theorem mem_TR {t : MTrans Ag (Multiset Ag)} : t ∈ (spec Ag).TR ↔ ∃ κ : Kind Ag, IsKind κ t := by
  constructor
  · rintro ⟨g, ⟨κ, h, -⟩, rfl⟩
    exact ⟨κ, h⟩
  · rintro ⟨κ, h⟩
    exact ⟨⟨t, guardOf κ, by rw [h.parts]; exact guardOf_sub κ⟩, ⟨κ, h, rfl⟩, rfl⟩

theorem rel_equiv [Countable Ag] : TransEquiv (spec Ag).TR (rel (Ag := Ag)) :=
  labelRel_equiv _ _ (fun _ => mem_TR) (fun _ _ _ h h' => (IsKind.parts h).trans (IsKind.parts h').symm)

theorem guard_nonempty {g : VGTrans Ag (Multiset Ag)} (hg : g ∈ (spec Ag).vg) :
    g.guard.Nonempty := by
  obtain ⟨κ, -, h⟩ := hg
  rw [h]
  exact guardOf_nonempty κ

theorem vpSpec [Countable Ag] : VPSpec (localStates Ag) (spec Ag) (rel (Ag := Ag)) :=
  vpSpec_of_guarded rfl (fun _ hg => guard_nonempty hg) rel_equiv

/-- Definition (Grassroots Coins): "The grassroots coins protocol `GC` is the protocol over the
volition-guarded transactions above."
Difference: none. -/
abbrev GCp (Ag : Type) [DecidableEq Ag] [Countable Ag] : Protocol Ag (AState Ag (Multiset Ag)) :=
  vProtocol (localStates Ag) (spec Ag) rel vpSpec

/-! ## What a transaction puts into the holdings of a participant -/

/-- "Each puts into a participant's holdings coins of a participant or coins a participant
held." -/
theorem tgt_mem {κ : Kind Ag} {t : MTrans Ag (Multiset Ag)} (h : IsKind κ t) {z e : Ag}
    (hz : z ∈ t.parts) (he : e ∈ t.tgt z) : (∃ w, w ∈ t.parts ∧ e ∈ t.src w) ∨ e ∈ t.parts := by
  cases κ with
  | mint p k =>
    have h : IsMint p k t := h
    have hz' : z = p := by rw [h.parts] at hz; exact hz
    rw [hz', h.post] at he
    rcases Multiset.mem_add.1 he with he | he
    · exact Or.inl ⟨p, hz' ▸ hz, he⟩
    · exact Or.inr (by rw [(Multiset.mem_replicate.1 he).2]; exact hz' ▸ hz)
  | swap p q k u k' v =>
    have h : IsSwap p q k u k' v t := h
    have hp : p ∈ t.parts := by rw [h.parts]; exact Or.inl rfl
    have hq : q ∈ t.parts := by rw [h.parts]; exact Or.inr rfl
    have hz' : z = p ∨ z = q := by rw [h.parts] at hz; exact hz
    rcases hz' with hz' | hz'
    · rw [hz', h.postp] at he
      rcases Multiset.mem_add.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) he) with he | he
      · exact Or.inl ⟨p, hp, he⟩
      · exact Or.inl ⟨q, hq, Multiset.mem_of_le h.hasq he⟩
    · rw [hz', h.postq] at he
      rcases Multiset.mem_add.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) he) with he | he
      · exact Or.inl ⟨q, hq, he⟩
      · exact Or.inl ⟨p, hp, Multiset.mem_of_le h.hasp he⟩
  | pay p q k =>
    have h : IsPay p q k t := h
    have hp : p ∈ t.parts := by rw [h.parts]; exact Or.inl rfl
    have hq : q ∈ t.parts := by rw [h.parts]; exact Or.inr rfl
    have hz' : z = p ∨ z = q := by rw [h.parts] at hz; exact hz
    rcases hz' with hz' | hz'
    · rw [hz', h.postp] at he
      exact Or.inl ⟨p, hp, Multiset.mem_of_le (Multiset.sub_le_self _ _) he⟩
    · rw [hz', h.postq] at he
      rcases Multiset.mem_add.1 he with he | he
      · exact Or.inl ⟨q, hq, he⟩
      · exact Or.inr (by rw [(Multiset.mem_replicate.1 he).2]; exact hq)
  | redeem p q u =>
    have h : IsRedeem p q u t := h
    have hp : p ∈ t.parts := by rw [h.parts]; exact Or.inl rfl
    have hq : q ∈ t.parts := by rw [h.parts]; exact Or.inr rfl
    have hz' : z = p ∨ z = q := by rw [h.parts] at hz; exact hz
    rcases hz' with hz' | hz'
    · rw [hz', h.postp] at he
      rcases Multiset.mem_add.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) he) with he | he
      · exact Or.inl ⟨p, hp, he⟩
      · exact Or.inl ⟨q, hq, by rw [Multiset.mem_singleton.1 he]; exact h.hasq⟩
    · rw [hz', h.postq] at he
      rcases Multiset.mem_add.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) he) with he | he
      · exact Or.inl ⟨q, hq, he⟩
      · exact Or.inr (by rw [Multiset.mem_singleton.1 he]; exact hq)

/-- "The transactions of `GC` are contained." -/
theorem contained : (spec Ag).Contained (localStates Ag) := by
  refine ⟨fun P g hg hparts hsrc => ⟨hg, P, hparts, subset_rfl, fun p hp => ⟨hsrc p hp, ?_⟩⟩,
    fun P i hi => hi.elim⟩
  obtain ⟨κ, hk, -⟩ := hg
  intro e he
  rcases tgt_mem hk hp he with ⟨w, hw, hew⟩ | he
  · exact hsrc w hw e hew
  · exact hparts he

/-! ## Lemma (Conservation of Money) -/

section Sums

theorem sum_one {F : Finset Ag} {f f' : Ag → ℕ} {a : Ag} {δ : ℕ} (ha : a ∈ F)
    (hoth : ∀ x, x ∈ F → x ≠ a → f' x = f x) (h : f' a = f a + δ) :
    ∑ x ∈ F, f' x = ∑ x ∈ F, f x + δ := by
  have e : ∑ x ∈ F.erase a, f' x = ∑ x ∈ F.erase a, f x :=
    Finset.sum_congr rfl (fun x hx => hoth x (Finset.mem_of_mem_erase hx)
      (Finset.ne_of_mem_erase hx))
  rw [← Finset.add_sum_erase F f ha, ← Finset.add_sum_erase F f' ha, h, e]
  exact Nat.add_right_comm _ _ _

theorem sum_two {F : Finset Ag} {f f' : Ag → ℕ} {a b : Ag} (hab : a ≠ b) (ha : a ∈ F)
    (hb : b ∈ F) (hoth : ∀ x, x ∈ F → x ≠ a → x ≠ b → f' x = f x)
    (h : f' a + f' b = f a + f b) : ∑ x ∈ F, f' x = ∑ x ∈ F, f x := by
  have hb' : b ∈ F.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have e : ∑ x ∈ (F.erase a).erase b, f' x = ∑ x ∈ (F.erase a).erase b, f x :=
    Finset.sum_congr rfl (fun x hx => hoth x
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx))
  rw [← Finset.add_sum_erase F f ha, ← Finset.add_sum_erase F f' ha,
    ← Finset.add_sum_erase (F.erase a) f hb', ← Finset.add_sum_erase (F.erase a) f' hb', e,
    ← Nat.add_assoc, ← Nat.add_assoc, h]

end Sums

/-- The number of `p`-coins that a transaction of the name mints. -/
def mintAmt (p : Ag) : Kind Ag → ℕ
  | .mint a k => if a = p then k else 0
  | _ => 0

/-- "Mint adds new `p`-coins at `p`.  Swap, Pay and Redeem move coins between their two
participants without creating or destroying any." -/
theorem total_step {P : Set Ag} {St : Set (Multiset Ag)} {M : Set (MTrans Ag (Multiset Ag))}
    {r : MTrans Ag (Multiset Ag) → MTrans Ag (Multiset Ag) → Prop} {g : VGTrans Ag (Multiset Ag)}
    {c c' : AConfig Ag (Multiset Ag)} {F : Finset Ag} (hF : ∀ x, x ∈ P → x ∈ F) {κ : Kind Ag}
    (hk : IsKind κ g.trans) (hm : VolMachTrans P St M r g c c') (p : Ag) :
    ∑ x ∈ F, count p (c' x).2 = ∑ x ∈ F, count p (c x).2 + mintAmt p κ := by
  have hin : ∀ x, x ∈ g.trans.parts → x ∈ F := fun x hx => hF x (hm.parts hx)
  cases κ with
  | mint a k =>
    have hk : IsMint a k g.trans := hk
    have ha : a ∈ g.trans.parts := by rw [hk.parts]; rfl
    refine sum_one (hin a ha) (fun x _ hx => ?_) ?_
    · have : x ∉ g.trans.parts := by rw [hk.parts]; exact hx
      rw [hm.mach_eq_of_not_part this]
    · rw [hm.post a ha, hk.post, ← hm.pre a ha, Multiset.count_add, Multiset.count_replicate]
      rfl
  | swap a b k u k' v =>
    have hk : IsSwap a b k u k' v g.trans := hk
    have ha : a ∈ g.trans.parts := by rw [hk.parts]; exact Or.inl rfl
    have hb : b ∈ g.trans.parts := by rw [hk.parts]; exact Or.inr rfl
    show _ = _ + 0
    rw [Nat.add_zero]
    refine sum_two hk.ne (hin a ha) (hin b hb) (fun x _ hxa hxb => ?_) ?_
    · have : x ∉ g.trans.parts := by
        rw [hk.parts]; rintro (h | h)
        · exact hxa h
        · exact hxb h
      rw [hm.mach_eq_of_not_part this]
    · have h1 := Multiset.count_le_of_le p hk.hasp
      have h2 := Multiset.count_le_of_le p hk.hasq
      rw [hm.post a ha, hm.post b hb, hk.postp, hk.postq, hm.pre a ha, hm.pre b hb]
      simp only [Multiset.count_sub, Multiset.count_add]
      omega
  | pay a b k =>
    have hk : IsPay a b k g.trans := hk
    have ha : a ∈ g.trans.parts := by rw [hk.parts]; exact Or.inl rfl
    have hb : b ∈ g.trans.parts := by rw [hk.parts]; exact Or.inr rfl
    show _ = _ + 0
    rw [Nat.add_zero]
    refine sum_two hk.ne (hin a ha) (hin b hb) (fun x _ hxa hxb => ?_) ?_
    · have : x ∉ g.trans.parts := by
        rw [hk.parts]; rintro (h | h)
        · exact hxa h
        · exact hxb h
      rw [hm.mach_eq_of_not_part this]
    · have h1 := Multiset.count_le_of_le p hk.has
      rw [hm.post a ha, hm.post b hb, hk.postp, hk.postq, hm.pre a ha, hm.pre b hb]
      simp only [Multiset.count_sub, Multiset.count_add]
      omega
  | redeem a b u =>
    have hk : IsRedeem a b u g.trans := hk
    have ha : a ∈ g.trans.parts := by rw [hk.parts]; exact Or.inl rfl
    have hb : b ∈ g.trans.parts := by rw [hk.parts]; exact Or.inr rfl
    show _ = _ + 0
    rw [Nat.add_zero]
    refine sum_two hk.ne (hin a ha) (hin b hb) (fun x _ hxa hxb => ?_) ?_
    · have : x ∉ g.trans.parts := by
        rw [hk.parts]; rintro (h | h)
        · exact hxa h
        · exact hxb h
      rw [hm.mach_eq_of_not_part this]
    · have h1 := Multiset.count_le_of_le p (Multiset.singleton_le.2 hk.hasp)
      have h2 := Multiset.count_le_of_le p (Multiset.singleton_le.2 hk.hasq)
      rw [hm.post a ha, hm.post b hb, hk.postp, hk.postq, hm.pre a ha, hm.pre b hb]
      simp only [Multiset.count_sub, Multiset.count_add]
      omega

section Conservation
variable [Countable Ag]

/-- The transition `c → c'` of `GC(P)` is a Mint by `p` of `k` coins. -/
def MintStep (P : Set Ag) (p : Ag) (k : ℕ) (c c' : AConfig Ag (Multiset Ag)) : Prop :=
  ∃ g, g ∈ ((spec Ag).restrictTo (localStates Ag) P).vg ∧ IsMint p k g.trans ∧
    VolMachTrans P ((localStates Ag).S P) ((spec Ag).restrictTo (localStates Ag) P).TR rel g c c'

open Classical in
/-- The number of `p`-coins that `p` mints in the transition `c → c'`. -/
noncomputable def mintedAt (P : Set Ag) (p : Ag) (c c' : AConfig Ag (Multiset Ag)) : ℕ :=
  if h : ∃ k, MintStep P p k c c' then Classical.choose h else 0

/-- "The number of `p`-coins `p` has minted in the prefix of `r` ending in" configuration `n`.
Difference: reading.  Decision 84. -/
noncomputable def minted (P : Set Ag) (p : Ag) (u : ℕ → Option (AConfig Ag (Multiset Ag))) :
    ℕ → ℕ
  | 0 => 0
  | n + 1 => minted P p u n +
      match u n, u (n + 1) with
      | some c, some c' => mintedAt P p c c'
      | _, _ => 0

theorem step_total {P : Set Ag} {F : Finset Ag} (hF : ∀ x, x ∈ P → x ∈ F)
    {c c' : AConfig Ag (Multiset Ag)} (hT : (c, c') ∈ ((GCp Ag).sys P).T) (p : Ag) :
    ∑ x ∈ F, count p (c' x).2 = ∑ x ∈ F, count p (c x).2 + mintedAt P p c c' := by
  have hmint : ∀ k, MintStep P p k c c' →
      ∑ x ∈ F, count p (c' x).2 = ∑ x ∈ F, count p (c x).2 + k := by
    rintro k ⟨g, -, hk, hm⟩
    have := total_step hF (κ := .mint p k) hk hm p
    simpa [mintAmt] using this
  by_cases h : ∃ k, MintStep P p k c c'
  · simp only [mintedAt, h, ↓reduceDIte]
    exact hmint _ (Classical.choose_spec h)
  · simp only [mintedAt, h, ↓reduceDIte, Nat.add_zero]
    rcases hT with ⟨z, hvc⟩ | ⟨t, ⟨g, hg, -, hm⟩ | ⟨i, hi, -⟩⟩
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x = z
      · rw [hx]; exact congrArg (count p) hvc.mach.symm
      · exact congrArg (fun s => count p s.2) (hvc.others x hx).symm
    · obtain ⟨κ, hk, -⟩ := hg.1
      rw [total_step hF hk hm p]
      cases κ with
      | mint a k =>
        by_cases hap : a = p
        · exact absurd ⟨k, g, hg, hap ▸ hk, hm⟩ h
        · simp [mintAmt, hap]
      | swap a b k u k' v => rfl
      | pay a b k => rfl
      | redeem a b u => rfl
    · exact hi.1.elim

/-- Lemma (Conservation of Money): "In any safe run `r` of `GC` and any configuration `c ∈ r`, the
number of `p`-coins held by all agents in `c` is the number of `p`-coins `p` has minted in the
prefix of `r` ending in `c`."
Difference: reading.  Decision 84.
Implies: `u` is a safe run of `GC(P)`, with `P` finite, and `c` is its configuration `n`.  The sum
is the number of `p`-coins that the agents of `P` hold in `c`.  `minted P p u n` is the number of
`p`-coins that `p` has minted in the prefix of `u` ending in `c`, by decision 84. -/
theorem conservation {P : Set Ag} (hP : P.Finite) {u : ℕ → Option (AConfig Ag (Multiset Ag))}
    (hrun : ((GCp Ag).sys P).IsRun u) (hsafe : ((GCp Ag).sys P).Safe u) (p : Ag) :
    ∀ n c, u n = some c → ∑ x ∈ hP.toFinset, count p (c x).2 = minted P p u n := by
  intro n
  induction n with
  | zero =>
    intro c hc
    rw [hrun.2] at hc
    have := Option.some.inj hc
    subst this
    show ∑ x ∈ hP.toFinset, count p (0 : Multiset Ag) = 0
    simp
  | succ n ih =>
    intro c' hc'
    rcases Option.eq_none_or_eq_some (u n) with hn | ⟨c, hc⟩
    · rw [hrun.1.closed n hn] at hc'
      cases hc'
    · rw [step_total (fun x hx => hP.mem_toFinset.2 hx) (hsafe n c c' hc hc') p, ih c hc]
      simp only [minted, hc, hc']

end Conservation

/-! ## Corollary: grassroots coins are volitionally grassroots -/

section Grassroots
variable [Countable Ag]

/-- "Mint, Pay and Redeem are guarded by `p` and Swap by both participants, so every
volition-guarded transaction of two or more participants has a nonempty guard, and by Corollary
(Guarded Obliviousness), `GC` is oblivious." -/
theorem oblivious : (GCp Ag).Oblivious :=
  guarded_oblivious vpSpec contained (fun _ hg _ => guard_nonempty hg)

/-- "The swap changes the local states of both `p` and `q` and puts `q`-coins in `p`'s holdings,
which no local state of `GC({p})` carries, and is therefore an interaction between `p` and `q`":
of a swap of `u`-coins of `a` for `v`-coins of `b`, with `u ≠ v` and `v ≠ a`. -/
theorem swap_interaction {Q : Set Ag} {a b u v : Ag} {k k' : ℕ} {g : VGTrans Ag (Multiset Ag)}
    {c c' : AConfig Ag (Multiset Ag)} (hg : g ∈ ((spec Ag).restrictTo (localStates Ag) Q).vg)
    (hk : IsSwap a b k u k' v g.trans)
    (hm : VolMachTrans Q ((localStates Ag).S Q) ((spec Ag).restrictTo (localStates Ag) Q).TR rel
      g c c') (huv : u ≠ v) (hva : v ≠ a) : (GCp Ag).Interaction Q a b (c, c') := by
  have ha : a ∈ g.trans.parts := by rw [hk.parts]; exact Or.inl rfl
  have hb : b ∈ g.trans.parts := by rw [hk.parts]; exact Or.inr rfl
  have hz : count v (lot k u) = 0 := by
    rw [Multiset.count_replicate]; simp only [huv, ↓reduceIte]
  have hz' : count u (lot k' v) = 0 := by
    rw [Multiset.count_replicate]; simp only [huv.symm, ↓reduceIte]
  have h1 : count v (c' a).2 = count v (c a).2 + k' := by
    rw [hm.post a ha, hk.postp, ← hm.pre a ha, Multiset.count_sub, Multiset.count_add,
      Multiset.count_replicate_self, hz, Nat.sub_zero]
  have h2 : count u (c' b).2 = count u (c b).2 + k := by
    rw [hm.post b hb, hk.postq, ← hm.pre b hb, Multiset.count_sub, Multiset.count_add,
      Multiset.count_replicate_self, hz', Nat.sub_zero]
  refine interaction_of vpSpec (Or.inr ⟨g.trans, Or.inl ⟨g, hg, rfl, hm⟩⟩) (hm.parts ha)
    (hm.parts hb) hk.ne ?_ ?_ ?_
  · intro he
    rw [← he] at h1
    have := hk.pos'
    omega
  · intro he
    rw [← he] at h2
    have := hk.pos
    omega
  · intro hs
    have hv : v ∈ (c' a).2 := Multiset.count_pos.1 (by rw [h1]; have := hk.pos'; omega)
    exact hva (hs v hv)

/-- The Mint transaction of one `p`-coin by `p` with the holdings `s`. -/
def mintT (p : Ag) (s : Multiset Ag) : MTrans Ag (Multiset Ag) where
  parts := {p}
  src := fun z => if z = p then s else default
  tgt := fun z => if z = p then s + lot 1 p else default
  finite := Set.finite_singleton p
  nonempty := ⟨p, rfl⟩
  src_out := fun z hz => by
    have h1 : z ≠ p := hz
    simp only [h1, ↓reduceIte]
  tgt_out := fun z hz => by
    have h1 : z ≠ p := hz
    simp only [h1, ↓reduceIte]
  ne := fun he => by
    have := congrFun he p
    simp only [↓reduceIte] at this
    have h := congrArg Multiset.card this
    rw [Multiset.card_add, Multiset.card_replicate] at h
    omega

/-- The Mint of one `p`-coin, guarded by `p`. -/
def mintG (p : Ag) (s : Multiset Ag) : VGTrans Ag (Multiset Ag) := ⟨mintT p s, {p}, subset_rfl⟩

omit [Countable Ag] in
theorem mintG_src (p : Ag) (s : Multiset Ag) : (mintG p s).trans.src p = s := by
  simp [mintG, mintT]

omit [Countable Ag] in
theorem mintG_tgt (p : Ag) (s : Multiset Ag) : (mintG p s).trans.tgt p = s + lot 1 p := by
  simp [mintG, mintT]

/-- "Extend `r̂` by `p` willing and taking a Mint of `p`-coins." -/
theorem mint_extend {Q : Set Ag} {p : Ag} (hp : p ∈ Q)
    {u : ℕ → Option (AConfig Ag (Multiset Ag))} (hrun : ((GCp Ag).sys Q).IsRun u)
    (hsafe : ((GCp Ag).sys Q).Safe u) {n : ℕ} {c : AConfig Ag (Multiset Ag)} (hn : u n = some c)
    (hend : u (n + 1) = none) :
    ∃ u' n' c', ((GCp Ag).sys Q).IsRun u' ∧ ((GCp Ag).sys Q).Safe u' ∧ SeqPrefix u u' ∧
      u' n' = some c' ∧ u' (n' + 1) = none ∧ (c' p).2 = (c p).2 + lot 1 p ∧
      ∀ z, z ≠ p → (c' z).2 = (c z).2 := by
  have hc := vmSys_agentConfig (vpSpec.valid Q) hrun hsafe n c hn
  have hkind : IsMint p 1 (mintG p (c p).2).trans :=
    ⟨le_rfl, rfl, by rw [mintG_src, mintG_tgt]⟩
  have hg : mintG p (c p).2 ∈ ((spec Ag).restrictTo (localStates Ag) Q).vg := by
    refine contained.1 Q _ ⟨.mint p 1, hkind, rfl⟩ ?_ ?_
    · intro z hz
      rw [show z = p from hz]; exact hp
    · intro z hz
      rw [show z = p from hz, mintG_src]; exact hc.mach p hp
  have hen : (mintG p (c p).2).MachineEnabled c := fun z hz => by
    rw [show z = p from hz, mintG_src]
  obtain ⟨u', n', c₂, c₃, hrun', hsafe', hpre', -, h2, h3, hmach, hvm⟩ :=
    will_and_take vpSpec hg hrun hsafe hn hend hen
  refine ⟨u', n' + 1, c₃, hrun', hsafe', hpre', h2, h3, ?_, ?_⟩
  · have hpp : p ∈ (mintG p (c p).2).trans.parts := rfl
    rw [hvm.post p hpp, mintG_tgt]
  · intro z hz
    rw [← hvm.mach_eq_of_not_part (show z ∉ (mintG p (c p).2).trans.parts from hz)]
    exact congrFun hmach z

/-- The Swap transaction of `p` and `q` with the holdings `sp` and `sq`, of the lot `x` of `p` for
the lot `y` of `q`. -/
def swapT (p q : Ag) (sp sq x y : Multiset Ag) (hne : sp + y - x ≠ sp) :
    MTrans Ag (Multiset Ag) where
  parts := {p, q}
  src := fun z => if z = p then sp else if z = q then sq else default
  tgt := fun z => if z = p then sp + y - x else if z = q then sq + x - y else default
  finite := Set.toFinite _
  nonempty := ⟨p, Or.inl rfl⟩
  src_out := fun z hz => by
    have h1 : z ≠ p := fun e => hz (Or.inl e)
    have h2 : z ≠ q := fun e => hz (Or.inr e)
    simp only [h1, h2, ↓reduceIte]
  tgt_out := fun z hz => by
    have h1 : z ≠ p := fun e => hz (Or.inl e)
    have h2 : z ≠ q := fun e => hz (Or.inr e)
    simp only [h1, h2, ↓reduceIte]
  ne := fun he => hne (by
    have := congrFun he p
    simp only [↓reduceIte] at this
    exact this.symm)

/-- "Extend `r̂` by `p` willing and taking a Mint of `p`-coins, `q` willing and taking a Mint of
`q`-coins, and `p` and `q` both willing a Swap of those lots and taking it …  Thus `GC` is
oblivious and interactive, hence grassroots." -/
theorem interactive : (GCp Ag).IsInteractive := by
  apply Protocol.interactive_of_extend
  intro Q P P' _ hP hP' hPn hP'n hd u n c hrun hsafe hn hend _
  obtain ⟨p, hp⟩ := hPn
  obtain ⟨q, hq⟩ := hP'n
  have hpq : p ≠ q := fun he => Set.disjoint_left.1 hd hp (he ▸ hq)
  obtain ⟨u₁, n₁, c₁, hrun₁, hsafe₁, hpre₁, hn₁, hend₁, hp₁, -⟩ :=
    mint_extend (hP hp) hrun hsafe hn hend
  obtain ⟨u₂, n₂, c₂, hrun₂, hsafe₂, hpre₂, hn₂, hend₂, hq₂, ho₂⟩ :=
    mint_extend (hP' hq) hrun₁ hsafe₁ hn₁ hend₁
  have hc₂ := vmSys_agentConfig (vpSpec.valid Q) hrun₂ hsafe₂ n₂ c₂ hn₂
  have hx : lot 1 p ≤ (c₂ p).2 := by
    rw [ho₂ p hpq, hp₁]
    exact Multiset.le_iff_count.2 (fun a => by rw [Multiset.count_add]; omega)
  have hy : lot 1 q ≤ (c₂ q).2 := by
    rw [hq₂]
    exact Multiset.le_iff_count.2 (fun a => by rw [Multiset.count_add]; omega)
  have hzq : count q (lot 1 p) = 0 := by
    rw [Multiset.count_replicate]; simp only [hpq, ↓reduceIte]
  have hne : (c₂ p).2 + lot 1 q - lot 1 p ≠ (c₂ p).2 := by
    intro he
    have := congrArg (count q) he
    rw [Multiset.count_sub, Multiset.count_add, Multiset.count_replicate_self, hzq] at this
    omega
  obtain ⟨t, ht⟩ : ∃ t, t = swapT p q (c₂ p).2 (c₂ q).2 (lot 1 p) (lot 1 q) hne := ⟨_, rfl⟩
  have hparts : t.parts = {p, q} := by rw [ht]; rfl
  have hsp : t.src p = (c₂ p).2 := by rw [ht]; simp [swapT]
  have hsq : t.src q = (c₂ q).2 := by rw [ht]; simp [swapT, hpq.symm]
  have htp : t.tgt p = (c₂ p).2 + lot 1 q - lot 1 p := by rw [ht]; simp [swapT]
  have htq : t.tgt q = (c₂ q).2 + lot 1 p - lot 1 q := by rw [ht]; simp [swapT, hpq.symm]
  have hk : IsSwap p q 1 p 1 q t :=
    ⟨hpq, hparts, le_rfl, le_rfl, by rw [hsp]; exact hx, by rw [hsq]; exact hy,
      by rw [htp, hsp], by rw [htq, hsq]⟩
  have hg : (⟨t, {p, q}, by rw [hparts]⟩ : VGTrans Ag (Multiset Ag)) ∈
      ((spec Ag).restrictTo (localStates Ag) Q).vg := by
    refine contained.1 Q _ ⟨.swap p q 1 p 1 q, hk, rfl⟩ ?_ ?_
    · intro z hz
      rcases (show z = p ∨ z = q from by
        have hz' : z ∈ t.parts := hz
        rw [hparts] at hz'
        exact hz') with h | h
      · rw [h]; exact hP hp
      · rw [h]; exact hP' hq
    · intro z hz
      rcases (show z = p ∨ z = q from by
        have hz' : z ∈ t.parts := hz
        rw [hparts] at hz'
        exact hz') with h | h
      · rw [h]
        show t.src p ∈ _
        rw [hsp]; exact hc₂.mach p (hP hp)
      · rw [h]
        show t.src q ∈ _
        rw [hsq]; exact hc₂.mach q (hP' hq)
  have hen : (⟨t, {p, q}, by rw [hparts]⟩ : VGTrans Ag (Multiset Ag)).MachineEnabled c₂ := by
    intro z hz
    rcases (show z = p ∨ z = q from by
        have hz' : z ∈ t.parts := hz
        rw [hparts] at hz'
        exact hz') with h | h
    · rw [h]; exact hsp.symm
    · rw [h]; exact hsq.symm
  obtain ⟨u₃, n₃, c₃, c₄, hrun₃, hsafe₃, hpre₃, h1, h2, h3, -, hvm⟩ :=
    will_and_take vpSpec hg hrun₂ hsafe₂ hn₂ hend₂ hen
  exact ⟨u₃, hrun₃, hsafe₃, ⟨n₃ + 2, fun m hm => hrun₃.1.closed.of_le h3 hm⟩,
    seqPrefix_trans (seqPrefix_trans hpre₁ hpre₂) hpre₃, n₃, c₃, c₄, h1, h2, p, hp, q, hq,
    swap_interaction hg hk hvm hpq hpq.symm⟩

/-- "Every `q`-coin originates in a Mint by `q`, and every other transaction moves coins between
its participants; so the first transaction that puts a `q`-coin at an agent `x ∈ P` moves it from
an agent of `P'` … itself an interaction": with no interaction between `P` and `P'` in a run of
`GC(P ∪ P')`, each agent of `P` holds coins of `P` and each agent of `P'` coins of `P'`. -/
theorem sides {P P' : Set Ag} (hd : Disjoint P P')
    {u : ℕ → Option (AConfig Ag (Multiset Ag))} (hrun : ((GCp Ag).sys (P ∪ P')).IsRun u)
    (hsafe : ((GCp Ag).sys (P ∪ P')).Safe u) (n : ℕ)
    (hno : ∀ m, m < n → ¬ (GCp Ag).InteractsAt (P ∪ P') P P' u m) :
    ∀ k, k ≤ n → ∀ c, u k = some c →
      (∀ x, x ∈ P → ∀ e, e ∈ (c x).2 → e ∈ P) ∧ (∀ y, y ∈ P' → ∀ e, e ∈ (c y).2 → e ∈ P') := by
  intro k
  induction k with
  | zero =>
    intro _ c hc
    rw [hrun.2] at hc
    have := Option.some.inj hc
    subst this
    exact ⟨fun _ _ e he => absurd he (Multiset.notMem_zero e),
      fun _ _ e he => absurd he (Multiset.notMem_zero e)⟩
  | succ k ih =>
    intro hk c' hc'
    rcases Option.eq_none_or_eq_some (u k) with hn | ⟨c, hc⟩
    · rw [hrun.1.closed k hn] at hc'
      cases hc'
    · have ih := ih (by omega) c hc
      rcases hsafe k c c' hc hc' with ⟨z, hvc⟩ | ⟨t, ⟨g, hg, -, hm⟩ | ⟨i, hi, -⟩⟩
      · have hmach : ∀ w, (c w).2 = (c' w).2 := by
          intro w
          by_cases hw : w = z
          · rw [hw]; exact hvc.mach
          · exact congrArg Prod.snd (hvc.others w hw)
        exact ⟨fun x hx e he => ih.1 x hx e (by rw [hmach x]; exact he),
          fun y hy e he => ih.2 y hy e (by rw [hmach y]; exact he)⟩
      · obtain ⟨κ, hk', -⟩ := hg.1
        have hQ : ∀ z, z ∈ g.trans.parts → z ∈ P ∨ z ∈ P' := fun z hz => hm.parts hz
        -- no transaction between an agent of `P` and an agent of `P'`
        have hcross : ∀ a, a ∈ P → ∀ b, b ∈ P' → a ∈ g.trans.parts → b ∈ g.trans.parts →
            False := by
          intro a ha b hb hap hbp
          have hab : a ≠ b := fun he => Set.disjoint_left.1 hd ha (he ▸ hb)
          cases κ with
          | mint z k0 =>
            have hk' : IsMint z k0 g.trans := hk'
            rw [hk'.parts] at hap hbp
            exact hab ((show a = z from hap).trans (show b = z from hbp).symm)
          | swap p0 q0 k0 u0 k1 v0 =>
            have hk' : IsSwap p0 q0 k0 u0 k1 v0 g.trans := hk'
            have hp0 : p0 ∈ g.trans.parts := by rw [hk'.parts]; exact Or.inl rfl
            have hq0 : q0 ∈ g.trans.parts := by rw [hk'.parts]; exact Or.inr rfl
            have hu : u0 ∈ (c p0).2 := by
              rw [hm.pre p0 hp0]
              exact Multiset.mem_of_le hk'.hasp
                (Multiset.mem_replicate.2 ⟨by have := hk'.pos; omega, rfl⟩)
            have hv : v0 ∈ (c q0).2 := by
              rw [hm.pre q0 hq0]
              exact Multiset.mem_of_le hk'.hasq
                (Multiset.mem_replicate.2 ⟨by have := hk'.pos'; omega, rfl⟩)
            rw [hk'.parts] at hap hbp
            rcases (show a = p0 ∨ a = q0 from hap) with h1 | h1
            · rcases (show b = p0 ∨ b = q0 from hbp) with h2 | h2
              · exact hab (h1.trans h2.symm)
              · have hp0P : p0 ∈ P := h1 ▸ ha
                have hq0P : q0 ∈ P' := h2 ▸ hb
                have hu' : u0 ∈ P := ih.1 p0 hp0P u0 hu
                have hv' : v0 ∈ P' := ih.2 q0 hq0P v0 hv
                exact hno k (by omega) ⟨c, c', hc, hc', p0, hp0P, q0, hq0P,
                  swap_interaction hg hk' hm
                    (fun he => Set.disjoint_left.1 hd hu' (he ▸ hv'))
                    (fun he => Set.disjoint_left.1 hd hp0P (he ▸ hv'))⟩
            · rcases (show b = p0 ∨ b = q0 from hbp) with h2 | h2
              · have hq0P : q0 ∈ P := h1 ▸ ha
                have hp0P : p0 ∈ P' := h2 ▸ hb
                have hu' : u0 ∈ P' := ih.2 p0 hp0P u0 hu
                have hv' : v0 ∈ P := ih.1 q0 hq0P v0 hv
                exact hno k (by omega) ⟨c, c', hc, hc', q0, hq0P, p0, hp0P,
                  swap_interaction hg hk'.symm hm
                    (fun he => Set.disjoint_left.1 hd hv' (he ▸ hu'))
                    (fun he => Set.disjoint_left.1 hd hq0P (he ▸ hu'))⟩
              · exact hab (h1.trans h2.symm)
          | pay p0 q0 k0 =>
            have hk' : IsPay p0 q0 k0 g.trans := hk'
            have hp0 : p0 ∈ g.trans.parts := by rw [hk'.parts]; exact Or.inl rfl
            have hh : q0 ∈ (c p0).2 := by
              rw [hm.pre p0 hp0]
              exact Multiset.mem_of_le hk'.has
                (Multiset.mem_replicate.2 ⟨by have := hk'.pos; omega, rfl⟩)
            rw [hk'.parts] at hap hbp
            rcases (show a = p0 ∨ a = q0 from hap) with h1 | h1
            · rcases (show b = p0 ∨ b = q0 from hbp) with h2 | h2
              · exact hab (h1.trans h2.symm)
              · exact Set.disjoint_left.1 hd (ih.1 p0 (h1 ▸ ha) q0 hh) (h2 ▸ hb)
            · rcases (show b = p0 ∨ b = q0 from hbp) with h2 | h2
              · exact Set.disjoint_left.1 hd (h1 ▸ ha) (ih.2 p0 (h2 ▸ hb) q0 hh)
              · exact hab (h1.trans h2.symm)
          | redeem p0 q0 u0 =>
            have hk' : IsRedeem p0 q0 u0 g.trans := hk'
            have hp0 : p0 ∈ g.trans.parts := by rw [hk'.parts]; exact Or.inl rfl
            have hh : q0 ∈ (c p0).2 := by
              rw [hm.pre p0 hp0]
              exact hk'.hasp
            rw [hk'.parts] at hap hbp
            rcases (show a = p0 ∨ a = q0 from hap) with h1 | h1
            · rcases (show b = p0 ∨ b = q0 from hbp) with h2 | h2
              · exact hab (h1.trans h2.symm)
              · exact Set.disjoint_left.1 hd (ih.1 p0 (h1 ▸ ha) q0 hh) (h2 ▸ hb)
            · rcases (show b = p0 ∨ b = q0 from hbp) with h2 | h2
              · exact Set.disjoint_left.1 hd (h1 ▸ ha) (ih.2 p0 (h2 ▸ hb) q0 hh)
              · exact hab (h1.trans h2.symm)
        have hside : (∀ z, z ∈ g.trans.parts → z ∈ P) ∨ (∀ z, z ∈ g.trans.parts → z ∈ P') := by
          by_cases h : ∃ b, b ∈ g.trans.parts ∧ b ∈ P'
          · obtain ⟨b, hb, hb'⟩ := h
            right
            intro z hz
            rcases hQ z hz with h | h
            · exact (hcross z h b hb' hz hb).elim
            · exact h
          · left
            intro z hz
            rcases hQ z hz with h' | h'
            · exact h'
            · exact absurd ⟨z, hz, h'⟩ h
        refine ⟨fun x hx e he => ?_, fun y hy e he => ?_⟩
        · by_cases hxp : x ∈ g.trans.parts
          · have hall : ∀ z, z ∈ g.trans.parts → z ∈ P := by
              rcases hside with h | h
              · exact h
              · exact absurd (h x hxp) (fun hx' => Set.disjoint_left.1 hd hx hx')
            rw [hm.post x hxp] at he
            rcases tgt_mem hk' hxp he with ⟨w, hw, hew⟩ | he
            · rw [← hm.pre w hw] at hew
              exact ih.1 w (hall w hw) e hew
            · exact hall e he
          · rw [← hm.mach_eq_of_not_part hxp] at he
            exact ih.1 x hx e he
        · by_cases hyp : y ∈ g.trans.parts
          · have hall : ∀ z, z ∈ g.trans.parts → z ∈ P' := by
              rcases hside with h | h
              · exact absurd hy (fun hy' => Set.disjoint_left.1 hd (h y hyp) hy')
              · exact h
            rw [hm.post y hyp] at he
            rcases tgt_mem hk' hyp he with ⟨w, hw, hew⟩ | he
            · rw [← hm.pre w hw] at hew
              exact ih.2 w (hall w hw) e hew
            · exact hall e he
          · rw [← hm.mach_eq_of_not_part hyp] at he
            exact ih.2 y hy e he
      · exact hi.1.elim

/-- "Mint changes the state of one agent, so in `GC` the first interaction is a Swap, Pay or
Redeem between an agent of `P` and one of `P'`.  A Pay or Redeem in which `p ∈ P` acts towards
`q ∈ P'` requires `p` to hold a `q`-coin …  So the first interaction is neither a Pay nor a
Redeem.  It is therefore a Swap, guarded by both its participants, one in `P` and one in `P'`." -/
theorem firstInteractionsWilled : FirstInteractionsWilled (vpSpec (Ag := Ag)) := by
  intro P P' _ _ _ _ hd u hrun hsafe n hfirst s s' hs hs'
  obtain ⟨⟨s0, s0', h0, h0', x, hx, y, hy, hI⟩, hbefore⟩ := hfirst
  rw [hs] at h0
  rw [hs'] at h0'
  have e0 := Option.some.inj h0
  have e0' := Option.some.inj h0'
  subst e0 e0'
  rcases interaction_vmt vpSpec hI with ⟨g, hg, hm, hxg, hyg⟩ | ⟨i, hi⟩
  · have hinv := sides hd hrun hsafe n hbefore n le_rfl s hs
    have hxy : x ≠ y := hI.2.2.2.1
    obtain ⟨κ, hk, hgd⟩ := hg.1
    cases κ with
    | mint z k =>
      have hk : IsMint z k g.trans := hk
      rw [hk.parts] at hxg hyg
      exact absurd ((show x = z from hxg).trans (show y = z from hyg).symm) hxy
    | swap a b k u0 k' v =>
      have hk : IsSwap a b k u0 k' v g.trans := hk
      refine ⟨g, hg, hm, ⟨x, ?_, hx⟩, ⟨y, ?_, hy⟩⟩
      · rw [hgd]
        show x ∈ ({a, b} : Set Ag)
        rw [← hk.parts]; exact hxg
      · rw [hgd]
        show y ∈ ({a, b} : Set Ag)
        rw [← hk.parts]; exact hyg
    | pay a b k =>
      exfalso
      have hk : IsPay a b k g.trans := hk
      have ha : a ∈ g.trans.parts := by rw [hk.parts]; exact Or.inl rfl
      have hh : b ∈ (s a).2 := by
        rw [hm.pre a ha]
        exact Multiset.mem_of_le hk.has (Multiset.mem_replicate.2 ⟨by have := hk.pos; omega, rfl⟩)
      rw [hk.parts] at hxg hyg
      rcases (show x = a ∨ x = b from hxg) with h1 | h1
      · rcases (show y = a ∨ y = b from hyg) with h2 | h2
        · exact hxy (h1.trans h2.symm)
        · exact Set.disjoint_left.1 hd (hinv.1 a (h1 ▸ hx) b hh) (h2 ▸ hy)
      · rcases (show y = a ∨ y = b from hyg) with h2 | h2
        · exact Set.disjoint_left.1 hd (h1 ▸ hx) (hinv.2 a (h2 ▸ hy) b hh)
        · exact hxy (h1.trans h2.symm)
    | redeem a b u0 =>
      exfalso
      have hk : IsRedeem a b u0 g.trans := hk
      have ha : a ∈ g.trans.parts := by rw [hk.parts]; exact Or.inl rfl
      have hh : b ∈ (s a).2 := by
        rw [hm.pre a ha]
        exact hk.hasp
      rw [hk.parts] at hxg hyg
      rcases (show x = a ∨ x = b from hxg) with h1 | h1
      · rcases (show y = a ∨ y = b from hyg) with h2 | h2
        · exact hxy (h1.trans h2.symm)
        · exact Set.disjoint_left.1 hd (hinv.1 a (h1 ▸ hx) b hh) (h2 ▸ hy)
      · rcases (show y = a ∨ y = b from hyg) with h2 | h2
        · exact Set.disjoint_left.1 hd (h1 ▸ hx) (hinv.2 a (h2 ▸ hy) b hh)
        · exact hxy (h1.trans h2.symm)
  · exact hi.elim

/-- Corollary: "Grassroots coins are volitionally grassroots."
Difference: reading.  Decision 78.
Implies: `vpSpec` is what Definition (Volitional Transactions-Based Protocol) assumes, of
grassroots coins, and `VolitionallyGrassroots vpSpec` is Definition (Volitionally Grassroots) of
the protocol `GC`.  The agents are countably many, by decision 78. -/
theorem volitionallyGrassroots : VolitionallyGrassroots (vpSpec (Ag := Ag)) :=
  volitionallyGrassroots_of_grassroots _ ⟨oblivious, interactive⟩ firstInteractionsWilled

end Grassroots

end Grassroots.VMAT.GC
