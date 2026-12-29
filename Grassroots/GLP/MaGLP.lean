/-
GLP, Section Multiagent GLP: Definition (Multiagent GLP), with the person and the network as unit
goals, Proposition (maGLP SO Preservation) and Proposition (maGLP Computation is Deduction).
Source: EShapiro2/GLP-ICLP-2026, commit 23f5421, sections/maglp.tex and appendix-proofs.tex.
-/
import Grassroots.GLP.Deduction

namespace Grassroots.GLP

/-- Whose goal or assignment it is: of an agent, of the person of an agent, or of the network. -/
inductive Owner where
  | agent (p : Nat)
  | person (p : Nat)
  | network
  deriving DecidableEq

/-- "local states being asynchronous resolvents `(G_p, σ_p)`", for all agents in one list, each
goal and each assignment with its owner.  `past` has each assignment of the run; no transition
reads it but for renaming apart.
Difference: representation.  Decision 131. -/
structure MConf where
  goals : List (Owner × Term)
  sub : List (Owner × (Nat × Term))
  past : Asg

/-- The resolvent of the lifted system: "the union of all agents' local resolvents". -/
def MConf.lift (m : MConf) : Config := ⟨m.goals.map Prod.snd, m.past⟩

/-- The program of an owner: `M` for an agent, and for a person and the network any clause of `E`,
whichever the person or the network takes. -/
def ProgOf (M E : List Clause) : Owner → List Clause → Prop
  | .agent _, P => P = M
  | _, P => ∃ C ∈ E, P = [C]

/-- `G_q{X? := T}`. -/
def deliver (q : Owner) (x : Nat) (T : Term) (G : List (Owner × Term)) : List (Owner × Term) :=
  G.map fun g => if g.1 = q then (g.1, g.2.bind (Asg.onR [(x, T)])) else g

/-- The transactions of maGLP.  Reduce is of an agent, of a person and of the network: Input is a
Reduce of the goal of the person, and Cold-call a Reduce of the goal of the network, each with a
Communicate before it and after it.  Communicate removes the assignment from `σ_p`.
Difference: reading.  Decision 131. -/
inductive MStep (M E : List Clause) : MConf → MConf → Prop where
  | reduce (o : Owner) (P : List Clause) (G₁ G₂ : List (Owner × Term)) (A : Term) (B : List Term)
      (σ : List (Owner × (Nat × Term))) (past new : Asg) : ProgOf M E o P →
      Reduce P ⟨G₁.map Prod.snd ++ A :: G₂.map Prod.snd, past⟩
        ⟨G₁.map Prod.snd ++ (B ++ G₂.map Prod.snd), past ++ new⟩ →
      MStep M E ⟨G₁ ++ (o, A) :: G₂, σ, past⟩
        ⟨G₁ ++ (B.map (Prod.mk o) ++ G₂), σ ++ new.map (Prod.mk o), past ++ new⟩
  | communicate (p q : Owner) (G : List (Owner × Term)) (σ₁ σ₂ : List (Owner × (Nat × Term)))
      (past : Asg) (x : Nat) (T : Term) : (∃ t, (q, t) ∈ G ∧ t.occ (.r x) ≠ 0) →
      MStep M E ⟨G, σ₁ ++ (p, (x, T)) :: σ₂, past⟩ ⟨deliver q x T G, σ₁ ++ σ₂, past⟩

inductive MReach (M E : List Clause) (m₀ : MConf) : MConf → Prop where
  | init : MReach M E m₀ m₀
  | step {m m'} : MReach M E m₀ m → MStep M E m m' → MReach M E m₀ m'

/-- The initial configuration, of the goals of the agents, the persons and the network. -/
def MConf.start (G : List (Owner × Term)) : MConf := ⟨G, [], []⟩

theorem occs_mem_pos {v : Var} {t : Term} : ∀ {B : List Term}, t ∈ B → t.occ v ≤ occs v B
  | t' :: B, h => by
    simp only [occs]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := occs_mem_pos (v := v) h; omega

theorem bind_onR_id {x : Nat} {T : Term} (t : Term) (h : t.occ (.r x) = 0) :
    t.bind (Asg.onR [(x, T)]) = t := by
  induction t with
  | var v =>
    cases v with
    | w _ => rfl
    | r m =>
      have : x ≠ m := by intro e; subst e; simp [Term.occ] at h
      simp [Term.bind, Asg.onR, look, this]
  | nil => rfl
  | fn f a ih => simp only [Term.bind]; rw [ih h]
  | pair t u i₁ i₂ =>
    simp only [Term.occ] at h
    simp only [Term.bind]; rw [i₁ (by omega), i₂ (by omega)]

/-- If the reader occurs once, and in a goal of `q`, its value reaches all the goals or the goals of
`q` with one result. -/
theorem deliver_eq {q : Owner} {x : Nat} {T : Term} : ∀ {G : List (Owner × Term)},
    occs (.r x) (G.map Prod.snd) ≤ 1 → (∃ t, (q, t) ∈ G ∧ t.occ (.r x) ≠ 0) →
    (deliver q x T G).map Prod.snd = (G.map Prod.snd).map (Term.bind (Asg.onR [(x, T)])) := by
  have idle : ∀ {t : Term}, t.occ (.r x) = 0 → t.bind (Asg.onR [(x, T)]) = t :=
    fun {t} h => bind_onR_id t h
  intro G
  induction G with
  | nil => intro _ _; rfl
  | cons g G ih =>
    obtain ⟨o, t⟩ := g
    intro h1 ⟨u, hu, ho⟩
    simp only [List.map_cons, occs] at h1
    simp only [deliver, List.map_cons]
    have none : occs (.r x) (G.map Prod.snd) = 0 →
        (G.map fun g => if g.1 = q then (g.1, g.2.bind (Asg.onR [(x, T)])) else g).map Prod.snd =
          (G.map Prod.snd).map (Term.bind (Asg.onR [(x, T)])) := by
      intro h0
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun g hg => ?_
      have := idle (occs_mem (List.mem_map.2 ⟨g, hg, rfl⟩) h0)
      simp only [Function.comp]; split <;> simp [this]
    rcases List.mem_cons.1 hu with e | hu
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [none (by omega)]; simp
    · have : (.r x : Var) = .r x := rfl
      have hp := occs_mem_pos (v := .r x) (List.mem_map.2 ⟨_, hu, rfl⟩ : u ∈ G.map Prod.snd)
      have := ih (by omega) ⟨u, hu, ho⟩
      simp only [deliver] at this
      rw [this]
      have := idle (t := t) (by omega)
      split <;> simp [this]
theorem ProgOf.mem {M E : List Clause} {o : Owner} {P : List Clause} (h : ProgOf M E o P) :
    ∀ C ∈ P, C ∈ M ++ E := by
  intro C hC
  cases o with
  | agent _ => cases h; exact List.mem_append_left _ hC
  | _ => obtain ⟨D, hD, rfl⟩ := h; simp at hC; subst hC; exact List.mem_append_right _ hD

/-- Each transaction of maGLP is a transition of cGLP of the union of the resolvents, and the
assignments in the `σ_p` are those yet to be communicated. -/
theorem MStep.lift {M E : List Clause} (hP : ∀ C ∈ M ++ E, C.SO) {m m' : MConf}
    (s : MStep M E m m') (i : InvL m.lift (m.sub.map Prod.snd)) :
    ((∃ o P, ProgOf M E o P ∧ Reduce P m.lift m'.lift) ∨ Communicate m.lift m'.lift) ∧
      InvL m'.lift (m'.sub.map Prod.snd) := by
  have snd : ∀ {α : Type} (o : Owner) (l : List α), (l.map (Prod.mk o)).map Prod.snd = l := by
    intro α o l; rw [List.map_map]; exact List.map_id l
  cases s with
  | reduce o P G₁ G₂ A B σ past new hO s =>
    have e : MConf.lift ⟨G₁ ++ (o, A) :: G₂, σ, past⟩ =
      ⟨G₁.map Prod.snd ++ A :: G₂.map Prod.snd, past⟩ := by simp [MConf.lift]
    have e' : MConf.lift ⟨G₁ ++ (B.map (Prod.mk o) ++ G₂), σ ++ new.map (Prod.mk o), past ++ new⟩ =
      ⟨G₁.map Prod.snd ++ (B ++ G₂.map Prod.snd), past ++ new⟩ := by
        simp only [MConf.lift, List.map_append, snd]
    rw [e] at i ⊢; rw [e']
    refine ⟨.inl ⟨o, P, hO, s⟩, ?_⟩
    obtain ⟨new', h, i'⟩ := i.reduce (fun C hC => hP C (hO.mem C hC)) s
    simp only at h
    have h := List.append_cancel_left h
    subst h
    rw [List.map_append, snd]; exact i'
  | communicate p q G σ₁ σ₂ past x T h =>
    simp only [MConf.lift, List.map_append, List.map_cons] at i ⊢
    have h1 : occs (.r x) (G.map Prod.snd) ≤ 1 := by
      obtain ⟨⟨_, _, _, h1, _, _⟩, _, _⟩ := i
      have := h1 (.r x); simp only at this; omega
    rw [deliver_eq h1 h]
    have hx : occs (.r x) (G.map Prod.snd) ≠ 0 := by
      obtain ⟨t, ht, ho⟩ := h
      have := occs_mem_pos (v := .r x) (List.mem_map.2 ⟨_, ht, rfl⟩ : t ∈ G.map Prod.snd)
      omega
    refine ⟨.inr (.mk _ _ x T ?_ hx), i.communicate_at hx⟩
    · obtain ⟨⟨_, hp, _⟩, _, _⟩ := i
      exact (hp _).2 (.inl (by simp))

theorem MReach.inv {M E : List Clause} (hP : ∀ C ∈ M ++ E, C.SO) {G : List (Owner × Term)}
    (h₀ : GoalSO (G.map Prod.snd)) {m : MConf} (r : MReach M E (.start G) m) :
    InvL m.lift (m.sub.map Prod.snd) := by
  induction r with
  | init =>
    exact ⟨⟨[], by simp [MConf.lift, MConf.start], by simp [MConf.lift, MConf.start],
      fun v => by simpa [occA, MConf.lift, MConf.start] using h₀ v, by simp,
      by simp [doms, MConf.lift, MConf.start]⟩,
      by simp [doms, MConf.lift, MConf.start], by simp [MConf.lift, MConf.start]⟩
  | step _ s ih => exact (s.lift hP ih).2

/-- Proposition (maGLP SO Preservation): "If the initial goals of all agents satisfy SO, then every
goal in every agent's resolvent throughout a proper run satisfies SO."  Here: each variable occurs at
most once in the goals and the assignments of all agents, persons and the network, taken together.
The invariant is of all of them: that of one agent does not follow from the state of that agent.
The premise is of the initial goals taken together, as their variables are of different agents.
Difference: widening.  Decision 131. -/
theorem maglp_so_preservation {M E : List Clause} (hP : ∀ C ∈ M ++ E, C.SO)
    {G : List (Owner × Term)} (h₀ : GoalSO (G.map Prod.snd)) {m : MConf}
    (r : MReach M E (.start G) m) :
    ∀ v, occs v (m.goals.map Prod.snd) + occA v (m.sub.map Prod.snd) ≤ 1 := by
  obtain ⟨⟨_, _, _, h, _, _⟩, _, _⟩ := r.inv hP h₀
  exact h

theorem Communicate.inst {c c' : Config} (s : Communicate c c') {θ : Nat → Term} (hθ : Solves θ c'.sub) :
    c'.sub = c.sub ∧ c'.goals.map (Term.inst θ) = c.goals.map (Term.inst θ) := by
  obtain ⟨G, σ, n, T, hT, hn⟩ := s
  refine ⟨rfl, ?_⟩
  rw [List.map_map]
  refine List.map_congr_left fun u _ => ?_
  exact inst_bind (s := [(n, T)]) (by intro p hp; simp at hp; subst hp; exact hθ _ hT) u

/-- Proposition (maGLP Computation is Deduction): "Every finite proper acyclic maGLP run `r` over `P`
and `M` is simulated by a proper cGLP run of `L_r` whose outcome is a logical consequence of
`M'_r/?`."  `E` has the clauses of the persons and of the network.  The run need not be acyclic; its
assignments have a solution if they are acyclic (`solution_of_acyclic`).
Difference: widening.  Decision 131. -/
theorem maglp_deduction {M E : List Clause} (hP : ∀ C ∈ M ++ E, C.SO) {G : List (Owner × Term)}
    (h₀ : GoalSO (G.map Prod.snd)) {m : MConf} (r : MReach M E (.start G) m) {θ : Nat → Term}
    (hθ : Solves θ m.past) :
    ∀ g ∈ G, Proves (M ++ E) (m.goals.map fun g => g.2.inst θ) (g.2.inst θ) := by
  have key : ∀ t ∈ G.map Prod.snd,
      Proves (M ++ E) (m.lift.goals.map (Term.inst θ)) (t.inst θ) := by
    induction r with
    | init => intro t ht; exact .hyp (List.mem_map.2 ⟨t, ht, rfl⟩)
    | step r s ih =>
      intro t ht
      rcases (s.lift hP (r.inv hP h₀)).1 with ⟨o, P, hO, s'⟩ | s'
      · refine (ih (fun p hp => hθ p (Reach.sub_mono s' p hp)) t ht).trans fun u hu => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
        exact (s'.proves (fun C hC => hP C (hO.mem C hC)) hθ w hw).mono hO.mem
      · obtain ⟨hs, hg⟩ := s'.inst (θ := θ) hθ
        rw [hg]; refine ih ?_ t ht
        have h : Solves θ (MConf.lift _).sub := hθ
        rw [hs] at h; exact h
  intro g hg
  have := key g.2 (List.mem_map.2 ⟨g, hg, rfl⟩)
  simpa only [MConf.lift, List.map_map, Function.comp_def] using this

end Grassroots.GLP
