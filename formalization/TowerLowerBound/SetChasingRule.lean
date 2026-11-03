module

public import TowerLowerBound.SetChasingTraces

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Causal set-chasing rules and ordinary finite response histories.
The total `step` has arbitrary behavior outside legal replies; `respond` exposes
the proof-carrying API, and every history theorem assumes `Valid`. -/

namespace GeneralizedKServer.TowerLowerBound

structure SetChasingRule (g : OuterGeometry) (m : ℕ) where
  State : Type
  initial : State
  pos : State → ℕ
  ask : State → Finset ℕ
  step : State → ℕ → State
  m_pos : 0 < m
  initial_pos : pos initial = 0
  pos_mem : ∀ s, pos s ∈ g.Y
  ask_card : ∀ s, (ask s).card = m
  ask_mem : ∀ s, ask s ⊆ g.Y
  avoids : ∀ s, pos s ∉ ask s
  step_pos : ∀ s p, p ∈ ask s → pos (step s p) = p

def SetChasingRule.respond {g m} (G : SetChasingRule g m) (s : G.State)
    (p : {p // p ∈ G.ask s}) : G.State := G.step s p.val

theorem SetChasingRule.ask_nonempty {g m} (G : SetChasingRule g m) (s : G.State) :
    (G.ask s).Nonempty := by
  apply Finset.card_pos.mp
  rw [G.ask_card]
  exact G.m_pos

def SetChasingRule.run {g m} (G : SetChasingRule g m) (s : G.State) : List ℕ → G.State
  | [] => s
  | p :: ps => G.run (G.step s p) ps

def SetChasingRule.Valid {g m} (G : SetChasingRule g m) (s : G.State) : List ℕ → Prop
  | [] => True
  | p :: ps => p ∈ G.ask s ∧ G.Valid (G.step s p) ps

def SetChasingRule.requests {g m} (G : SetChasingRule g m) (s : G.State) : List ℕ → List (Finset ℕ)
  | [] => []
  | p :: ps => G.ask s :: G.requests (G.step s p) ps

def SetChasingRule.cost {g m} (G : SetChasingRule g m) (s : G.State) : List ℕ → ℕ
  | [] => 0
  | p :: ps => Nat.dist (G.pos s) p + G.cost (G.step s p) ps

theorem SetChasingRule.run_append {g m} (G : SetChasingRule g m) (s : G.State) (xs ys : List ℕ) :
    G.run s (xs ++ ys) = G.run (G.run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem SetChasingRule.requests_append {g m} (G : SetChasingRule g m) (s : G.State)
    (xs ys : List ℕ) : G.requests s (xs ++ ys) = G.requests s xs ++ G.requests (G.run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, SetChasingRule.requests, SetChasingRule.run, ih]

theorem SetChasingRule.cost_append {g m} (G : SetChasingRule g m) (s : G.State) (xs ys : List ℕ) :
    G.cost s (xs ++ ys) = G.cost s xs + G.cost (G.run s xs) ys := by
  induction xs generalizing s with
  | nil => simp [SetChasingRule.cost, SetChasingRule.run]
  | cons p ps ih => simp [SetChasingRule.cost, SetChasingRule.run, ih, Nat.add_assoc]

theorem SetChasingRule.valid_append {g m} (G : SetChasingRule g m) (s : G.State) (xs ys : List ℕ) :
    G.Valid s (xs ++ ys) ↔ G.Valid s xs ∧ G.Valid (G.run s xs) ys := by
  induction xs generalizing s with
  | nil => simp [SetChasingRule.Valid, SetChasingRule.run]
  | cons p ps ih => simp [SetChasingRule.Valid, SetChasingRule.run, ih, and_assoc]

theorem SetChasingRule.run_snoc {g m} (G : SetChasingRule g m) (s : G.State) (xs : List ℕ) (q : ℕ) :
    G.run s (xs ++ [q]) = G.step (G.run s xs) q := by rw [G.run_append]; rfl

theorem SetChasingRule.requests_snoc {g m} (G : SetChasingRule g m) (s : G.State) (xs : List ℕ) (q : ℕ) :
    G.requests s (xs ++ [q]) = G.requests s xs ++ [G.ask (G.run s xs)] := by
  rw [G.requests_append]; rfl

theorem SetChasingRule.cost_snoc {g m} (G : SetChasingRule g m) (s : G.State) (xs : List ℕ) (q : ℕ) :
    G.cost s (xs ++ [q]) = G.cost s xs + Nat.dist (G.pos (G.run s xs)) q := by
  rw [G.cost_append]; simp [SetChasingRule.cost]

theorem SetChasingRule.cost_eq_lineCost {g m} (G : SetChasingRule g m) (s : G.State)
    (xs : List ℕ) (hv : G.Valid s xs) : G.cost s xs = lineCost (G.pos s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [SetChasingRule.cost, lineCost, ih _ hv.2, G.step_pos s p hv.1]

theorem SetChasingRule.initial_cost_eq_lineCost {g m} (G : SetChasingRule g m)
    (xs : List ℕ) (hv : G.Valid G.initial xs) : G.cost G.initial xs = lineCost 0 xs := by
  rw [G.cost_eq_lineCost G.initial xs hv, G.initial_pos]

theorem SetChasingRule.requests_length {g m} (G : SetChasingRule g m) (s : G.State) (xs : List ℕ) :
    (G.requests s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => simp [SetChasingRule.requests, ih]

/-- Requests on a prefix are independent of every later response. -/
theorem SetChasingRule.requests_take {g m} (G : SetChasingRule g m) (s : G.State)
    (xs : List ℕ) (n : ℕ) : G.requests s (xs.take n) = (G.requests s xs).take n := by
  induction xs generalizing s n with
  | nil => simp [SetChasingRule.requests]
  | cons p ps ih => cases n <;> simp [SetChasingRule.requests, ih]

theorem SetChasingRule.valid_take {g m} (G : SetChasingRule g m) (s : G.State)
    (xs : List ℕ) (hv : G.Valid s xs) (n : ℕ) : G.Valid s (xs.take n) := by
  induction xs generalizing s n with
  | nil => simp [SetChasingRule.Valid]
  | cons p ps ih => cases n <;> simp_all [SetChasingRule.Valid]

theorem SetChasingRule.reply_move_ge_one {g m} (G : SetChasingRule g m) (s : G.State)
    (p : ℕ) (hp : p ∈ G.ask s) : 1 ≤ Nat.dist (G.pos s) p := by
  apply outer_spacing
  intro heq
  exact G.avoids s (heq ▸ hp)

theorem SetChasingRule.length_le_cost {g m} (G : SetChasingRule g m) (s : G.State)
    (xs : List ℕ) (hv : G.Valid s xs) : xs.length ≤ G.cost s xs := by
  induction xs generalizing s with
  | nil => simp [SetChasingRule.cost]
  | cons p ps ih =>
    have := G.reply_move_ge_one s p hv.1
    have := ih _ hv.2
    simp only [List.length_cons, SetChasingRule.cost]
    omega

theorem SetChasingRule.requests_spec {g m} (G : SetChasingRule g m) (s : G.State) (xs : List ℕ) :
    ∀ S ∈ G.requests s xs, S.card = m ∧ S ⊆ g.Y := by
  induction xs generalizing s with
  | nil => simp [SetChasingRule.requests]
  | cons p ps ih =>
    intro S hS
    rcases List.mem_cons.mp hS with rfl | hS
    · exact ⟨G.ask_card s, G.ask_mem s⟩
    · exact ih _ S hS

def SetChasingRule.responseTrace {g m} (G : SetChasingRule g m) (s : G.State)
    (xs : List ℕ) (hv : G.Valid s xs) : SetTrace g.Y (G.pos s) (G.requests s xs) where
  points := xs
  start_mem := G.pos_mem s
  admissible := by
    induction xs generalizing s with
    | nil => exact List.Forall₂.nil
    | cons p ps ih =>
      exact List.Forall₂.cons ⟨hv.1, G.ask_mem s hv.1⟩ (ih _ hv.2)

def liftRequest (g : OuterGeometry) (side : Bool) (S : Finset ℕ) : Finset ℕ :=
  S.image (outerAnchor g side + ·) ∪ {outerAnchor g (!side)}

theorem inactive_mem_lift (g : OuterGeometry) (side : Bool) (S : Finset ℕ) :
    outerAnchor g (!side) ∈ liftRequest g side S := by simp [liftRequest]

theorem shifted_mem_lift (g : OuterGeometry) (side : Bool) {S : Finset ℕ} {q : ℕ}
    (hq : q ∈ S) : outerAnchor g side + q ∈ liftRequest g side S := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)

def doubleStep {g m} (G : SetChasingRule g m) (s : Bool × G.State) (p : ℕ) : Bool × G.State :=
  if p = outerAnchor g (!s.1) then (!s.1, G.initial)
  else if p ∈ (G.ask s.2).image (outerAnchor g s.1 + ·) then
    (s.1, G.step s.2 (p - outerAnchor g s.1))
  else (s.1, G.initial)

theorem doubleStep_switch {g m} (G : SetChasingRule g m) (side : Bool) (s : G.State) :
    doubleStep G (side, s) (outerAnchor g (!side)) = (!side, G.initial) := by simp [doubleStep]

theorem doubleStep_internal {g m} (G : SetChasingRule g m) (side : Bool) (s : G.State)
    (q : ℕ) (hq : q ∈ G.ask s) :
    doubleStep G (side, s) (outerAnchor g side + q) = (side, G.step s q) := by
  have hn := outer_shift_ne_inactive g side (G.ask_mem s hq)
  have hm : outerAnchor g side + q ∈ (G.ask s).image (outerAnchor g side + ·) :=
    Finset.mem_image.mpr ⟨q, hq, rfl⟩
  simp [doubleStep, hn, hm]

def doubleRule {g m} (G : SetChasingRule g m) : SetChasingRule (doubleGeometry g) (m + 1) where
  State := Bool × G.State
  initial := (false, G.initial)
  pos s := outerAnchor g s.1 + G.pos s.2
  ask s := liftRequest g s.1 (G.ask s.2)
  step := doubleStep G
  m_pos := by omega
  initial_pos := by simp [outerAnchor, G.initial_pos]
  pos_mem s := outer_shift_mem g s.1 (G.pos_mem s.2)
  ask_card := by
    intro ⟨side, s⟩
    have hd : Disjoint ((G.ask s).image (outerAnchor g side + ·)) {outerAnchor g (!side)} := by
      apply Finset.disjoint_left.mpr
      intro p hp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact outer_shift_ne_inactive g side (G.ask_mem s hq) (Finset.mem_singleton.mp ha)
    rw [liftRequest, Finset.card_union_of_disjoint hd, Finset.card_singleton,
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h), G.ask_card]
  ask_mem := by
    intro ⟨side, s⟩ p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact outer_shift_mem g side (G.ask_mem s hq)
    · exact Finset.mem_singleton.mp hp ▸ outerAnchor_mem g (!side)
  avoids := by
    intro ⟨side, s⟩ hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hp
      exact G.avoids s (Nat.add_left_cancel heq ▸ hq)
    · exact outer_shift_ne_inactive g side (G.pos_mem s) (Finset.mem_singleton.mp hp)
  step_pos := by
    intro ⟨side, s⟩ p hp
    by_cases ha : p = outerAnchor g (!side)
    · subst p
      rw [doubleStep_switch]
      simp [G.initial_pos]
    · have hp' : p ∈ (G.ask s).image (outerAnchor g side + ·) := by
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hp
        · exact (ha (Finset.mem_singleton.mp hp)).elim
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
      rw [doubleStep_internal G side s q hq, G.step_pos s q hq]

def baseRule : SetChasingRule (outerGeometry 0) 1 where
  State := Bool
  initial := false
  pos s := if s then 1 else 0
  ask s := {if s then 0 else 1}
  step s _ := !s
  m_pos := by decide
  initial_pos := rfl
  pos_mem s := by cases s <;> simp [outerGeometry]
  ask_card s := by simp
  ask_mem s := by cases s <;> simp [outerGeometry]
  avoids s := by cases s <;> simp
  step_pos s p hp := by cases s <;> simpa using! (Finset.mem_singleton.mp hp).symm

@[simp] theorem doubleRule_pos {g m} (G : SetChasingRule g m) (b : Bool) (s : G.State) :
    (doubleRule G).pos (b, s) = outerAnchor g b + G.pos s := rfl

@[simp] theorem doubleRule_ask {g m} (G : SetChasingRule g m) (b : Bool) (s : G.State) :
    (doubleRule G).ask (b, s) = liftRequest g b (G.ask s) := rfl

@[simp] theorem doubleRule_step {g m} (G : SetChasingRule g m) (b : Bool) (s : G.State) (p : ℕ) :
    (doubleRule G).step (b, s) p = doubleStep G (b, s) p := rfl

def outerRule : (n : ℕ) → SetChasingRule (outerGeometry n) (n + 1)
  | 0 => baseRule
  | n + 1 => doubleRule (outerRule n)

end GeneralizedKServer.TowerLowerBound
