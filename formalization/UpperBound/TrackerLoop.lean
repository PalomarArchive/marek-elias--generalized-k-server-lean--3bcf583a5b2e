module

public import UpperBound.PayingReplacement

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # A terminating deterministic loop, charging every named replacement -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.PosteriorTracker
open OrderedPotential TrackerWeights

variable {X : Type*} [MetricSpace X] [Fintype X]

def Covers {m : ℕ} (θ : ℝ) (μ : FiniteLaw X) (A : Fin m → X) : Prop :=
  ∀ r, θ ≤ μ r → ∃ i, A i = r

def GoodMove {θ : ℝ} (μ : FiniteLaw X) (A : Fin (M θ) → X) (m : Fin (M θ) × X) : Prop :=
  θ ≤ μ m.2 ∧ (∀ i, A i ≠ m.2) ∧
    μ.expect (potential (Function.update A m.1 m.2)) + gamma θ * dist (A m.1) m.2 ≤ μ.expect (potential A)

theorem goodMove_exists {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X)
    (h : ¬ Covers θ μ A) : ∃ m, GoodMove μ A m := by
  obtain ⟨r, hr, ha⟩ : ∃ r, θ ≤ μ r ∧ ∀ i, A i ≠ r := by simpa [Covers] using! h
  obtain ⟨i, hi⟩ := paying_replacement hθ μ A r hr ha
  exact ⟨(i, r), hr, ha, hi⟩

/-- Choose the least code in a single fixed enumeration of the finite move space. -/
def chooseMove {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X)
    (h : ¬ Covers θ μ A) : {m : Fin (M θ) × X // GoodMove μ A m} := by
  let e := Fintype.equivFin (Fin (M θ) × X)
  let S := Finset.univ.filter (fun j => GoodMove μ A (e.symm j))
  have hs : S.Nonempty := by
    obtain ⟨m, hm⟩ := goodMove_exists hθ μ A h
    exact ⟨e m, by simp [S, hm]⟩
  exact ⟨e.symm (S.min' hs), (Finset.mem_filter.mp (S.min'_mem hs)).2⟩

def rank {m : ℕ} (μ : FiniteLaw X) (A : Fin m → X) : ℕ :=
  (Finset.univ.filter (fun B : Fin m → X => μ.expect (potential B) < μ.expect (potential A))).card

theorem rank_lt {m : ℕ} (μ : FiniteLaw X) {A B : Fin m → X}
    (h : μ.expect (potential B) < μ.expect (potential A)) : rank μ B < rank μ A := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact hC.trans h
  · intro he
    have hb : B ∈ Finset.univ.filter (fun C : Fin m → X => μ.expect (potential C) < μ.expect (potential A)) := by simp [h]
    rw [← he] at hb
    simp at hb

theorem goodMove_rank {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X)
    (m : Fin (M θ) × X) (hm : GoodMove μ A m) :
    rank μ (Function.update A m.1 m.2) < rank μ A := by
  apply rank_lt
  have hd : 0 < dist (A m.1) m.2 := dist_pos.mpr (hm.2.1 m.1)
  have hp := mul_pos (gamma_pos hθ) hd
  linarith [hm.2.2]

def repair {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X) : List (Fin (M θ) × X) :=
  if h : Covers θ μ A then [] else
    let m := chooseMove hθ μ A h
    m.val :: repair hθ μ (Function.update A m.val.1 m.val.2)
termination_by rank μ A
decreasing_by exact goodMove_rank hθ μ A _ (chooseMove hθ μ A ‹¬ Covers θ μ A›).property

def finalPool {m : ℕ} (A : Fin m → X) : List (Fin m × X) → (Fin m → X)
  | [] => A
  | (i, r) :: rest => finalPool (Function.update A i r) rest

def traceCost {m : ℕ} (A : Fin m → X) : List (Fin m × X) → ℝ
  | [] => 0
  | (i, r) :: rest => dist (A i) r + traceCost (Function.update A i r) rest

def PaidTrace {θ : ℝ} (μ : FiniteLaw X) (A : Fin (M θ) → X) : List (Fin (M θ) × X) → Prop
  | [] => True
  | m :: rest => GoodMove μ A m ∧ PaidTrace μ (Function.update A m.1 m.2) rest

theorem repair_spec {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X) :
    PaidTrace μ A (repair hθ μ A) ∧ Covers θ μ (finalPool A (repair hθ μ A)) := by
  rw [repair]
  split
  · rename_i h
    exact ⟨trivial, h⟩
  · rename_i h
    let m := chooseMove hθ μ A h
    have ih := repair_spec hθ μ (Function.update A m.val.1 m.val.2)
    exact ⟨⟨m.property, ih.1⟩, ih.2⟩
termination_by rank μ A
decreasing_by exact goodMove_rank hθ μ A _ (chooseMove hθ μ A ‹¬ Covers θ μ A›).property

omit [Fintype X] in
theorem traceCost_nonneg {m : ℕ} (A : Fin m → X) (tr : List (Fin m × X)) : 0 ≤ traceCost A tr := by
  induction tr generalizing A with
  | nil => exact le_rfl
  | cons m tr ih => exact add_nonneg dist_nonneg (ih _)

theorem paidTrace_bound {θ : ℝ} (μ : FiniteLaw X) (A : Fin (M θ) → X)
    (tr : List (Fin (M θ) × X)) (htr : PaidTrace μ A tr) :
    gamma θ * traceCost A tr + μ.expect (potential (finalPool A tr)) ≤ μ.expect (potential A) := by
  induction tr generalizing A with
  | nil => simp [traceCost, finalPool]
  | cons m tr ih =>
    have ht := ih _ htr.2
    have hm := htr.1.2.2
    change gamma θ * (dist (A m.1) m.2 + traceCost (Function.update A m.1 m.2) tr) +
      μ.expect (potential (finalPool (Function.update A m.1 m.2) tr)) ≤ _
    linarith

def update {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X) : Fin (M θ) → X :=
  finalPool A (repair hθ μ A)

def updateCost {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X) : ℝ :=
  traceCost A (repair hθ μ A)

theorem update_covers {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X) :
    Covers θ μ (update hθ μ A) := (repair_spec hθ μ A).2

theorem update_bound {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X) :
    gamma θ * updateCost hθ μ A + μ.expect (potential (update hθ μ A)) ≤ μ.expect (potential A) :=
  paidTrace_bound μ A _ (repair_spec hθ μ A).1

/-- A concrete finite bound on the number of moves in a single update. -/
theorem repair_length_le_rank {θ : ℝ} (hθ : 0 < θ) (μ : FiniteLaw X) (A : Fin (M θ) → X) :
    (repair hθ μ A).length ≤ rank μ A := by
  have h (tr : List (Fin (M θ) × X)) : ∀ A, PaidTrace μ A tr → tr.length ≤ rank μ A := by
    induction tr with
    | nil => intro A _; exact Nat.zero_le _
    | cons m tr ih =>
      intro A ht
      have h₁ := ih _ ht.2
      have h₂ := goodMove_rank hθ μ A m ht.1
      simpa only [List.length_cons] using! Nat.succ_le_of_lt (h₁.trans_lt h₂)
  exact h _ A (repair_spec hθ μ A).1

end GeneralizedKServer.UpperBound.PosteriorTracker
