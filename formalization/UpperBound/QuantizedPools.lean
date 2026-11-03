module

public import UpperBound.CodeStability
public import UpperBound.PoolTransport

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Quantized moving pools and their finite, precomputed symbol catalogue -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.QuantizedPools
variable {P : ℕ} {X : Type*} [MetricSpace X]

def entry (A : ℕ → Fin P → X) (n : ℕ) (i j : Fin P) : ℝ :=
  (DistanceQuantizer.run (fun t => dist (A t i) (A t j)) n).value

theorem entry_nonneg (A : ℕ → Fin P → X) (n : ℕ) (i j : Fin P) : 0 ≤ entry A n i j :=
  DistanceQuantizer.run_nonneg _ (fun _ => dist_nonneg) n

theorem entry_comm (A : ℕ → Fin P → X) (n : ℕ) (i j : Fin P) : entry A n i j = entry A n j i := by
  unfold entry
  congr 2
  funext t
  exact dist_comm _ _

@[simp] theorem entry_self (A : ℕ → Fin P → X) (n : ℕ) (i : Fin P) : entry A n i i = 0 := by
  simp [entry, DistanceQuantizer.run_zero]

@[simp] theorem entry_zero (A : ℕ → Fin P → X) (i j : Fin P) : entry A 0 i j = 0 := rfl

theorem entry_bounds (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (i j : Fin P) :
    dist (A n i) (A n j) ≤ entry A n i j ∧ entry A n i j ≤ 8 * dist (A n i) (A n j) :=
  DistanceQuantizer.run_bounds (fun t => dist (A t i) (A t j)) (fun _ => dist_nonneg)
    (by rw [h₀ i j, dist_self]) n

theorem entry_dyadic (A : ℕ → Fin P → X) (n : ℕ) (i j : Fin P) :
    entry A n i j = 0 ∨ ∃ z : ℤ, entry A n i j = (2 : ℝ) ^ z :=
  DistanceQuantizer.run_dyadic _ n

theorem entry_variation (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (N : ℕ) (i j : Fin P) :
    (∑ t ∈ Finset.range N, |entry A (t + 1) i j - entry A t i j|) ≤
      8 * ∑ t ∈ Finset.range N, |dist (A (t + 1) i) (A (t + 1) j) - dist (A t i) (A t j)| :=
  DistanceQuantizer.variation_bound _ (fun _ => dist_nonneg) (by rw [h₀ i j, dist_self]) N

def hierarchy (A : ℕ → Fin P → X) (n : ℕ) : NameMetric P := NameMetric.ofLinkage (entry A n) (entry_comm A n)

theorem hierarchy_upper (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (i j : Fin P) :
    hierarchy A n i j ≤ 8 * dist (A n i) (A n j) :=
  (SingleLinkage.le_entry (entry A n) (entry_nonneg A n) i j).trans (entry_bounds A h₀ n i j).2

theorem hierarchy_lower (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (i j : Fin P) :
    dist (A n i) (A n j) ≤ (P - 1 : ℕ) * hierarchy A n i j :=
  SingleLinkage.physical_bound (A n) (entry A n) (fun i j => (entry_bounds A h₀ n i j).1) i j

variable [Fintype X]

def catalogue (X : Type*) [MetricSpace X] [Fintype X] : Finset ℝ :=
  insert 0 (Finset.univ.image (fun p : X × X => DistanceQuantizer.reset (dist p.1 p.2)))

theorem zero_mem_catalogue : (0 : ℝ) ∈ catalogue X := Finset.mem_insert_self _ _

theorem reset_mem_catalogue (x y : X) : DistanceQuantizer.reset (dist x y) ∈ catalogue X :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)

theorem catalogue_nonneg {r : ℝ} (hr : r ∈ catalogue X) : 0 ≤ r := by
  rcases Finset.mem_insert.mp hr with rfl | h
  · exact le_rfl
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
    exact DistanceQuantizer.reset_nonneg dist_nonneg

theorem entry_mem_catalogue (A : ℕ → Fin P → X) (n : ℕ) (i j : Fin P) : entry A n i j ∈ catalogue X := by
  induction n with
  | zero => exact zero_mem_catalogue
  | succ n ih =>
    change (DistanceQuantizer.step (DistanceQuantizer.run (fun t => dist (A t i) (A t j)) n)
      (dist (A (n + 1) i) (A (n + 1) j))).value ∈ _
    unfold DistanceQuantizer.step
    split
    · exact ih
    · exact reset_mem_catalogue _ _

theorem hierarchy_mem_catalogue (A : ℕ → Fin P → X) (n : ℕ) (i j : Fin P) : hierarchy A n i j ∈ catalogue X := by
  rcases SingleLinkage.value (entry A n) i j with h | ⟨a, b, h⟩
  · change SingleLinkage.distance _ _ _ ∈ _
    rw [h]; exact zero_mem_catalogue
  · change SingleLinkage.distance _ _ _ ∈ _
    rw [h]; exact entry_mem_catalogue A n a b

end GeneralizedKServer.UpperBound.QuantizedPools
