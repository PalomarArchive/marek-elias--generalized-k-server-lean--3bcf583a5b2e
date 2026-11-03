module

public import UpperBound.SquaredObservation
public import UpperBound.FiniteProducts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Finite weighted features: transport, energy and reference potential

These lemmas will be instantiated with the actual common-scale ball indicators.
No feature movement or selector contract is assumed by the final construction.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
universe u v
variable {A : Type u} [Fintype A] {I : Type v} [Fintype I]

namespace FiniteLaw

theorem abs_expect_le (μ : FiniteLaw A) (f : A → ℝ) : |μ.expect f| ≤ μ.expect (fun a => |f a|) := by
  calc
    _ ≤ ∑ a, |μ a * f a| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [expect, abs_mul, abs_of_nonneg (μ.nonneg _)]

theorem expect_difference_le {μ ν : FiniteLaw A} (G : Coupling μ ν) (f : A → ℝ) :
    |μ.expect f - ν.expect f| ≤ G.joint.expect (fun ab => |f ab.1 - f ab.2|) := by
  rw [← G.expect_fst f, ← G.expect_snd f, ← expect_sub]
  exact G.joint.abs_expect_le _

end FiniteLaw

namespace Features

def variation (c : I → ℝ) (f : I → A → ℝ) (μ ν : FiniteLaw A) : ℝ :=
  ∑ i, c i * |μ.expect (f i) - ν.expect (f i)|

def energy (c : I → ℝ) (f : I → A → ℝ) (μ : FiniteLaw A) : ℝ :=
  ∑ i, c i * (μ.expect (f i)) ^ 2

def potential (c : I → ℝ) (f : I → A → ℝ) {m : ℕ} (x : A) (q : I → Reference.Grid m) : ℝ :=
  ∑ i, c i * (f i x - Reference.value (q i)) ^ 2

def update (f : I → A → ℝ) {m : ℕ} (μ : FiniteLaw A) (q : I → Reference.Grid m) : I → Reference.Grid m :=
  fun i => Reference.update (μ.expect (f i)) (q i)

def changes (c : I → ℝ) (f : I → A → ℝ) {m : ℕ} (μ : FiniteLaw A) (q : I → Reference.Grid m) : ℝ :=
  ∑ i, c i * Reference.changed (μ.expect (f i)) (q i)

theorem variation_coupling_le (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    {μ ν : FiniteLaw A} (G : Coupling μ ν) :
    variation c f μ ν ≤ G.joint.expect (fun ab => ∑ i, c i * |f i ab.1 - f i ab.2|) := by
  rw [FiniteLaw.expect_sum]
  simp only [FiniteLaw.expect_mul]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (FiniteLaw.expect_difference_le G (f i)) (hc i))

theorem variation_transport_le (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    (d : A → A → ℝ) (C : ℝ) (hmove : ∀ x y, (∑ i, c i * |f i x - f i y|) ≤ C * d x y)
    (μ ν : FiniteLaw A) : variation c f μ ν ≤ C * W1 d μ ν := by
  let G := Coupling.optimal μ ν d
  calc
    _ ≤ G.joint.expect (fun ab => ∑ i, c i * |f i ab.1 - f i ab.2|) := variation_coupling_le c hc f G
    _ ≤ G.joint.expect (fun ab => C * d ab.1 ab.2) := G.joint.expect_mono (fun ab => hmove ab.1 ab.2)
    _ = _ := by rw [FiniteLaw.expect_mul]; rfl

omit [Fintype A] in
theorem potential_nonneg (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    {m : ℕ} (x : A) (q : I → Reference.Grid m) : 0 ≤ potential c f x q :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (sq_nonneg _))

omit [Fintype A] in
theorem potential_initial (c : I → ℝ) (f : I → A → ℝ) {m : ℕ} (x : A) (q : I → Reference.Grid m)
    (hq : ∀ i, f i x = Reference.value (q i)) : potential c f x q = 0 := by simp [potential, hq]

omit [Fintype A] in
theorem potential_movement (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    (hf₀ : ∀ i x, 0 ≤ f i x) (hf₁ : ∀ i x, f i x ≤ 1) {m : ℕ} (hm : 0 < m)
    (x y : A) (q : I → Reference.Grid m) :
    potential c f y q ≤ potential c f x q + 2 * ∑ i, c i * |f i y - f i x| := by
  rw [potential, potential, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := Reference.abs_square_difference_le (hf₀ i y) (hf₁ i y) (hf₀ i x) (hf₁ i x)
    (Reference.value_nonneg (q i)) (Reference.value_le_one hm (q i))
  have hl := (le_abs_self _).trans h
  have hw := mul_le_mul_of_nonneg_left hl (hc i)
  nlinarith

theorem energy_variation_le (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    (hf₀ : ∀ i x, 0 ≤ f i x) (hf₁ : ∀ i x, f i x ≤ 1) (μ ν : FiniteLaw A) :
    |energy c f μ - energy c f ν| ≤ 2 * variation c f μ ν := by
  rw [energy, energy, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |c i * (μ.expect (f i)) ^ 2 - c i * (ν.expect (f i)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 2 * (c i * |μ.expect (f i) - ν.expect (f i)|) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hp, hp1⟩ := μ.expect_Icc (hf₀ i) (hf₁ i)
      obtain ⟨hq, hq1⟩ := ν.expect_Icc (hf₀ i) (hf₁ i)
      have h := Reference.abs_square_difference_le hp hp1 hq hq1 (show (0 : ℝ) ≤ 0 by rfl) (by norm_num)
      simp only [sub_zero] at h
      rw [← mul_sub, abs_mul, abs_of_nonneg (hc i)]
      have hw := mul_le_mul_of_nonneg_left h (hc i)
      nlinarith
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem energy_le_common_max (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : I → A → ℝ)
    (hf₀ : ∀ i x, 0 ≤ f i x) (hf₁ : ∀ i x, f i x ≤ 1)
    (K : ℝ) (hsum : ∀ x, (∑ i, c i * f i x) = K) (μ : FiniteLaw A) : energy c f μ ≤ K := by
  calc
    _ ≤ ∑ i, c i * μ.expect (f i) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hp, hp1⟩ := μ.expect_Icc (hf₀ i) (hf₁ i)
      exact mul_le_mul_of_nonneg_left (by nlinarith : (μ.expect (f i)) ^ 2 ≤ μ.expect (f i)) (hc i)
    _ = μ.expect (fun x => ∑ i, c i * f i x) := by rw [FiniteLaw.expect_sum]; simp only [FiniteLaw.expect_mul]
    _ = K := by simp [hsum]

theorem energy_pure (c : I → ℝ) (f : I → A → ℝ)
    (hf : ∀ i x, f i x = 0 ∨ f i x = 1) (K : ℝ) (hsum : ∀ x, (∑ i, c i * f i x) = K) (x : A) :
    energy c f (FiniteLaw.pure x) = K := by
  have hs (i : I) : (f i x) ^ 2 = f i x := by rcases hf i x with h | h <;> simp [h]
  simpa [energy, hs] using! hsum x

end Features
end GeneralizedKServer.UpperBound
