module

public import UpperBound.PoolChangeBudget
public import UpperBound.OrderedDecoder

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Physical encoding and decoding in the fixed finite target -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.QuantizedPools
variable {P : ℕ} [NeZero P] {X : Type*} [MetricSpace X] [Fintype X]

def encode (A : ℕ → Fin P → X) (n : ℕ) (x : X) : Target X P :=
  code A n (PoolKernel.nearest (A n) x)

def decode (A : ℕ → Fin P → X) (n : ℕ) (p : Target X P) : X :=
  OrderedDecoder.decode (A n) (code A n) p

omit [NeZero P] in
theorem code_upper (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (i j : Fin P) :
    dist (code A n i) (code A n j) ≤ 8 * dist (A n i) (A n j) := by
  rw [code_distance]; exact hierarchy_upper A h₀ n i j

omit [NeZero P] in
theorem code_lower (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (i j : Fin P) :
    dist (A n i) (A n j) ≤ (P - 1 : ℕ) * dist (code A n i) (code A n j) := by
  rw [code_distance]; exact hierarchy_lower A h₀ n i j

omit [NeZero P] in
theorem code_eq_iff (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (i j : Fin P) :
    code A n i = code A n j ↔ A n i = A n j := by
  constructor
  · intro h
    apply dist_le_zero.mp
    simpa only [h, dist_self, mul_zero] using! code_lower A h₀ n i j
  · intro h
    apply dist_le_zero.mp
    simpa only [h, dist_self, mul_zero] using! code_upper A h₀ n i j

theorem encode_named (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (j : Fin P) :
    encode A n (A n j) = code A n j := by
  apply (code_eq_iff A h₀ n _ j).mpr
  exact (dist_eq_zero.mp ((PoolKernel.radius_eq_zero (A n) (A n j)).mpr ⟨j, rfl⟩)).symm

theorem decode_named (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (j : Fin P) :
    decode A n (code A n j) = A n j :=
  OrderedDecoder.decode_code _ _ (code_lower A h₀ n) j

theorem decode_encode (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (n : ℕ) (x : X)
    (hx : ∃ j, A n j = x) : decode A n (encode A n x) = x := by
  obtain ⟨j, rfl⟩ := hx
  rw [encode_named A h₀, decode_named A h₀]

theorem encode_initial (A : ℕ → Fin P → X) (x : X) : encode A 0 x = zeroTarget :=
  code_initial _ _

theorem code_step (A : ℕ → Fin P → X) (t : ℕ) (j : Fin P) :
    dist (code A t j) (code A (t + 1) j) ≤ changeRadius A t :=
  code_stability A t (t + 1) (changeRadius_nonneg A t) (entry_agreement A t) j

theorem decode_step (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (t : ℕ) (p q : Target X P) :
    dist (decode A t p) (decode A (t + 1) q) ≤
      PoolKernel.movement (A t) (A (t + 1)) + (P - 1 : ℕ) * (dist p q + changeRadius A t) :=
  OrderedDecoder.physical_bound _ _ _ _ (Nat.cast_nonneg _) (changeRadius_nonneg A t)
    (PoolKernel.le_movement _ _) (code_step A t) (code_lower A h₀ (t + 1)) p q

theorem encode_step (A : ℕ → Fin P → X) (h₀ : ∀ i j, A 0 i = A 0 j) (t : ℕ) (x y : X)
    (hx : ∃ j, A t j = x) (hy : ∃ j, A (t + 1) j = y) :
    dist (encode A t x) (encode A (t + 1) y) ≤
      8 * dist x y + 8 * PoolKernel.movement (A t) (A (t + 1)) + changeRadius A t := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rw [encode_named A h₀, encode_named A h₀]
  have hc := code_step A t i
  have hu := code_upper A h₀ (t + 1) i j
  have ht := dist_triangle (A (t + 1) i) (A t i) (A (t + 1) j)
  have hm := PoolKernel.le_movement (A t) (A (t + 1)) i
  rw [dist_comm (A (t + 1) i) (A t i)] at ht
  have hg := dist_triangle (code A t i) (code A (t + 1) i) (code A (t + 1) j)
  linarith

theorem encode_causal (A B : ℕ → Fin P → X) (n : ℕ) (h : ∀ t, t ≤ n → A t = B t) (x : X) :
    encode A n x = encode B n x := by
  unfold encode
  rw [code_causal A B n h, h n le_rfl]

theorem decode_causal (A B : ℕ → Fin P → X) (n : ℕ) (h : ∀ t, t ≤ n → A t = B t) (p : Target X P) :
    decode A n p = decode B n p := by
  have he : code A n = code B n := funext (code_causal A B n h)
  unfold decode
  rw [he, h n le_rfl]

end GeneralizedKServer.UpperBound.QuantizedPools
