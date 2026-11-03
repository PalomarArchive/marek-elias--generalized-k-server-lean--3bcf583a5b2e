module

public import UpperBound.NormalizedWeights

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Near-pool and far-pool transport bounds (MR1--MR3) -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.PoolKernel
variable {P : ℕ} [NeZero P] {X : Type*} [MetricSpace X] [Fintype X]

omit [Fintype X] in
theorem names_support (A : Fin P → X) (x : X) (ha : 0 < radius A x) (j : Fin P)
    (hj : names A x ha j ≠ 0) : dist x (A j) ≤ 2 * radius A x := by
  have hw : weight A x j ≠ 0 := by intro h; apply hj; simp [names, h]
  have hpos := lt_of_le_of_ne (weight_nonneg A x j) (Ne.symm hw)
  simp only [weight, lt_max_iff, lt_self_iff_false, false_or] at hpos
  linarith

theorem support_distance (A B : Fin P → X) (x y z w : X)
    (hz : law A x z ≠ 0) (hw : law B y w ≠ 0) :
    dist z w ≤ 2 * radius A x + dist x y + 2 * radius B y := by
  have h₁ := (law_support A x z hz).2
  have h₂ := (law_support B y w hw).2
  have h₃ := dist_triangle z x w
  have h₄ := dist_triangle x y w
  rw [dist_comm z x] at h₃
  linarith

theorem near_transport (A B : Fin P → X) (x y : X) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j, dist (A j) (B j) ≤ h) (ha : radius A x ≤ 2 * (dist x y + h)) :
    W1 dist (law A x) (law B y) ≤ 11 * (dist x y + h) := by
  let G := Coupling.prod (law A x) (law B y)
  have hc : G.cost dist ≤ 2 * radius A x + dist x y + 2 * radius B y := by
    apply FiniteLaw.expect_le_of_support
    intro zw hz
    exact support_distance A B x y zw.1 zw.2
      (Coupling.support_left G _ _ hz) (Coupling.support_right G _ _ hz)
  have hab := (abs_le.mp (radius_variation A B x y h hh)).1
  exact (transportCost_le dist G).trans (by linarith)

theorem far_transport (A B : Fin P → X) (x y : X) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j, dist (A j) (B j) ≤ h) (ha : 2 * (dist x y + h) < radius A x) :
    W1 dist (law A x) (law B y) ≤ 18 * P * (dist x y + h) := by
  let e := dist x y + h
  have he : 0 ≤ e := add_nonneg dist_nonneg h0
  have ha0 : 0 < radius A x := by linarith
  have hab := abs_le.mp (radius_variation A B x y h hh)
  have hb0 : 0 < radius B y := by linarith [dist_nonneg (x := x) (y := y)]
  let p := names A x ha0
  let q := names B y hb0
  have htv := FiniteLaw.normalized_variation p q (weight A x) (weight B y)
    (ha0.trans_le (radius_le_weightSum A x)) (hb0.trans_le (radius_le_weightSum B y))
    (fun _ => rfl) (fun _ => rfl)
  have hs : (∑ j, |weight A x j - weight B y j|) ≤ 3 * P * e := by
    calc
      _ ≤ ∑ _j : Fin P, 3 * e := Finset.sum_le_sum (fun j _ => weight_variation A B x y h hh j)
      _ = _ := by simp [mul_comm, mul_left_comm]
  have htv0 := totalVariation_nonneg p q
  have hUa : radius A x ≤ ∑ j, weight A x j := radius_le_weightSum A x
  have htvU : p.totalVariation q * (∑ j, weight A x j) ≤ ∑ j, |weight A x j - weight B y j| :=
    (le_div_iff₀ (ha0.trans_le hUa)).mp htv
  have htva : p.totalVariation q * radius A x ≤ 3 * P * e :=
    (mul_le_mul_of_nonneg_left hUa htv0).trans (htvU.trans hs)
  let D := 2 * radius A x + dist x y + 2 * radius B y
  have hd (i j : Fin P) (hi : p i ≠ 0) (hj : q j ≠ 0) : dist (A i) (B j) ≤ D := by
    have hi' := names_support A x ha0 i hi
    have hj' := names_support B y hb0 j hj
    have h₁ := dist_triangle (A i) x (B j)
    have h₂ := dist_triangle x y (B j)
    rw [dist_comm (A i) x] at h₁
    dsimp [D]; linarith
  have hcost := Coupling.maximal_named_cost p q A B h D h0 hh hd
  rw [law_positive A x ha0, law_positive B y hb0]
  apply (transportCost_le dist ((Coupling.maximal p q).map A B)).trans
  apply hcost.trans
  have hD : D ≤ (11 / 2 : ℝ) * radius A x := by dsimp [D]; linarith
  have hprod := mul_le_mul_of_nonneg_right hD htv0
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast (NeZero.pos P)
  have hPe := mul_le_mul_of_nonneg_right hP he
  change h + D * p.totalVariation q ≤ 18 * P * e
  have hhe : h ≤ e := by dsimp [e]; linarith [dist_nonneg (x := x) (y := y)]
  nlinarith

/-- MR1 with any upper bound on the largest paired-name movement. -/
theorem transport_bound (A B : Fin P → X) (x y : X) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j, dist (A j) (B j) ≤ h) :
    W1 dist (law A x) (law B y) ≤ 18 * P * (dist x y + h) := by
  by_cases ha : radius A x ≤ 2 * (dist x y + h)
  · have hnear := near_transport A B x y h h0 hh ha
    have hP : (1 : ℝ) ≤ P := by exact_mod_cast (NeZero.pos P)
    have he : 0 ≤ dist x y + h := add_nonneg dist_nonneg h0
    have hm := mul_le_mul_of_nonneg_right hP he
    nlinarith
  · exact far_transport A B x y h h0 hh (lt_of_not_ge ha)

def movement (A B : Fin P → X) : ℝ :=
  (Finset.univ : Finset (Fin P)).sup' Finset.univ_nonempty (fun j => dist (A j) (B j))

omit [Fintype X] in
theorem movement_nonneg (A B : Fin P → X) : 0 ≤ movement A B :=
  dist_nonneg.trans (Finset.le_sup' (fun j => dist (A j) (B j)) (Finset.mem_univ ⟨0, NeZero.pos P⟩))

omit [Fintype X] in
theorem le_movement (A B : Fin P → X) (j : Fin P) : dist (A j) (B j) ≤ movement A B :=
  Finset.le_sup' (fun j => dist (A j) (B j)) (Finset.mem_univ j)

theorem moving_retraction (A B : Fin P → X) (x y : X) :
    W1 dist (law A x) (law B y) ≤ 18 * P * (dist x y + movement A B) :=
  transport_bound A B x y _ (movement_nonneg A B) (le_movement A B)

end GeneralizedKServer.UpperBound.PoolKernel
