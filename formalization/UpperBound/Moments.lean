module

public import UpperBound.PartialMoments
public import UpperBound.FiniteBalls
public import UpperBound.DyadicScales
public import UpperBound.FeatureReferences

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The actual common-scale ball moments (RS1, UC4--UC5)

An index is a stored dyadic scale and a nonempty tuple of optional ball pins.
Thus it is exactly a nonempty coordinate subset together with one ball in each
selected coordinate. Energy and movement bounds do not depend on the number of
scales or the number of balls.
-/

noncomputable section
set_option maxHeartbeats 400000
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.Moments
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

abbrev Balls (S : DyadicScales X) (j : S.Level) := fun i => FiniteBalls.Ball (X i) (S.radius j) (S.radius_pos j).le
abbrev Index (S : DyadicScales X) := (j : S.Level) × PartialMoments.NonemptyPin (Balls S j)

def ballConfig (S : DyadicScales X) (j : S.Level) (x : Config X) : (i : Fin k) → Balls S j i :=
  fun i => FiniteBalls.mk (S.radius j) (S.radius_pos j).le (x i)

def feature (S : DyadicScales X) (a : Index S) (x : Config X) : ℝ :=
  PartialMoments.indicator a.2.val (ballConfig S a.1 x)
def weight (S : DyadicScales X) (a : Index S) : ℝ := S.radius a.1
def moment (S : DyadicScales X) (μ : FiniteLaw (Config X)) (a : Index S) : ℝ := μ.expect (feature S a)
def maxEnergy (S : DyadicScales X) : ℝ := ((2 : ℝ) ^ k - 1) * ∑ j : S.Level, S.radius j

omit [∀ i, Fintype (X i)] in
theorem weight_pos (S : DyadicScales X) (a : Index S) : 0 < weight S a := S.radius_pos a.1
omit [∀ i, Fintype (X i)] in
theorem feature_zero_or_one (S : DyadicScales X) (a : Index S) (x : Config X) :
    feature S a x = 0 ∨ feature S a x = 1 := PartialMoments.indicator_zero_or_one _ _
omit [∀ i, Fintype (X i)] in
theorem feature_nonneg (S : DyadicScales X) (a : Index S) (x : Config X) : 0 ≤ feature S a x :=
  PartialMoments.indicator_nonneg _ _
omit [∀ i, Fintype (X i)] in
theorem feature_le_one (S : DyadicScales X) (a : Index S) (x : Config X) : feature S a x ≤ 1 :=
  PartialMoments.indicator_le_one _ _

theorem moment_Icc (S : DyadicScales X) (μ : FiniteLaw (Config X)) (a : Index S) :
    0 ≤ moment S μ a ∧ moment S μ a ≤ 1 := μ.expect_Icc (feature_nonneg S a) (feature_le_one S a)

theorem sum_features (S : DyadicScales X) (x : Config X) :
    (∑ a : Index S, weight S a * feature S a x) = maxEnergy S := by
  rw [Fintype.sum_sigma]
  change (∑ j : S.Level, ∑ p : PartialMoments.NonemptyPin (Balls S j),
    S.radius j * PartialMoments.indicator p.val (ballConfig S j x)) = _
  unfold maxEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have h := PartialMoments.sum_nonempty_indicator (A := Balls S j) (ballConfig S j x)
  rw [Fintype.card_fin] at h
  calc
    _ = S.radius j * ((2 : ℝ) ^ k - 1) := by
      exact congrArg (fun t : ℝ => S.radius j * t) h
    _ = _ := by ring

omit [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)] in
theorem scale_sum_below (S : DyadicScales X) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ j : S.Level, if S.radius j < δ then S.radius j else 0) ≤ 2 * δ := by
  change (∑ j : ↥(Finset.Icc S.lo S.hi), if (2 : ℝ) ^ (j : ℤ) < δ then (2 : ℝ) ^ (j : ℤ) else 0) ≤ _
  rw [show (∑ j : ↥(Finset.Icc S.lo S.hi), if (2 : ℝ) ^ (j : ℤ) < δ then (2 : ℝ) ^ (j : ℤ) else 0) =
    ∑ j ∈ Finset.Icc S.lo S.hi, if (2 : ℝ) ^ j < δ then (2 : ℝ) ^ j else 0 from
      Finset.sum_coe_sort (Finset.Icc S.lo S.hi) (fun j => if (2 : ℝ) ^ j < δ then (2 : ℝ) ^ j else 0)]
  rw [← Finset.sum_filter]
  exact DyadicScales.sum_below_le _ hδ

theorem feature_movement (S : DyadicScales X) (x y : Config X) :
    (∑ a : Index S, weight S a * |feature S a x - feature S a y|) ≤ (2 : ℝ) ^ (k + 1) * d1 x y := by
  rw [Fintype.sum_sigma]
  change (∑ j : S.Level, ∑ p : PartialMoments.NonemptyPin (Balls S j),
    S.radius j * |PartialMoments.indicator p.val (ballConfig S j x) -
      PartialMoments.indicator p.val (ballConfig S j y)|) ≤ _
  simp only [← Finset.mul_sum]
  calc
    _ ≤ ∑ j : S.Level, S.radius j * ((2 : ℝ) ^ k *
        ∑ i : Fin k, if ballConfig S j x i = ballConfig S j y i then (0 : ℝ) else 1) := by
      apply Finset.sum_le_sum
      intro j _
      have hh := PartialMoments.nonempty_indicator_movement (A := Balls S j)
        (ballConfig S j x) (ballConfig S j y)
      rw [Fintype.card_fin] at hh
      exact mul_le_mul_of_nonneg_left hh (S.radius_pos j).le
    _ = (2 : ℝ) ^ k * ∑ i : Fin k, ∑ j : S.Level,
        if S.radius j < dist (x i) (y i) then S.radius j else 0 := by
      have h (j : S.Level) (i : Fin k) :
          S.radius j * (if ballConfig S j x i = ballConfig S j y i then (0 : ℝ) else 1) =
          if S.radius j < dist (x i) (y i) then S.radius j else 0 := by
        simp only [ballConfig, FiniteBalls.mk_eq]
        by_cases hd : dist (x i) (y i) ≤ S.radius j
        · simp [hd, not_lt.mpr hd]
        · simp [hd, lt_of_not_ge hd]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm, h]
    _ ≤ (2 : ℝ) ^ k * ∑ i : Fin k, 2 * dist (x i) (y i) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => scale_sum_below S dist_nonneg)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum, pow_succ]; unfold d1; ring

theorem moment_transport (S : DyadicScales X) (μ ν : FiniteLaw (Config X)) :
    Features.variation (weight S) (feature S) μ ν ≤ (2 : ℝ) ^ (k + 1) * W1 d1 μ ν :=
  Features.variation_transport_le (weight S) (fun a => (weight_pos S a).le) (feature S) d1 _ (feature_movement S) μ ν

theorem energy_transport (S : DyadicScales X) (μ ν : FiniteLaw (Config X)) :
    |Features.energy (weight S) (feature S) μ - Features.energy (weight S) (feature S) ν| ≤
      (2 : ℝ) ^ (k + 2) * W1 d1 μ ν := by
  have h := Features.energy_variation_le (weight S) (fun a => (weight_pos S a).le) (feature S)
    (feature_nonneg S) (feature_le_one S) μ ν
  have h' := moment_transport S μ ν
  have he : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
  rw [he]
  linarith

theorem energy_le_max (S : DyadicScales X) (μ : FiniteLaw (Config X)) :
    Features.energy (weight S) (feature S) μ ≤ maxEnergy S :=
  Features.energy_le_common_max (weight S) (fun a => (weight_pos S a).le) (feature S)
    (feature_nonneg S) (feature_le_one S) _ (sum_features S) μ

theorem energy_dirac (S : DyadicScales X) (x : Config X) :
    Features.energy (weight S) (feature S) (FiniteLaw.pure x) = maxEnergy S :=
  Features.energy_pure (weight S) (feature S) (feature_zero_or_one S) _ (sum_features S) x

abbrev Profile (S : DyadicScales X) (m : ℕ) := Index S → Reference.Grid m

def Compatible (S : DyadicScales X) {m : ℕ} (μ : FiniteLaw (Config X)) (v : Profile S m) : Prop :=
  ∀ a, |moment S μ a - Reference.value (v a)| ≤ Reference.eta m

def diracProfile (S : DyadicScales X) (m : ℕ) (x : Config X) : Profile S m :=
  fun a => if feature S a x = 0 then 0 else Fin.last m

omit [∀ i, Fintype (X i)] in
theorem diracProfile_value (S : DyadicScales X) {m : ℕ} (hm : 0 < m) (x : Config X) (a : Index S) :
    Reference.value (diracProfile S m x a) = feature S a x := by
  rcases feature_zero_or_one S a x with h | h
  · simp [diracProfile, h, Reference.value]
  · simp [diracProfile, h, Reference.value, ne_of_gt hm]

theorem dirac_compatible (S : DyadicScales X) {m : ℕ} (hm : 0 < m) (x : Config X) :
    Compatible S (FiniteLaw.pure x) (diracProfile S m x) := by
  intro a
  rw [diracProfile_value S hm]
  simpa only [moment, FiniteLaw.expect_pure, sub_self, abs_zero] using! (Reference.eta_pos hm).le

end GeneralizedKServer.UpperBound.Moments
