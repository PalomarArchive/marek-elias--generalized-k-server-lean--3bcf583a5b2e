module

public import UpperBound.Moments
public import UpperBound.WeightedProfiles
public import UpperBound.RetainedCategories
public import UpperBound.Constants

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Geometry and category laws of the concrete reference profiles -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators NNReal
namespace GeneralizedKServer.UpperBound.Moments
universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]
variable [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)]

def nnWeight (S : DyadicScales X) (a : Index S) : ℝ≥0 := ⟨weight S a, (weight_pos S a).le⟩
def distance (S : DyadicScales X) {m : ℕ} (v w : Profile S m) : ℝ :=
  WeightedProfiles.distance (nnWeight S) v w
def profileMetric (S : DyadicScales X) (m : ℕ) : MetricSpace (Profile S m) :=
  WeightedProfiles.metric (nnWeight S) (fun a => weight_pos S a) m
theorem profile_ultrametric (S : DyadicScales X) (m : ℕ) :
    @IsUltrametricDist (Profile S m) (profileMetric S m).toDist := by
  letI := profileMetric S m
  exact ⟨WeightedProfiles.triangle_max (nnWeight S)⟩

theorem agree_above (S : DyadicScales X) {m : ℕ} {v w : Profile S m} {a : Index S}
    (h : distance S v w < weight S a) : v a = w a := WeightedProfiles.agree_of_lt _ h

theorem distance_is_scale (S : DyadicScales X) {m : ℕ} (v w : Profile S m)
    (h : 0 < distance S v w) : ∃ j : S.Level, distance S v w = S.radius j := by
  obtain ⟨a, ha⟩ := WeightedProfiles.exists_weight_of_pos (nnWeight S) v w h
  exact ⟨a.1, ha⟩

theorem moment_close_at_scale (S : DyadicScales X) {m : ℕ} {v w : Profile S m}
    {μ ν : FiniteLaw (Config X)} (hv : Compatible S μ v) (hw : Compatible S ν w)
    (j : S.Level) (hj : distance S v w < S.radius j) (p : PartialMoments.NonemptyPin (Balls S j)) :
    |moment S μ ⟨j, p⟩ - moment S ν ⟨j, p⟩| ≤ 2 * Reference.eta m := by
  have he : v ⟨j, p⟩ = w ⟨j, p⟩ := agree_above S hj
  have h := hv ⟨j, p⟩
  rw [he] at h
  have h' := hw ⟨j, p⟩
  have ht := abs_sub_le (moment S μ ⟨j, p⟩) (Reference.value (w ⟨j, p⟩)) (moment S ν ⟨j, p⟩)
  rw [abs_sub_comm (Reference.value _)] at ht
  linarith

def categories (S : DyadicScales X) (j : S.Level) (B : ∀ i, Finset (Balls S j i))
    (x : Config X) : CategoryMoments.Pattern (fun i => B i) :=
  RetainedCategories.pattern B (ballConfig S j x)

theorem category_variation (S : DyadicScales X) {m : ℕ} {v w : Profile S m}
    {μ ν : FiniteLaw (Config X)} (hv : Compatible S μ v) (hw : Compatible S ν w)
    (j : S.Level) (hj : distance S v w < S.radius j) (B : ∀ i, Finset (Balls S j i)) :
    (μ.map (categories S j B)).totalVariation (ν.map (categories S j B)) ≤
      Reference.eta m * ((∏ i, (1 + 2 * (B i).card : ℝ)) - 1) := by
  have h := RetainedCategories.variation_le B (μ.map (ballConfig S j)) (ν.map (ballConfig S j))
    (Reference.eta m) (fun p => by
      simpa only [FiniteLaw.expect_map] using! moment_close_at_scale S hv hw j hj p)
  simpa only [FiniteLaw.map_map, categories, Function.comp_def] using! h

omit [∀ i, IsUltrametricDist (X i)] [∀ i, Fintype (X i)] in
/-- A radius used by the source hierarchy either has an exact stored successor,
or is above every target distance. At zero use the finest singleton partition. -/
theorem radius_cut (S : DyadicScales X) (R : ℝ) (hR : R = 0 ∨ ∃ j : S.Level, R = S.radius j) :
    (∀ i (x y : X i), dist x y ≤ 2 * R) ∨
      ∃ j : S.Level, R < S.radius j ∧
        ∀ i (x y : X i), dist x y ≤ S.radius j ↔ dist x y ≤ 2 * R := by
  rcases hR with rfl | ⟨j, rfl⟩
  · right
    refine ⟨S.first, S.radius_pos _, ?_⟩
    intro i x y
    simp only [S.fine_iff, mul_zero, dist_le_zero]
  · by_cases ht : (j : ℤ) + 1 ≤ S.hi
    · right
      let t : S.Level := ⟨(j : ℤ) + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp j.property).1; omega, ht⟩⟩
      have he : S.radius t = 2 * S.radius j := DyadicScales.twice_radius j
      exact ⟨t, by rw [he]; linarith [S.radius_pos j], fun _ _ _ => by rw [he]⟩
    · left
      have he : (j : ℤ) = S.hi := by have := (Finset.mem_Icc.mp j.property).2; omega
      intro i x y
      have h := S.coarse i x y
      change dist x y ≤ 2 * (2 : ℝ) ^ (j : ℤ)
      rw [he]
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) S.hi]

end GeneralizedKServer.UpperBound.Moments
