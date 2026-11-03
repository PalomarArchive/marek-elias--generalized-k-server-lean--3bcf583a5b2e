module

public import TowerLowerBound.Scales

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Finite helper supports, diameter budgets, tracking corrections, and a fixed
positive lower bound for every nonzero helper movement. -/

noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

def helperEmbed {d h η} (S : Scales d h η) (a : Label d) : Config d :=
  fun i => digitEmbed (S.Λ : ℝ) (S.δ i) (labelCoord a i)

def helperSpan {d h η} (S : Scales d h η) : ℝ := ∑ i, S.diameter i

def helperSupport {d h η} (S : Scales d h η) (i : Fin d) : Finset ℝ :=
  Finset.univ.image (digitEmbed (n := N i.val) (S.Λ : ℝ) (S.δ i))

theorem helperEmbed_supported {d h η} (S : Scales d h η) (a : Label d) :
    InSupport (helperSupport S) (helperEmbed S a) := by
  intro i
  exact Finset.mem_image.mpr ⟨labelCoord a i, Finset.mem_univ _, rfl⟩

theorem helperSupport_card {d h η} (S : Scales d h η) (i : Fin d) :
    (helperSupport S i).card = 2 ^ N i.val := by
  rw [helperSupport, Finset.card_image_of_injective _
    (digitEmbed_injective (S.Λ : ℝ) (S.δ i) S.base_ge (S.δ_pos i))]
  simpa only [Finset.card_univ] using! bits_card (N i.val)

@[simp] theorem helperEmbed_zero {d h η} (S : Scales d h η) :
    helperEmbed S (labelZero d) = zeroConfig d := by
  funext i
  simp [helperEmbed, zeroConfig]

theorem helperEmbed_injective {d h η} (S : Scales d h η) : Function.Injective (helperEmbed S) := by
  intro a b heq
  apply label_ext
  intro i
  exact digitEmbed_injective _ _ S.base_ge (S.δ_pos i) (congrFun heq i)

theorem helper_distance_bound {d h η} (S : Scales d h η) (a b : Label d) :
    d1 (helperEmbed S a) (helperEmbed S b) ≤ helperSpan S := by
  apply Finset.sum_le_sum
  intro i _
  exact digitEmbed_diameter _ _ (by have := S.base_ge; linarith) (S.δ_pos i).le _ _

theorem helperSpan_nonneg {d h η} (S : Scales d h η) : 0 ≤ helperSpan S := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (S.δ_pos i).le
    (digitWidth_pos (S.Λ : ℝ) (by have := S.base_ge; linarith) _ (N_pos i.val)).le

theorem helperSpan_total {d h η} (S : Scales d h η) : (h : ℝ) * helperSpan S = η := S.total

theorem d1_coord_le {d : ℕ} (x y : Config d) (i : Fin d) : |x i - y i| ≤ d1 x y := by
  exact Finset.single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem pow_ge_one (L : ℝ) (hL : 1 ≤ L) (n : ℕ) : 1 ≤ L ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; nlinarith

theorem correction_arithmetic (L δ η h w θ R : ℝ)
    (hL : 3 ≤ L) (hδ : 0 < δ) (hη : 0 < η) (hh : 0 < h) (hw : 1 ≤ w)
    (separation : 2 * h ≤ η * (L - 2))
    (hierarchy : R ≤ η / (2 * h) * δ * (L - 2) / (L - 1))
    (lower : δ * w * (L - 2) / (L - 1) ≤ θ) :
    δ * w / (L - 1) + R ≤ η / h * θ := by
  have h1 : 0 < L - 1 := by linarith
  have h2 : 0 < L - 2 := by linarith
  let u := δ * w / (L - 1)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have low : u * (L - 2) ≤ θ := by convert lower using 1; dsimp [u]; ring
  have sep := mul_le_mul_of_nonneg_right separation hu
  have scaled := mul_le_mul_of_nonneg_left low hη.le
  have cancel : (η / (2 * h) * θ) * (2 * h) = η * θ := by field_simp
  have fine : u ≤ η / (2 * h) * θ := by nlinarith
  have baseLow : δ * (L - 2) / (L - 1) ≤ θ := by
    have coeff : 0 ≤ δ * (L - 2) / (L - 1) := by positivity
    have := mul_le_mul_of_nonneg_right hw coeff
    have heq : w * (δ * (L - 2) / (L - 1)) = δ * w * (L - 2) / (L - 1) := by ring
    rw [heq] at this
    linarith
  have coarse : R ≤ η / (2 * h) * θ := by
    exact hierarchy.trans (by convert mul_le_mul_of_nonneg_left baseLow (by positivity : 0 ≤ η / (2 * h)) using 1; ring)
  have twice : η / (2 * h) * θ + η / (2 * h) * θ = η / h * θ := by ring
  change u + R ≤ _
  rw [← twice]
  exact add_le_add fine coarse

theorem helper_correction_bound {d h η} (S : Scales d h η) (hh : 0 < h) (hη : 0 < η)
    (a a' b : Label d) (i : Fin d)
    (unchanged : ∀ j : Fin d, j ≠ i → labelCoord a j = labelCoord a' j)
    (hxy : labelCoord a i ≠ labelCoord a' i) :
    d1 (helperEmbed S (phi a b)) (helperEmbed S (phi a' b)) ≤
      η / (h : ℝ) * |helperEmbed S a i - helperEmbed S a' i| := by
  let s := topDiff (labelCoord a i) (labelCoord a' i) hxy
  have stable := phi_topDiff_stable a a' b i unchanged hxy
  let fine := S.δ i * (S.Λ : ℝ) ^ s.val / ((S.Λ : ℝ) - 1)
  have bound : d1 (helperEmbed S (phi a b)) (helperEmbed S (phi a' b)) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), S.diameter j) + fine := by
    calc
      _ ≤ ∑ j : Fin d, ((if j < i then S.diameter j else 0) + (if j = i then fine else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        rcases lt_trichotomy j i with hj | hj | hj
        · simpa [hj, ne_of_lt hj] using!
            digitEmbed_diameter (S.Λ : ℝ) (S.δ j) (by have := S.base_ge; linarith) (S.δ_pos j).le
              (labelCoord (phi a b) j) (labelCoord (phi a' b) j)
        · subst j
          simpa only [lt_self_iff_false, if_false, if_true, zero_add] using!
            (embed_fine_bound (S.Λ : ℝ) (S.δ i) S.base_ge (S.δ_pos i) _ _ s stable.2).2.le
        · have same := stable.1 j hj
          simp [helperEmbed, same, not_lt_of_ge hj.le, ne_of_gt hj]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_filter]
  have lower := (embed_distance_bounds (S.Λ : ℝ) (S.δ i) S.base_ge (S.δ_pos i)
    (labelCoord a i) (labelCoord a' i) hxy).1
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have numerical := correction_arithmetic (S.Λ : ℝ) (S.δ i) η (h : ℝ)
    ((S.Λ : ℝ) ^ s.val) (|helperEmbed S a i - helperEmbed S a' i|)
    (∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), S.diameter j)
    S.base_ge (S.δ_pos i) hη hhR (pow_ge_one _ (by have := S.base_ge; linarith) _) S.separation
    (S.hierarchy i) lower
  exact bound.trans (by simpa only [fine, add_comm] using! numerical)

theorem helper_request_correction {d h η} (S : Scales d h η) (hh : 0 < h) (hη : 0 < η)
    (a b : Label d) (i : Fin d) :
    let a' := labelUpdate a i (labelCoord (request a) i)
    d1 (helperEmbed S (phi a b)) (helperEmbed S (phi a' b)) ≤
      η / (h : ℝ) * d1 (helperEmbed S a) (helperEmbed S a') := by
  have ne : labelCoord a i ≠ labelCoord (labelUpdate a i (labelCoord (request a) i)) i := by
    rw [labelCoord_update_same]; exact Ne.symm (request_ne a i)
  have hcorr := helper_correction_bound S hh hη a (labelUpdate a i (labelCoord (request a) i)) b i
    (fun j hj => (labelCoord_update_ne a i _ j hj).symm) ne
  exact hcorr.trans (mul_le_mul_of_nonneg_left (d1_coord_le _ _ i) (by positivity))

def Scales.moveFloorSet {d h η} (S : Scales d h η) : Finset ℝ := by
  classical
  exact insert 1 (Finset.univ.image (fun i : Fin d => S.δ i * ((S.Λ : ℝ) - 2) / ((S.Λ : ℝ) - 1)))

def Scales.moveFloor {d h η} (S : Scales d h η) : ℝ := by
  classical
  exact S.moveFloorSet.min' (by simp [Scales.moveFloorSet])

theorem Scales.moveFloor_pos {d h η} (S : Scales d h η) : 0 < S.moveFloor := by
  classical
  have hm : S.moveFloor ∈ S.moveFloorSet := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hm with hm | hm
  · rw [hm]; norm_num
  · obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hm
    rw [← heq]
    have := S.base_ge
    exact div_pos (mul_pos (S.δ_pos i) (by linarith)) (by linarith)

theorem Scales.moveFloor_le_one {d h η} (S : Scales d h η) : S.moveFloor ≤ 1 := by
  classical
  exact Finset.min'_le _ _ (by simp [Scales.moveFloorSet])

theorem Scales.moveFloor_le_coord {d h η} (S : Scales d h η) (i : Fin d) :
    S.moveFloor ≤ S.δ i * ((S.Λ : ℝ) - 2) / ((S.Λ : ℝ) - 1) := by
  classical
  apply Finset.min'_le
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem helper_move_lower {d h η} (S : Scales d h η) (a a' : Label d) (i : Fin d)
    (hxy : labelCoord a i ≠ labelCoord a' i) : S.moveFloor ≤ d1 (helperEmbed S a) (helperEmbed S a') := by
  have lower := (embed_distance_bounds (S.Λ : ℝ) (S.δ i) S.base_ge (S.δ_pos i) _ _ hxy).1
  have hw := pow_ge_one (S.Λ : ℝ) (by have := S.base_ge; linarith) (topDiff _ _ hxy).val
  have coeff : 0 ≤ S.δ i * ((S.Λ : ℝ) - 2) / ((S.Λ : ℝ) - 1) := by
    have := S.base_ge
    exact div_nonneg (mul_nonneg (S.δ_pos i).le (by linarith)) (by linarith)
  have mul := mul_le_mul_of_nonneg_right hw coeff
  have heq : (S.Λ : ℝ) ^ (topDiff _ _ hxy).val *
      (S.δ i * ((S.Λ : ℝ) - 2) / ((S.Λ : ℝ) - 1)) =
      S.δ i * (S.Λ : ℝ) ^ (topDiff _ _ hxy).val * ((S.Λ : ℝ) - 2) / ((S.Λ : ℝ) - 1) := by ring
  rw [heq] at mul
  have base : S.δ i * ((S.Λ : ℝ) - 2) / ((S.Λ : ℝ) - 1) ≤
      |helperEmbed S a i - helperEmbed S a' i| := by
    have hm : S.δ i * ((S.Λ : ℝ) - 2) / ((S.Λ : ℝ) - 1) ≤
        S.δ i * (S.Λ : ℝ) ^ (topDiff _ _ hxy).val * ((S.Λ : ℝ) - 2) / ((S.Λ : ℝ) - 1) := by
      simpa only [one_mul] using! mul
    exact hm.trans lower
  exact (S.moveFloor_le_coord i).trans (base.trans (d1_coord_le _ _ i))

end GeneralizedKServer.TowerLowerBound
