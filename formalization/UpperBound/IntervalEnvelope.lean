module

public import UpperBound.IntervalBreakpoints
public import UpperBound.RankConvolution

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # The ordered-cap interval envelope, Lemma 6.1 and Corollary 6.2 -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.IntervalPolynomial

/-- The convolution envelope for arbitrary positive ordered caps and endpoints.
`rankIntegral` is the actual interval integral, not an assumed step-function contract. -/
theorem ordered_cap_envelope {M : ℕ} (c α : ℕ → ℝ)
    (hc : Antitone c) (hc0 : ∀ i, 0 ≤ c i) (hα : Antitone α) (hα0 : ∀ i, 0 ≤ α i)
    (z s : Fin M → ℝ) (hz : ∀ i, 0 < z i) (hzm : Monotone z)
    (hs0 : ∀ i, 0 ≤ s i) (hsz : ∀ i, s i ≤ z i)
    (C : ℝ) (hC : ∀ r ≤ M, (∑ j ∈ Finset.range r, c j * α (r - 1 - j)) ≤ C) :
    (∑ i, c i.val / z i * rankIntegral α s i) ≤ C := by
  obtain ⟨N, t, a, b, ht0, htm, htp, ha, hb, hs, hz'⟩ := exists_breakpoints z s hz hzm hs0 hsz
  have hsfun : s = fun i => t (a i) := funext hs
  rw [hsfun]
  have hri (i : Fin M) : rankIntegral α (fun j => t (a j)) i = gridIntegral (N := N) α t a i :=
    rankIntegral_eq_grid α t ht0 htm a (fun j => by have := ha j; have := (b j).isLt; omega) i
  simp only [hri, hz']
  exact grid_envelope c α hc hc0 hα hα0 t ht0 htm htp a b ha hb C hC

theorem reciprocal_rank_envelope {M : ℕ} (z s : Fin M → ℝ)
    (hz : ∀ i, 0 < z i) (hzm : Monotone z) (hs0 : ∀ i, 0 ≤ s i) (hsz : ∀ i, s i ≤ z i) :
    (∑ i, TrackerWeights.alpha i.val / z i * rankIntegral TrackerWeights.alpha s i) ≤ 4 :=
  ordered_cap_envelope TrackerWeights.alpha TrackerWeights.alpha
    TrackerWeights.alpha_antitone (fun i => (TrackerWeights.alpha_pos i).le)
    TrackerWeights.alpha_antitone (fun i => (TrackerWeights.alpha_pos i).le)
    z s hz hzm hs0 hsz 4 (fun r _ => TrackerWeights.convolution_le_four r)

/-- The literal finite maximum in Lemma 6.1 (ranks are zero-indexed internally). -/
theorem ordered_cap_max_envelope {M : ℕ} (hM : 0 < M) (c α : ℕ → ℝ)
    (hc : Antitone c) (hc0 : ∀ i, 0 ≤ c i) (hα : Antitone α) (hα0 : ∀ i, 0 ≤ α i)
    (z s : Fin M → ℝ) (hz : ∀ i, 0 < z i) (hzm : Monotone z)
    (hs0 : ∀ i, 0 ≤ s i) (hsz : ∀ i, s i ≤ z i) :
    (∑ i, c i.val / z i * rankIntegral α s i) ≤
      (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM)
        (fun r => ∑ j ∈ Finset.range r, c j * α (r - 1 - j)) := by
  apply ordered_cap_envelope c α hc hc0 hα hα0 z s hz hzm hs0 hsz
  intro r hr
  by_cases hp : 0 < r
  · exact Finset.le_sup' (fun r => ∑ j ∈ Finset.range r, c j * α (r - 1 - j))
      (Finset.mem_Icc.mpr ⟨hp, hr⟩)
  · have he : r = 0 := by omega
    subst r
    simp only [Finset.range_zero, Finset.sum_empty]
    apply le_trans (show (0 : ℝ) ≤ ∑ j ∈ Finset.range 1, c j * α (1 - 1 - j) from
      Finset.sum_nonneg (fun j _ => mul_nonneg (hc0 j) (hα0 _)))
    exact Finset.le_sup' (fun r => ∑ j ∈ Finset.range r, c j * α (r - 1 - j))
      (show 1 ∈ Finset.Icc 1 M from Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)

/-- A finite list of ranks is extended by zero only beyond its last rank. -/
def extendWeights {M : ℕ} (w : Fin M → ℝ) (n : ℕ) : ℝ :=
  if h : n < M then w ⟨n, h⟩ else 0

theorem extendWeights_nonneg {M : ℕ} (w : Fin M → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    0 ≤ extendWeights w n := by unfold extendWeights; split <;> simp_all

theorem extendWeights_antitone {M : ℕ} (w : Fin M → ℝ) (hw : Antitone w) (h0 : ∀ i, 0 ≤ w i) :
    Antitone (extendWeights w) := by
  intro i j hij
  by_cases hj : j < M
  · have hi : i < M := lt_of_le_of_lt hij hj
    simpa only [extendWeights, dif_pos hi, dif_pos hj] using! hw (show (⟨i, hi⟩ : Fin M) ≤ ⟨j, hj⟩ from hij)
  · simp only [extendWeights, dif_neg hj]
    split
    · exact h0 _
    · exact le_rfl

/-- Lemma 6.1 for finite weight arrays, with no hypotheses on unused ranks. -/
theorem finite_ordered_cap_envelope {M : ℕ} (hM : 0 < M) (c α : Fin M → ℝ)
    (hc : Antitone c) (hc0 : ∀ i, 0 ≤ c i) (hα : Antitone α) (hα0 : ∀ i, 0 ≤ α i)
    (z s : Fin M → ℝ) (hz : ∀ i, 0 < z i) (hzm : Monotone z)
    (hs0 : ∀ i, 0 ≤ s i) (hsz : ∀ i, s i ≤ z i) :
    (∑ i, c i / z i * rankIntegral (extendWeights α) s i) ≤
      (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM)
        (fun r => ∑ j ∈ Finset.range r, extendWeights c j * extendWeights α (r - 1 - j)) := by
  have h := ordered_cap_max_envelope hM (extendWeights c) (extendWeights α)
    (extendWeights_antitone c hc hc0) (extendWeights_nonneg c hc0)
    (extendWeights_antitone α hα hα0) (extendWeights_nonneg α hα0) z s hz hzm hs0 hsz
  simpa only [extendWeights, dif_pos (Fin.isLt _)] using! h

end GeneralizedKServer.UpperBound.IntervalPolynomial
