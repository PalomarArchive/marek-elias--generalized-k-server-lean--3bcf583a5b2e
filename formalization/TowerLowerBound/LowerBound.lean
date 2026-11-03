module

public import TowerLowerBound.MicroInteraction
public import TowerLowerBound.Target
public import TowerLowerBound.FiniteAlgorithms
public import TowerLowerBound.TowerGrowth

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Public lower bounds for deterministic generalized k-server

All construction hypotheses are discharged here. The finite supports precede
the algorithm, competitive ratio, and additive constant. Finite-space algorithms
are extended to full lines with identical supported-history costs. The full-line
threshold is `H k`; the height-`k` consequence applies when `3 ≤ k`.
-/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

/-- Instantiate the uniform contract with `η = min ε 1` and the actual outer
adversary, scales, and micro-interaction from Milestones 2--4. -/
theorem uniform_lazy_certificates (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    UniformLazyCertificates k ε := by
  cases k with
  | zero => omega
  | succ d =>
    let η := min ε 1
    have hη : 0 < η := lt_min hε zero_lt_one
    obtain ⟨M, C, ν, hzero, hν, certificates⟩ :=
      exists_lifted_prefix_certificates d (by omega) η hη
    refine ⟨M, η, C, ν, hzero, hη.le, min_le_left ε 1, hν, ?_⟩
    intro A
    simpa only [H, Nat.add_sub_cancel] using! certificates (lazify A) (lazify_isLazy A)

/-- Statement (F). The supports depend only on `k, ε`; the sequence and feasible
offline witness may depend on `A, c, β`. The original algorithm may leave the
supports, and the additive constant is arbitrary. -/
theorem finite_support_lower_bound (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Fin k → Finset ℝ, (∀ i, 0 ∈ M i) ∧
      ∀ (A : OnlineAlg k) (c β : ℝ), 0 ≤ c → c < (H k : ℝ) / (1 + ε) →
        ∃ (σ : List (Request k)) (P : Trace σ),
          AllRequestsIn M σ ∧ FeasibleIn M σ P ∧ c * P.cost + β < algCost A σ :=
  uniform_certificates_imply_finite_support_lower_bound hε
    (uniform_lazy_certificates k hk ε hε)

/-- Supported requests defeat every full-line algorithm even when its benchmark
is the optimum constrained to the finite spaces. -/
theorem finite_support_not_competitive (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Fin k → Finset ℝ, (∀ i, 0 ∈ M i) ∧
      ∀ (A : OnlineAlg k) (c : ℝ), 0 ≤ c → c < (H k : ℝ) / (1 + ε) →
        ¬ CompetitiveOn M A c := by
  obtain ⟨M, hzero, defeats⟩ := finite_support_lower_bound k hk ε hε
  refine ⟨M, hzero, ?_⟩
  intro A c hc hratio
  rintro ⟨β, guarantee⟩
  obtain ⟨σ, P, hs, hP, bad⟩ := defeats A c β hc hratio
  exact (not_lt_of_ge (guarantee σ hs P hP)) bad

/-- The finite-metric corollary, for algorithms originally defined only on
the finite spaces `M i` with distance `|x-y|`. -/
theorem finite_metric_lower_bound (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Fin k → Finset ℝ, (∀ i, 0 ∈ M i) ∧
      ∀ (A : FiniteOnlineAlg M) (c : ℝ), 0 ≤ c → c < (H k : ℝ) / (1 + ε) →
        ¬ A.Competitive c := by
  obtain ⟨M, hzero, defeats⟩ := finite_support_not_competitive k hk ε hε
  refine ⟨M, hzero, ?_⟩
  intro A c hc hratio guarantee
  exact defeats (A.extend (by omega)) c hc hratio
    ((A.competitive_iff_extension (by omega) c).mp guarantee)

/-- The same finite-metric lower bound in the manuscript's attained-OPT form. -/
theorem finite_metric_opt_lower_bound (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Fin k → Finset ℝ, (∀ i, 0 ∈ M i) ∧
      ∀ (A : FiniteOnlineAlg M) (c : ℝ), 0 ≤ c → c < (H k : ℝ) / (1 + ε) →
        ¬ (∃ β : ℝ, ∀ σ (hs : AllRequestsIn M σ),
          A.cost σ hs ≤ c * finiteOptCost M σ + β) := by
  obtain ⟨M, hzero, defeats⟩ := finite_metric_lower_bound k hk ε hε
  refine ⟨M, hzero, ?_⟩
  intro A c hc hratio guarantee
  exact defeats A c hc hratio
    ((A.competitive_iff_finiteOptCost (by omega) hzero c hc).mpr guarantee)

private theorem exists_positive_slack (c h : ℝ) (hc : 0 ≤ c) (hgap : c < h) :
    ∃ ε : ℝ, 0 < ε ∧ c < h / (1 + ε) := by
  let ε := (h - c) / (2 * (c + 1))
  have hd : 0 < 2 * (c + 1) := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) hd
  have cancel : ε * (2 * (c + 1)) = h - c := div_mul_cancel₀ _ (ne_of_gt hd)
  refine ⟨ε, hε, (lt_div_iff₀ (by linarith : 0 < 1 + ε)).mpr ?_⟩
  nlinarith [mul_nonneg hc hε.le]

/-- Full lines: every deterministic algorithm fails for every `0 ≤ c < H k`.
The finite support used to defeat it may depend on the gap below `H k`. -/
theorem full_line_H_lower_bound (k : ℕ) (hk : 2 ≤ k) (A : OnlineAlg k)
    (c : ℝ) (hc : 0 ≤ c) (hgap : c < (H k : ℝ)) : ¬ Competitive A c := by
  obtain ⟨ε, hε, hratio⟩ := exists_positive_slack c (H k : ℝ) hc hgap
  exact finite_support_target_not_competitive (finite_support_lower_bound k hk ε hε) A c hc hratio

theorem full_line_H_opt_lower_bound (k : ℕ) (hk : 2 ≤ k) (A : OnlineAlg k)
    (c : ℝ) (hc : 0 ≤ c) (hgap : c < (H k : ℝ)) :
    ¬ (∃ β : ℝ, ∀ σ, algCost A σ ≤ c * optCost σ + β) := by
  intro guarantee
  exact full_line_H_lower_bound k hk A c hc hgap ((competitive_iff_optCost A c hc).mpr guarantee)

/-- Height-`k` lower bound, with the tower convention fixed in `Counts.lean`. -/
theorem full_line_tower_lower_bound (k : ℕ) (hk : 3 ≤ k) (A : OnlineAlg k)
    (c : ℝ) (hc : 0 ≤ c) (hgap : c < (tower k : ℝ)) : ¬ Competitive A c := by
  have growth : (tower k : ℝ) ≤ H k := by exact_mod_cast tower_le_H k hk
  exact full_line_H_lower_bound k (by omega) A c hc (hgap.trans_le growth)

theorem full_line_tower_opt_lower_bound (k : ℕ) (hk : 3 ≤ k) (A : OnlineAlg k)
    (c : ℝ) (hc : 0 ≤ c) (hgap : c < (tower k : ℝ)) :
    ¬ (∃ β : ℝ, ∀ σ, algCost A σ ≤ c * optCost σ + β) := by
  intro guarantee
  exact full_line_tower_lower_bound k hk A c hc hgap ((competitive_iff_optCost A c hc).mpr guarantee)

end GeneralizedKServer.TowerLowerBound
