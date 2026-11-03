module

public import TowerLowerBound.Lazification

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# The finite arithmetic interface the construction must deliver

Only finite request lists and finitely many comparison traces are used. No
termination of an adversarial block or infinite-run convergence is assumed.
-/

noncomputable section

open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

/-- A certificate at every length. The sequence and comparisons can depend on
the algorithm and the length. The constants are parameters, not history-dependent
witnesses. Consistency between the lists at different lengths is not needed by
the numerical implication. `MicroInteraction.lean` supplies consistent prefixes
of one causal interaction. -/
def FinitePrefixCertificate {k : ℕ} (A : OnlineAlg k) (M : Fin k → Finset ℝ)
    (h : ℕ) (η C ν : ℝ) : Prop :=
  ∀ n : ℕ, ∃ (σ : List (Request k)) (P : Fin h → Trace σ),
    σ.length = n ∧ AllRequestsIn M σ ∧
    (n : ℝ) * ν ≤ algCost A σ ∧
    (∀ ℓ, FeasibleIn M σ (P ℓ)) ∧
    (∑ ℓ, (P ℓ).cost) ≤ (1 + η) * algCost A σ + C

theorem finite_average {h : ℕ} (hh : 0 < h) (f : Fin h → ℝ) (B : ℝ)
    (hsum : (∑ ℓ, f ℓ) ≤ B) : ∃ ℓ, f ℓ ≤ B / (h : ℝ) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hconst : (∑ _ℓ : Fin h, B / (h : ℝ)) = B := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hs : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, by simp⟩
  obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_le_of_sum_le hs (hsum.trans_eq hconst.symm)
  exact ⟨ℓ, hℓ⟩

/-- The reusable certificate-to-witness implication. In particular, the additive
constant `β` is arbitrary and may be chosen after the algorithm and supports. -/
theorem finite_prefix_certificate_defeats_competitive {k h : ℕ}
    {A : OnlineAlg k} {M : Fin k → Finset ℝ} {η C ν c : ℝ}
    (hh : 0 < h) (hν : 0 < ν)
    (certificate : FinitePrefixCertificate A M h η C ν)
    (hc : 0 ≤ c) (hgap : c * (1 + η) < (h : ℝ)) (β : ℝ) :
    ∃ (σ : List (Request k)) (P : Trace σ),
      AllRequestsIn M σ ∧ FeasibleIn M σ P ∧
      c * P.cost + β < algCost A σ := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  let δ : ℝ := (h : ℝ) - c * (1 + η)
  have hδ : 0 < δ := sub_pos.mpr hgap
  obtain ⟨n, hn⟩ := exists_nat_gt ((c * C + (h : ℝ) * β) / (δ * ν))
  have hlarge : c * C + (h : ℝ) * β < (n : ℝ) * (δ * ν) :=
    (div_lt_iff₀ (mul_pos hδ hν)).mp hn
  obtain ⟨σ, P, _, hs, growth, feasible, bound⟩ := certificate n
  obtain ⟨ℓ, hℓ⟩ := finite_average hh (fun ℓ => (P ℓ).cost) _ bound
  have hp : (h : ℝ) * (P ℓ).cost ≤ (1 + η) * algCost A σ + C := by
    have := (le_div_iff₀ hhR).mp hℓ
    nlinarith
  have hg := mul_le_mul_of_nonneg_left growth hδ.le
  have hscaled := mul_le_mul_of_nonneg_left hp hc
  refine ⟨σ, P ℓ, hs, feasible ℓ, ?_⟩
  have result : (h : ℝ) * (c * (P ℓ).cost + β) < (h : ℝ) * algCost A σ := by
    dsimp [δ] at hlarge hg
    nlinarith
  exact (mul_lt_mul_iff_right₀ hhR).mp result

theorem not_competitive_of_certificate {k h : ℕ}
    {A : OnlineAlg k} {M : Fin k → Finset ℝ} {η C ν c : ℝ}
    (hh : 0 < h) (hν : 0 < ν)
    (certificate : FinitePrefixCertificate A M h η C ν)
    (hc : 0 ≤ c) (hgap : c * (1 + η) < (h : ℝ)) : ¬ Competitive A c := by
  rintro ⟨β, guarantee⟩
  obtain ⟨σ, P, _, hP, bad⟩ :=
    finite_prefix_certificate_defeats_competitive hh hν certificate hc hgap β
  exact (not_lt_of_ge (guarantee σ P hP.1)) bad

/-- The same supported offline witness defeats the original, possibly nonlazy,
full-line algorithm. -/
theorem lazy_certificate_defeats_original {k h : ℕ}
    {A : OnlineAlg k} {M : Fin k → Finset ℝ} {η C ν c : ℝ}
    (hh : 0 < h) (hν : 0 < ν)
    (certificate : FinitePrefixCertificate (lazify A) M h η C ν)
    (hc : 0 ≤ c) (hgap : c * (1 + η) < (h : ℝ)) (β : ℝ) :
    ∃ (σ : List (Request k)) (P : Trace σ),
      AllRequestsIn M σ ∧ FeasibleIn M σ P ∧ c * P.cost + β < algCost A σ := by
  obtain ⟨σ, P, hs, hP, bad⟩ :=
    finite_prefix_certificate_defeats_competitive hh hν certificate hc hgap β
  exact ⟨σ, P, hs, hP, bad.trans_le (lazify_cost_le A σ)⟩

end GeneralizedKServer.TowerLowerBound
