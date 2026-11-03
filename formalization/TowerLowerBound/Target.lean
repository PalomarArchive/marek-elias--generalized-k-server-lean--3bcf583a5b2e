module

public import TowerLowerBound.Certificate
public import TowerLowerBound.Counts

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Exact target (F), and the abstract certificate implication

`FiniteSupportLowerBound` records the target proposition. The abstract theorem
below is conditional on certificates; `LowerBound.lean` instantiates it with the
constructed certificates and proves the public theorem without that hypothesis.
-/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

/-- Statement (F), with the supports fixed before `A`, `c`, and `β`.
The public theorem establishes this proposition for `2 ≤ k` and `0 < ε`.
There is no claim at equality, or that one support works for all positive `ε`. -/
def FiniteSupportLowerBound (k : ℕ) (ε : ℝ) : Prop :=
  ∃ M : Fin k → Finset ℝ, (∀ i, 0 ∈ M i) ∧
    ∀ (A : OnlineAlg k) (c β : ℝ), 0 ≤ c → c < (H k : ℝ) / (1 + ε) →
      ∃ (σ : List (Request k)) (P : Trace σ),
        AllRequestsIn M σ ∧ FeasibleIn M σ P ∧ c * P.cost + β < algCost A σ

/-- A uniform construction contract: every geometric constant, including `C` and
`ν`, is chosen before the algorithm. The interaction itself may depend on `A`. -/
def UniformLazyCertificates (k : ℕ) (ε : ℝ) : Prop :=
  ∃ (M : Fin k → Finset ℝ) (η C ν : ℝ),
    (∀ i, 0 ∈ M i) ∧ 0 ≤ η ∧ η ≤ ε ∧ 0 < ν ∧
    ∀ A : OnlineAlg k, FinitePrefixCertificate (lazify A) M (H k) η C ν

theorem uniform_certificates_imply_finite_support_lower_bound {k : ℕ} {ε : ℝ}
    (hε : 0 < ε) (construction : UniformLazyCertificates k ε) :
    FiniteSupportLowerBound k ε := by
  obtain ⟨M, η, C, ν, hzero, _, hη, hν, certificates⟩ := construction
  refine ⟨M, hzero, ?_⟩
  intro A c β hc hratio
  have hratio' : c * (1 + ε) < (H k : ℝ) :=
    (lt_div_iff₀ (by linarith : 0 < 1 + ε)).mp hratio
  have hgap : c * (1 + η) < (H k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hη hc
    nlinarith
  exact lazy_certificate_defeats_original (H_pos k) hν (certificates A) hc hgap β

theorem finite_support_target_not_competitive {k : ℕ} {ε : ℝ}
    (target : FiniteSupportLowerBound k ε) (A : OnlineAlg k) (c : ℝ)
    (hc : 0 ≤ c) (hratio : c < (H k : ℝ) / (1 + ε)) : ¬ Competitive A c := by
  rintro ⟨β, guarantee⟩
  obtain ⟨_, _, defeats⟩ := target
  obtain ⟨σ, P, _, hP, bad⟩ := defeats A c β hc hratio
  exact (not_lt_of_ge (guarantee σ P hP.1)) bad

end GeneralizedKServer.TowerLowerBound
