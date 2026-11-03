module

public import UpperBound.CanonicalOffline
public import UpperBound.FiniteMinimax

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Removing the prior: one mixture of original-server policies per horizon -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.PolicyMixture
universe u
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]

theorem exists_full_length_of_prior (s : Config X) (N : ℕ) (B : ℝ)
    (hprior : ∀ q : FiniteLaw (CanonicalOffline.Word X D N), ∃ A : HorizonAlg s D N,
      q.expect (fun w => A.cost w.val (by rw [w.property])) ≤ B * q.expect (fun w => optCost s w.val)) :
    ∃ P : FiniteLaw (HorizonAlg s D N), ∀ w : CanonicalOffline.Word X D N,
      P.expect (fun A => A.cost w.val (by rw [w.property])) ≤ B * optCost s w.val := by
  letI : Nonempty (HorizonAlg s D N) := ⟨(followRequests s).restrict N⟩
  let row (A : HorizonAlg s D N) (w : CanonicalOffline.Word X D N) : ℝ :=
    A.cost w.val (by rw [w.property]) - B * optCost s w.val
  have hrow (q : FiniteLaw (CanonicalOffline.Word X D N)) : ∃ A, q.expect (row A) ≤ 0 := by
    obtain ⟨A, hA⟩ := hprior q
    refine ⟨A, ?_⟩
    change q.expect (fun w => A.cost w.val _ - B * optCost s w.val) ≤ 0
    rw [FiniteLaw.expect_sub, FiniteLaw.expect_mul]
    linarith
  obtain ⟨P, hP⟩ := FiniteMinimax.exists_law row hrow
  refine ⟨P, fun w => ?_⟩
  have h := hP w
  change P.expect (fun A => A.cost w.val _ - B * optCost s w.val) ≤ 0 at h
  rw [FiniteLaw.expect_sub, FiniteLaw.expect_const] at h
  linarith

theorem exists_prefix_of_prior (s : Config X) (N : ℕ) (B : ℝ)
    (hprior : ∀ q : FiniteLaw (CanonicalOffline.Word X D N), ∃ A : HorizonAlg s D N,
      q.expect (fun w => A.cost w.val (by rw [w.property])) ≤ B * q.expect (fun w => optCost s w.val)) :
    ∃ P : FiniteLaw (HorizonAlg s D N), ∀ hist : List (Request X D), hist.length ≤ N →
      P.expect (fun A => algCost A.extend hist) ≤ B * optCost s hist := by
  obtain ⟨P, hP⟩ := exists_full_length_of_prior s N B hprior
  refine ⟨P, ?_⟩
  intro hist hlen
  rcases List.eq_nil_or_concat hist with rfl | ⟨h, r, rfl⟩
  · simp only [algCost, historyCost_nil, FiniteLaw.expect_const, optCost_nil, mul_zero, le_refl]
  · simp only [List.concat_eq_append] at hlen ⊢
    let w : CanonicalOffline.Word X D N := ⟨(h ++ [r]) ++ List.replicate (N - (h ++ [r]).length) r, by
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen ⊢
      omega⟩
    have hcost := P.expect_mono (fun A => algCost_prefix A.extend (h ++ [r]) (List.replicate (N - (h ++ [r]).length) r))
    have hb := hP w
    have hopt : optCost s w.val = optCost s (h ++ [r]) := optCost_padLast s h r _
    exact hcost.trans (by simpa only [HorizonAlg.cost, hopt] using! hb)


theorem exists_full_length (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ) :
    ∃ P : FiniteLaw (HorizonAlg s D N), ∀ w : CanonicalOffline.Word X D N,
      P.expect (fun A => A.cost w.val (by rw [w.property])) ≤ Constants.C_B k D * optCost s w.val :=
  exists_full_length_of_prior s N _ (CanonicalOffline.prior_policy hk hD s N)

theorem exists_prefix (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ) :
    ∃ P : FiniteLaw (HorizonAlg s D N), ∀ hist : List (Request X D), hist.length ≤ N →
      P.expect (fun A => algCost A.extend hist) ≤ Constants.C_B k D * optCost s hist :=
  exists_prefix_of_prior s N _ (CanonicalOffline.prior_policy hk hD s N)

def law (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ) : FiniteLaw (HorizonAlg s D N) :=
  (exists_prefix hk hD s N).choose

theorem law_bound (hk : 0 < k) (hD : 0 < D) (s : Config X) (N : ℕ)
    (hist : List (Request X D)) (hlen : hist.length ≤ N) :
    (law hk hD s N).expect (fun A => algCost A.extend hist) ≤ Constants.C_B k D * optCost s hist :=
  (exists_prefix hk hD s N).choose_spec hist hlen

end GeneralizedKServer.UpperBound.PolicyMixture
