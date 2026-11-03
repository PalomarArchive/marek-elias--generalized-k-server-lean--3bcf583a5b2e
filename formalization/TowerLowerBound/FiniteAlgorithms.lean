module

public import TowerLowerBound.Optimum

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Algorithms whose domain consists only of histories on the finite spaces.
The extension to full lines agrees on all supported prefixes and therefore has
exactly the same cost there. Unsupported histories use the last request itself.
-/

noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

abbrev SupportedHistory {k : ℕ} (M : Fin k → Finset ℝ) :=
  {σ : List (Request k) // AllRequestsIn M σ}

theorem allRequestsIn_nil {k : ℕ} (M : Fin k → Finset ℝ) : AllRequestsIn M [] := by
  simp [AllRequestsIn]

/-- A deterministic causal algorithm defined only on the finite request spaces.
Its positions also lie in those spaces; arbitrary memory and real coordinates
within the supports are allowed. -/
structure FiniteOnlineAlg {k : ℕ} (M : Fin k → Finset ℝ) where
  pos : SupportedHistory M → Config k
  initial : pos ⟨[], allRequestsIn_nil M⟩ = zeroConfig k
  supported : ∀ hist, InSupport M (pos hist)
  legal : ∀ hist r (hs : AllRequestsIn M (hist ++ [r])),
    Serves (pos ⟨hist ++ [r], hs⟩) r

def FiniteOnlineAlg.cost {k : ℕ} {M : Fin k → Finset ℝ} (A : FiniteOnlineAlg M)
    (σ : List (Request k)) (hs : AllRequestsIn M σ) : ℝ :=
  ∑ t ∈ Finset.range σ.length,
    d1 (A.pos ⟨σ.take t, hs.take t⟩) (A.pos ⟨σ.take (t + 1), hs.take (t + 1)⟩)

def FiniteOnlineAlg.Competitive {k : ℕ} {M : Fin k → Finset ℝ}
    (A : FiniteOnlineAlg M) (c : ℝ) : Prop :=
  ∃ β : ℝ, ∀ σ (hs : AllRequestsIn M σ), ∀ P : Trace σ,
    FeasibleIn M σ P → A.cost σ hs ≤ c * P.cost + β

/-- Once a request leaves the finite support, moving to the last requested
tuple is a legal fallback. The whole history determines which rule is used. -/
def FiniteOnlineAlg.extend {k : ℕ} {M : Fin k → Finset ℝ}
    (A : FiniteOnlineAlg M) (hk : 0 < k) : OnlineAlg k := by
  classical
  exact {
    pos := fun hist => if hs : AllRequestsIn M hist then A.pos ⟨hist, hs⟩
      else hist.getLast?.getD (zeroConfig k)
    initial := by simp only [dif_pos (allRequestsIn_nil M)]; exact A.initial
    legal := by
      intro hist r
      by_cases hs : AllRequestsIn M (hist ++ [r])
      · simp only [dif_pos hs]
        exact A.legal hist r hs
      · simp only [dif_neg hs]
        refine ⟨⟨0, hk⟩, ?_⟩
        simp }

theorem FiniteOnlineAlg.extend_pos {k : ℕ} {M : Fin k → Finset ℝ}
    (A : FiniteOnlineAlg M) (hk : 0 < k) (σ : List (Request k)) (hs : AllRequestsIn M σ) :
    (A.extend hk).pos σ = A.pos ⟨σ, hs⟩ := by
  simp only [FiniteOnlineAlg.extend, dif_pos hs]

theorem FiniteOnlineAlg.extend_cost {k : ℕ} {M : Fin k → Finset ℝ}
    (A : FiniteOnlineAlg M) (hk : 0 < k) (σ : List (Request k)) (hs : AllRequestsIn M σ) :
    algCost (A.extend hk) σ = A.cost σ hs := by
  unfold algCost historyCost FiniteOnlineAlg.cost
  apply Finset.sum_congr rfl
  intro t _
  rw [A.extend_pos hk _ (hs.take t), A.extend_pos hk _ (hs.take (t + 1))]

theorem FiniteOnlineAlg.competitive_iff_extension {k : ℕ} {M : Fin k → Finset ℝ}
    (A : FiniteOnlineAlg M) (hk : 0 < k) (c : ℝ) :
    A.Competitive c ↔ CompetitiveOn M (A.extend hk) c := by
  constructor
  · rintro ⟨β, bound⟩
    refine ⟨β, fun σ hs P hP => ?_⟩
    rw [A.extend_cost hk σ hs]
    exact bound σ hs P hP
  · rintro ⟨β, bound⟩
    refine ⟨β, fun σ hs P hP => ?_⟩
    rw [← A.extend_cost hk σ hs]
    exact bound σ hs P hP

/-- Equivalence with the attained finite-space optimum, for nonnegative ratios. -/
theorem FiniteOnlineAlg.competitive_iff_finiteOptCost {k : ℕ} {M : Fin k → Finset ℝ}
    (A : FiniteOnlineAlg M) (hk : 0 < k) (hzero : ∀ i, 0 ∈ M i) (c : ℝ) (hc : 0 ≤ c) :
    A.Competitive c ↔ ∃ β : ℝ, ∀ σ (hs : AllRequestsIn M σ),
      A.cost σ hs ≤ c * finiteOptCost M σ + β := by
  rw [A.competitive_iff_extension hk,
    competitiveOn_iff_finiteOptCost hk M hzero (A.extend hk) c hc]
  apply exists_congr
  intro β
  apply forall_congr'
  intro σ
  apply forall_congr'
  intro hs
  rw [A.extend_cost hk σ hs]

/-- A simple inhabitant: move every coordinate to the last requested tuple.
This also witnesses that the finite-algorithm quantifier is nonvacuous. -/
def FiniteOnlineAlg.followRequests {k : ℕ} (M : Fin k → Finset ℝ) (hk : 0 < k)
    (hzero : ∀ i, 0 ∈ M i) : FiniteOnlineAlg M where
  pos hist := (requestTrace hist.val).pos (Fin.last hist.val.length)
  initial := by simp [requestTrace]
  supported hist := requestTrace_supported M hzero hist.val hist.property _
  legal hist r hs := by
    have feasible := requestTrace_feasible hk (hist ++ [r])
    have serves := feasible.2 ⟨hist.length, by simp⟩
    have index : (⟨hist.length, by simp⟩ : Fin (hist ++ [r]).length).succ =
        Fin.last (hist ++ [r]).length := by apply Fin.ext; simp
    rw [index] at serves
    simpa using! serves

end GeneralizedKServer.TowerLowerBound
