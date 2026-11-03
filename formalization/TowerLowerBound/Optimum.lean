module

public import TowerLowerBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Offline optima and finite supported traces

The full-line optimum is an infimum; the competitiveness definition is equivalent
to the usual OPT bound for nonnegative ratios. On finite supports a minimum is
attained. The construction itself only needs explicit feasible comparison paths.
-/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

def admissibleCosts {k : ℕ} {σ : List (Request k)}
    (admissible : Trace σ → Prop) : Set ℝ := {a | ∃ P, admissible P ∧ a = P.cost}

def optimumCost {k : ℕ} {σ : List (Request k)} (admissible : Trace σ → Prop) : ℝ :=
  sInf (admissibleCosts admissible)

private theorem admissibleCosts_bddBelow {k : ℕ} {σ : List (Request k)}
    (admissible : Trace σ → Prop) : BddBelow (admissibleCosts admissible) := by
  refine ⟨0, ?_⟩
  rintro a ⟨P, _, rfl⟩
  exact P.cost_nonneg

theorem optimumCost_le {k : ℕ} {σ : List (Request k)}
    {admissible : Trace σ → Prop} {P : Trace σ} (hP : admissible P) :
    optimumCost admissible ≤ P.cost :=
  csInf_le (admissibleCosts_bddBelow admissible) ⟨P, hP, rfl⟩

theorem comparison_bound_iff_optimum {k : ℕ} {σ : List (Request k)}
    (admissible : Trace σ → Prop) (hne : ∃ P, admissible P)
    (a c β : ℝ) (hc : 0 ≤ c) :
    (∀ P, admissible P → a ≤ c * P.cost + β) ↔
      a ≤ c * optimumCost admissible + β := by
  constructor
  · intro bound
    rcases eq_or_lt_of_le hc with hzero | hpos
    · obtain ⟨P, hP⟩ := hne
      simpa [← hzero] using! bound P hP
    · have hs : (admissibleCosts admissible).Nonempty := by
        obtain ⟨P, hP⟩ := hne; exact ⟨P.cost, P, hP, rfl⟩
      have lower : (a - β) / c ≤ optimumCost admissible := by
        apply le_csInf hs
        rintro x ⟨P, hP, rfl⟩
        apply (div_le_iff₀ hpos).mpr
        linarith [bound P hP]
      have := (div_le_iff₀ hpos).mp lower
      nlinarith
  · intro bound P hP
    exact bound.trans (by nlinarith [mul_le_mul_of_nonneg_left (optimumCost_le hP) hc])

def optCost {k : ℕ} (σ : List (Request k)) : ℝ := optimumCost (σ := σ) Trace.Feasible

theorem optCost_le_trace {k : ℕ} {σ : List (Request k)} {P : Trace σ}
    (hP : P.Feasible) : optCost σ ≤ P.cost := optimumCost_le hP

theorem competitive_iff_optCost {k : ℕ} (A : OnlineAlg k) (c : ℝ) (hc : 0 ≤ c) :
    Competitive A c ↔ ∃ β : ℝ, ∀ σ, algCost A σ ≤ c * optCost σ + β := by
  constructor
  · rintro ⟨β, bound⟩
    refine ⟨β, fun σ => ?_⟩
    exact (comparison_bound_iff_optimum Trace.Feasible
      ⟨onlineTrace A σ, onlineTrace_feasible A σ⟩ _ _ _ hc).mp (bound σ)
  · rintro ⟨β, bound⟩
    refine ⟨β, fun σ P hP => ?_⟩
    exact (comparison_bound_iff_optimum Trace.Feasible
      ⟨onlineTrace A σ, onlineTrace_feasible A σ⟩ _ _ _ hc).mpr (bound σ) P hP

/-- A direct feasible path: move all coordinates to each requested tuple.
It is used only to witness nonemptiness, not in the lower-bound construction. -/
def requestTrace {k : ℕ} (σ : List (Request k)) : Trace σ where
  pos t := if ht : t.val = 0 then zeroConfig k else σ[t.val - 1]'(by omega)

theorem requestTrace_feasible {k : ℕ} (hk : 0 < k) (σ : List (Request k)) :
    (requestTrace σ).Feasible := by
  constructor
  · simp [requestTrace]
  · intro t
    refine ⟨⟨0, hk⟩, ?_⟩
    simp [requestTrace]

theorem requestTrace_supported {k : ℕ} (M : Fin k → Finset ℝ)
    (hzero : ∀ i, 0 ∈ M i) (σ : List (Request k)) (hs : AllRequestsIn M σ) :
    (requestTrace σ).Supported M := by
  intro t
  by_cases ht : t.val = 0
  · simpa only [requestTrace, dif_pos ht, InSupport, zeroConfig, Pi.zero_apply] using! hzero
  · simpa only [requestTrace, dif_neg ht] using!
      hs (σ[t.val - 1]'(by omega)) (List.getElem_mem _)

instance finite_supported_traces {k : ℕ} (σ : List (Request k)) (M : Fin k → Finset ℝ) :
    Finite {P : Trace σ // P.Supported M} := by
  classical
  let encode : {P : Trace σ // P.Supported M} →
      (Fin (σ.length + 1) → ∀ i : Fin k, ↥(M i)) :=
    fun P t i => ⟨P.val.pos t i, P.property t i⟩
  apply Finite.of_injective encode
  intro P Q h
  apply Subtype.ext
  apply Trace.ext
  funext t i
  exact congrArg Subtype.val (congrFun (congrFun h t) i)

instance finite_feasible_traces {k : ℕ} (σ : List (Request k)) (M : Fin k → Finset ℝ) :
    Finite {P : Trace σ // FeasibleIn M σ P} := by
  apply Finite.of_injective
    (fun P : {P : Trace σ // FeasibleIn M σ P} =>
      (⟨P.val, P.property.2⟩ : {P : Trace σ // P.Supported M}))
  intro P Q h
  apply Subtype.ext
  exact congrArg (fun p : {P : Trace σ // P.Supported M} => p.val) h

theorem finite_minimum_attained {k : ℕ} (hk : 0 < k) (M : Fin k → Finset ℝ)
    (hzero : ∀ i, 0 ∈ M i) (σ : List (Request k)) (hs : AllRequestsIn M σ) :
    ∃ P : Trace σ, FeasibleIn M σ P ∧ ∀ Q, FeasibleIn M σ Q → P.cost ≤ Q.cost := by
  classical
  letI := Fintype.ofFinite {P : Trace σ // FeasibleIn M σ P}
  have hne : (Finset.univ : Finset {P : Trace σ // FeasibleIn M σ P}).Nonempty :=
    ⟨⟨requestTrace σ, requestTrace_feasible hk σ, requestTrace_supported M hzero σ hs⟩,
      Finset.mem_univ _⟩
  obtain ⟨P, _, minimal⟩ := Finset.exists_min_image Finset.univ (fun P => P.val.cost) hne
  exact ⟨P.val, P.property, fun Q hQ => minimal ⟨Q, hQ⟩ (Finset.mem_univ _)⟩

def finiteOptCost {k : ℕ} (M : Fin k → Finset ℝ) (σ : List (Request k)) : ℝ :=
  optimumCost (FeasibleIn M σ)

theorem finiteOptCost_attained {k : ℕ} (hk : 0 < k) (M : Fin k → Finset ℝ)
    (hzero : ∀ i, 0 ∈ M i) (σ : List (Request k)) (hs : AllRequestsIn M σ) :
    ∃ P : Trace σ, FeasibleIn M σ P ∧ finiteOptCost M σ = P.cost := by
  obtain ⟨P, hP, minimal⟩ := finite_minimum_attained hk M hzero σ hs
  refine ⟨P, hP, le_antisymm (optimumCost_le hP) ?_⟩
  apply le_csInf (show (admissibleCosts (FeasibleIn M σ)).Nonempty from ⟨P.cost, P, hP, rfl⟩)
  rintro x ⟨Q, hQ, rfl⟩
  exact minimal Q hQ

/-- The finite-support version of the comparison-path competitiveness predicate. -/
def CompetitiveOn {k : ℕ} (M : Fin k → Finset ℝ) (A : OnlineAlg k) (c : ℝ) : Prop :=
  ∃ β : ℝ, ∀ σ, AllRequestsIn M σ → ∀ P, FeasibleIn M σ P →
    algCost A σ ≤ c * P.cost + β

theorem competitiveOn_iff_finiteOptCost {k : ℕ} (hk : 0 < k)
    (M : Fin k → Finset ℝ) (hzero : ∀ i, 0 ∈ M i)
    (A : OnlineAlg k) (c : ℝ) (hc : 0 ≤ c) :
    CompetitiveOn M A c ↔
      ∃ β : ℝ, ∀ σ, AllRequestsIn M σ → algCost A σ ≤ c * finiteOptCost M σ + β := by
  constructor
  · rintro ⟨β, bound⟩
    refine ⟨β, fun σ hs => ?_⟩
    obtain ⟨P, hP, hcost⟩ := finiteOptCost_attained hk M hzero σ hs
    rw [hcost]
    exact bound σ hs P hP
  · rintro ⟨β, bound⟩
    refine ⟨β, fun σ hs P hP => ?_⟩
    have hopt : finiteOptCost M σ ≤ P.cost :=
      optimumCost_le (admissible := FeasibleIn M σ) hP
    exact (bound σ hs).trans (by linarith [mul_le_mul_of_nonneg_left hopt hc])

end GeneralizedKServer.TowerLowerBound
