module

public import TowerLowerBound
public import UpperBound
import all AuditSupport

/-! Checks the paper's conventional quantifiers and literal tuple/path semantics.
No construction certificate, restricted comparator or horizon is an input. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
namespace GeneralizedKServer.ConventionAudit

/-! Independent forward-order transcription of the numbers in docs/results.tex.
The proof library stores its recurrence in the reverse order. -/
namespace PaperNumbers
def bounds (k : ℕ) : ℕ → List ℕ :=
  Nat.rec [] (fun _ as =>
    as ++ [(k + as.sum ^ 2) * 2 ^ ((as.map (· + 1)).prod - 1) - as.sum ^ 2])

theorem bounds_succ (k n : ℕ) : bounds k (n + 1) =
    bounds k n ++ [(k + (bounds k n).sum ^ 2) *
      2 ^ (((bounds k n).map (· + 1)).prod - 1) - (bounds k n).sum ^ 2] := rfl

theorem bounds_eq (k n : ℕ) : bounds k n = (UpperBound.Constants.bounds k n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bounds_succ, ih, UpperBound.Constants.bounds_succ, List.reverse_cons,
      UpperBound.Constants.nextBound, List.sum_reverse, List.map_reverse, List.prod_reverse]

theorem first_bound (k : ℕ) : bounds k 1 = [k] := by simp [bounds]

def H (k : ℕ) : ℕ := ((bounds k k).map (· + 1)).prod
def F (k : ℕ) : ℕ := H k ^ H k
def q (k : ℕ) : ℕ := 6 * F k * k + 1
def M (k : ℕ) : ℕ := 4 ^ q k
def m (k : ℕ) : ℕ := 2 * F k * q k * (1 + 2 * F k) ^ k
def factor (k : ℕ) : ℕ := 163840000 * M k ^ 6 * k ^ 2 * 4 ^ k * m k ^ 3

theorem H_eq (k : ℕ) : H k = UpperBound.Constants.H k k := by
  simp only [H, bounds_eq, List.map_reverse, List.prod_reverse, UpperBound.Constants.H]

theorem F_eq (k : ℕ) : F k = UpperBound.Constants.F k k := by
  simp only [F, H_eq, UpperBound.Constants.F]

theorem factor_eq {k : ℕ} (hk : 0 < k) : factor k = UpperBound.BalancedParameters.fsc k := by
  rw [UpperBound.BalancedParameters.fsc_formula hk]
  simp only [factor, M, m, q, F_eq]

def N : ℕ → ℕ := Nat.rec 1 (fun _ n => n * 2 ^ n)

theorem N_succ (j : ℕ) : N (j + 1) = N j * 2 ^ N j := rfl

theorem N_eq (j : ℕ) : N j = TowerLowerBound.N j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [N_succ, TowerLowerBound.N, ih]

def lowerH (k : ℕ) : ℕ := 2 ^ (N (k - 1) - 1)

theorem lowerH_eq (k : ℕ) : lowerH k = TowerLowerBound.H k := by
  simp only [lowerH, N_eq, TowerLowerBound.H]

end PaperNumbers

/-- Allowing only nonnegative additive constants gives the same definition. -/
theorem competitive_iff_nonnegative_constant {k : ℕ} (A : TowerLowerBound.OnlineAlg k)
    (c : ℝ) (hc : 0 ≤ c) :
    TowerLowerBound.Competitive A c ↔ ∃ β : ℝ, 0 ≤ β ∧
      ∀ σ, TowerLowerBound.algCost A σ ≤ c * TowerLowerBound.optCost σ + β := by
  rw [TowerLowerBound.competitive_iff_optCost A c hc]
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨max β 0, le_max_right _ _, fun σ => ?_⟩
    linarith [hβ σ, le_max_left β 0]
  · rintro ⟨β, _, hβ⟩
    exact ⟨β, hβ⟩

/-- The additive constant is arbitrary after the algorithm and ratio are fixed. -/
theorem full_line_literal (k : ℕ) (hk : 3 ≤ k) :
    ∀ (A : TowerLowerBound.OnlineAlg k) (c : ℝ), 0 ≤ c → c < (TowerLowerBound.tower k : ℝ) →
      ∀ β : ℝ, ∃ σ, c * TowerLowerBound.optCost σ + β < TowerLowerBound.algCost A σ := by
  intro A c hc hgap β
  by_contra h
  push Not at h
  exact TowerLowerBound.full_line_tower_opt_lower_bound k hk A c hc hgap ⟨β, h⟩

/-- One finite instance defeats every policy and every instance-dependent β. -/
theorem finite_metric_literal (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : Fin k → Finset ℝ, (∀ i, 0 ∈ M i) ∧
      ∀ (A : TowerLowerBound.FiniteOnlineAlg M) (c : ℝ),
        0 ≤ c → c < (TowerLowerBound.H k : ℝ) / (1 + ε) →
        ∀ β : ℝ, ∃ σ, ∃ hs : TowerLowerBound.AllRequestsIn M σ,
          c * TowerLowerBound.finiteOptCost M σ + β < A.cost σ hs := by
  obtain ⟨M, hzero, hM⟩ := TowerLowerBound.finite_metric_opt_lower_bound k hk ε hε
  refine ⟨M, hzero, ?_⟩
  intro A c hc hgap β
  by_contra h
  push Not at h
  exact hM A c hc hgap ⟨β, h⟩

universe u
variable {k : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)]

/-- The MSS feasible set is precisely the union of the requested coordinate fibers. -/
def requestSet (r : UpperBound.Config X) : Set (UpperBound.Config X) := {x | ∃ i, x i = r i}

omit [∀ i, MetricSpace (X i)] in
theorem service_is_mss (x r : UpperBound.Config X) :
    UpperBound.Serves x (UpperBound.tupleCross r) ↔ x ∈ requestSet r := UpperBound.serves_tupleCross x r

def pathCost (σ : List (UpperBound.Config X)) (p : Fin (σ.length + 1) → UpperBound.Config X) : ℝ :=
  ∑ t : Fin σ.length, ∑ i, dist (p t.castSucc i) (p t.succ i)

private def tupleTrace (hk : 0 < k) (σ : List (UpperBound.Config X))
    (p : Fin (σ.length + 1) → UpperBound.Config X)
    (hp : ∀ t : Fin σ.length, ∃ i, p t.succ i = σ.get t i) :
    UpperBound.Trace (σ.map (UpperBound.tupleRequest hk)) where
  path := List.ofFn fun t : Fin σ.length => p t.succ
  legal := by
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i h₁ h₂
    have hi : i < σ.length := by simpa using h₂
    have h := (UpperBound.serves_tupleCross (p (Fin.succ ⟨i, hi⟩)) (σ.get ⟨i, hi⟩)).mpr (hp ⟨i, hi⟩)
    simpa only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map] using! h

private theorem unit_cost (s : UpperBound.Config X) (xs : List (UpperBound.Config X)) :
    UpperBound.weightedTravelCost (fun _ => 1) s xs = UpperBound.travelCost s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [UpperBound.weightedTravelCost, UpperBound.travelCost, UpperBound.weightedD1,
      UpperBound.d1, one_mul, ih]

private theorem tupleTrace_cost (hk : 0 < k) (s : UpperBound.Config X)
    (σ : List (UpperBound.Config X)) (p : Fin (σ.length + 1) → UpperBound.Config X)
    (hzero : p 0 = s) (hp : ∀ t : Fin σ.length, ∃ i, p t.succ i = σ.get t i) :
    UpperBound.travelCost s (tupleTrace hk σ p hp).path = pathCost σ p := by
  rw [← hzero]
  exact UpperBound.travelCost_ofFn σ.length p

/-- A single legal, lazy history map beats every original-server path.
The comparator is a completely arbitrary array of configurations, subject only
to its initial position and service. No finite-space hypothesis is present. -/
def LiteralUpper (s : UpperBound.Config X) (C : ℝ) : Prop :=
  ∃ a : List (UpperBound.Config X) → UpperBound.Config X,
    a [] = s ∧
    (∀ hist r, ∃ i, a (hist ++ [r]) i = r i) ∧
    (∀ hist r,
      ((∃ i, a hist i = r i) → a (hist ++ [r]) = a hist) ∧
      ((¬ ∃ i, a hist i = r i) → ∃ i,
        a (hist ++ [r]) = Function.update (a hist) i (r i))) ∧
    ∀ (σ : List (UpperBound.Config X)) (p : Fin (σ.length + 1) → UpperBound.Config X),
      p 0 = s → (∀ t : Fin σ.length, ∃ i, p t.succ i = σ.get t i) →
      (∑ t ∈ Finset.range σ.length, ∑ i,
        dist (a (σ.take t) i) (a (σ.take (t + 1)) i)) ≤ C * pathCost σ p

theorem original_upper_literal (hk : 0 < k) (s : UpperBound.Config X) :
    LiteralUpper s (UpperBound.BalancedParameters.fsc k : ℝ) := by
  obtain ⟨a, hzero, hlegal, hlazy, ha⟩ :=
    UpperBound.fsc_standard_weighted hk (fun _ => 1) (fun _ => zero_lt_one) s
  refine ⟨a, hzero, hlegal, hlazy, ?_⟩
  intro σ p hp0 hp
  have h := ha σ (tupleTrace hk σ p hp)
  simp only [one_mul] at h
  rw [unit_cost, tupleTrace_cost hk s σ p hp0 hp] at h
  exact h

/-- The literal policy bound has exactly the PDF's independently defined factor. -/
theorem original_upper_paper_factor (hk : 0 < k) (s : UpperBound.Config X) :
    LiteralUpper s (PaperNumbers.factor k : ℝ) := by
  rw [PaperNumbers.factor_eq hk]
  exact original_upper_literal hk s

theorem refined_upper_literal (hk : 2 ≤ k) (s : UpperBound.Config X) :
    LiteralUpper s (TowerLowerBound.tower (k + 4) : ℝ) := by
  obtain ⟨a, hzero, hlegal, hlazy, ha⟩ :=
    UpperBound.refined_tower_standard_weighted hk (fun _ => 1) (fun _ => zero_lt_one) s
  refine ⟨a, hzero, hlegal, hlazy, ?_⟩
  intro σ p hp0 hp
  have hk' : 0 < k := by omega
  have h := ha σ (tupleTrace hk' σ p hp)
  simp only [one_mul] at h
  rw [unit_cost, tupleTrace_cost hk' s σ p hp0 hp] at h
  exact h

/-- Comparing to any other fixed offline start only adds a word-independent
constant, exactly as in ordinary competitive analysis. -/
theorem comparison_with_other_start {D : ℕ} (s t : UpperBound.Config X)
    (A : UpperBound.OnlineAlg s D) (C : ℝ) (hC : 0 ≤ C)
    (hA : UpperBound.StrictCompetitive A C) :
    ∀ (σ : List (UpperBound.Request X D)) (P : UpperBound.Trace σ),
      UpperBound.algCost A σ ≤ C * P.cost t + C * UpperBound.d1 s t := by
  intro σ P
  calc
    UpperBound.algCost A σ ≤ C * P.cost s := hA σ P
    _ ≤ C * (UpperBound.d1 s t + P.cost t) :=
      mul_le_mul_of_nonneg_left (UpperBound.travelCost_change_start s t P.path) hC
    _ = C * P.cost t + C * UpperBound.d1 s t := by ring

end GeneralizedKServer.ConventionAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := env.constants.toList.filterMap fun (name, _) =>
    if Name.isPrefixOf `GeneralizedKServer.ConventionAudit (privateToUserName name)
    then some name else none
  let (_, state) ← liftCoreM <| (roots.forM ProjectAudit.collect).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := state.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "Conventional semantics axiom audit failed: {forbidden}"
  logInfo m!"Conventional semantics audit passed: {roots.length} declarations; arbitrary additive constants, fixed finite metrics, raw tuple/path upper bounds; axioms {state.axioms}."
