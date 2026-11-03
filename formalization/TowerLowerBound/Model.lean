module

public import Mathlib

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Endpoint semantics for deterministic generalized k-server on full lines

The movement cost is explicitly the sum of coordinate distances, not the default
metric on a function type. An algorithm sees only a finite request history.
-/

noncomputable section

open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

abbrev Config (k : ℕ) := Fin k → ℝ
abbrev Request (k : ℕ) := Config k

def zeroConfig (k : ℕ) : Config k := 0

def d1 {k : ℕ} (x y : Config k) : ℝ := ∑ i, |x i - y i|

theorem d1_nonneg {k : ℕ} (x y : Config k) : 0 ≤ d1 x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem d1_self {k : ℕ} (x : Config k) : d1 x x = 0 := by
  simp [d1]

theorem d1_comm {k : ℕ} (x y : Config k) : d1 x y = d1 y x := by
  exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _

theorem d1_triangle {k : ℕ} (x y z : Config k) :
    d1 x z ≤ d1 x y + d1 y z := by
  unfold d1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (x i) (y i) (z i)

/-- Updating one coordinate to its target decomposes the sum distance exactly. -/
theorem d1_update_split {k : ℕ} (x y : Config k) (i : Fin k) :
    d1 x (Function.update x i (y i)) + d1 (Function.update x i (y i)) y = d1 x y := by
  unfold d1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

/-- Extra within-request waypoints, used only for movement accounting. -/
def travelCost {k : ℕ} (start : Config k) : List (Config k) → ℝ
  | [] => 0
  | x :: xs => d1 start x + travelCost x xs

def travelEnd {k : ℕ} (start : Config k) : List (Config k) → Config k
  | [] => start
  | x :: xs => travelEnd x xs

/-- Shortcutting intermediate moves never increases the endpoint movement cost. -/
theorem endpoint_cost_le_travelCost {k : ℕ} (start : Config k) (moves : List (Config k)) :
    d1 start (travelEnd start moves) ≤ travelCost start moves := by
  induction moves generalizing start with
  | nil => simp [travelEnd, travelCost]
  | cons x xs ih =>
    exact (d1_triangle start x (travelEnd x xs)).trans (add_le_add_right (ih x) _)

def Serves {k : ℕ} (x : Config k) (r : Request k) : Prop := ∃ i, x i = r i

/-- Positions may be arbitrary reals and may depend on the entire past, but never
on future requests. This represents deterministic algorithms with arbitrary memory. -/
structure OnlineAlg (k : ℕ) where
  pos : List (Request k) → Config k
  initial : pos [] = zeroConfig k
  legal : ∀ hist r, Serves (pos (hist ++ [r])) r

/-- Exactly one designated vertex after each request, plus the initial vertex. -/
@[ext] structure Trace {k : ℕ} (σ : List (Request k)) where
  pos : Fin (σ.length + 1) → Config k

def Trace.cost {k : ℕ} {σ : List (Request k)} (P : Trace σ) : ℝ :=
  ∑ t : Fin σ.length, d1 (P.pos t.castSucc) (P.pos t.succ)

def Trace.Feasible {k : ℕ} {σ : List (Request k)} (P : Trace σ) : Prop :=
  P.pos 0 = zeroConfig k ∧ ∀ t : Fin σ.length, Serves (P.pos t.succ) (σ.get t)

theorem Trace.cost_nonneg {k : ℕ} {σ : List (Request k)} (P : Trace σ) :
    0 ≤ P.cost := Finset.sum_nonneg fun _ _ => d1_nonneg _ _

def onlineTrace {k : ℕ} (A : OnlineAlg k) (σ : List (Request k)) : Trace σ where
  pos t := A.pos (σ.take t.val)

theorem onlineTrace_feasible {k : ℕ} (A : OnlineAlg k) (σ : List (Request k)) :
    (onlineTrace A σ).Feasible := by
  constructor
  · simpa [onlineTrace] using! A.initial
  · intro t
    change Serves (A.pos (σ.take (t.val + 1))) (σ.get t)
    rw [List.take_succ_eq_append_getElem t.isLt]
    exact A.legal _ _

def historyCost {k : ℕ} (pos : List (Request k) → Config k)
    (σ : List (Request k)) : ℝ :=
  ∑ t ∈ Finset.range σ.length, d1 (pos (σ.take t)) (pos (σ.take (t + 1)))

def algCost {k : ℕ} (A : OnlineAlg k) (σ : List (Request k)) : ℝ :=
  historyCost A.pos σ

@[simp] theorem historyCost_nil {k : ℕ} (pos : List (Request k) → Config k) :
    historyCost pos [] = 0 := by simp [historyCost]

theorem historyCost_snoc {k : ℕ} (pos : List (Request k) → Config k)
    (hist : List (Request k)) (r : Request k) :
    historyCost pos (hist ++ [r]) = historyCost pos hist +
      d1 (pos hist) (pos (hist ++ [r])) := by
  unfold historyCost
  simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have h : t < hist.length := Finset.mem_range.mp ht
    rw [List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
  · have hfull : (hist ++ [r]).take (hist.length + 1) = hist ++ [r] := by
      rw [show hist.length + 1 = (hist ++ [r]).length by simp, List.take_length]
    simp [hfull]

theorem onlineTrace_cost {k : ℕ} (A : OnlineAlg k) (σ : List (Request k)) :
    (onlineTrace A σ).cost = algCost A σ := by
  change (∑ t : Fin σ.length,
    d1 (A.pos (σ.take t.val)) (A.pos (σ.take (t.val + 1)))) = _
  exact Fin.sum_univ_eq_sum_range
    (fun t => d1 (A.pos (σ.take t)) (A.pos (σ.take (t + 1)))) σ.length

theorem algCost_nonneg {k : ℕ} (A : OnlineAlg k) (σ : List (Request k)) :
    0 ≤ algCost A σ := by
  rw [← onlineTrace_cost]
  exact Trace.cost_nonneg _

/-- Comparison-path definition: no assumption that a full-line optimum is attained. -/
def Competitive {k : ℕ} (A : OnlineAlg k) (c : ℝ) : Prop :=
  ∃ β : ℝ, ∀ (σ : List (Request k)) (P : Trace σ),
    P.Feasible → algCost A σ ≤ c * P.cost + β

def InSupport {k : ℕ} (M : Fin k → Finset ℝ) (x : Config k) : Prop :=
  ∀ i, x i ∈ M i

def AllRequestsIn {k : ℕ} (M : Fin k → Finset ℝ) (σ : List (Request k)) : Prop :=
  ∀ r ∈ σ, InSupport M r

def Trace.Supported {k : ℕ} {σ : List (Request k)}
    (P : Trace σ) (M : Fin k → Finset ℝ) : Prop := ∀ t, InSupport M (P.pos t)

def FeasibleIn {k : ℕ} (M : Fin k → Finset ℝ) (σ : List (Request k))
    (P : Trace σ) : Prop := P.Feasible ∧ P.Supported M

theorem AllRequestsIn.take {k : ℕ} {M : Fin k → Finset ℝ}
    {σ : List (Request k)} (h : AllRequestsIn M σ) (n : ℕ) :
    AllRequestsIn M (σ.take n) := by
  intro r hr
  exact h r (List.mem_of_mem_take hr)

end GeneralizedKServer.TowerLowerBound
