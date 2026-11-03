module

public import Mathlib

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Generalized server semantics

Coordinates are dependent types and retain their original labels. A geometric
cross may be empty; an online request is nonempty and has at most `D` options.
The sum metric is explicit throughout: the default metric on a Pi type is never
used for movement. Policies are functions of the observed finite history.
-/

noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.UpperBound

universe u
variable {k D : ℕ} {X : Fin k → Type u}

abbrev Config (X : Fin k → Type u) := (i : Fin k) → X i
abbrev Cross (X : Fin k → Type u) := Finset (Sigma X)

structure Request (X : Fin k → Type u) (D : ℕ) where
  options : Cross X
  nonempty : options.Nonempty
  card_le : options.card ≤ D

@[ext] theorem Request.ext {r q : Request X D} (h : r.options = q.options) : r = q := by
  cases r; cases q; cases h; rfl

instance [∀ i, Finite (X i)] : Finite (Request X D) := by
  classical
  letI : ∀ i, Fintype (X i) := fun i => Fintype.ofFinite (X i)
  exact Finite.of_injective Request.options (fun _ _ => Request.ext)

def Serves (x : Config X) (R : Cross X) : Prop :=
  ∃ p ∈ R, x p.1 = p.2

@[simp] theorem not_serves_empty (x : Config X) : ¬ Serves x ∅ := by
  simp [Serves]

/-- One offered literal always has a legal response, using the original servers. -/
theorem exists_response (s : Config X) (r : Request X D) :
    ∃ x : Config X, Serves x r.options := by
  classical
  obtain ⟨⟨i, p⟩, hp⟩ := r.nonempty
  exact ⟨Function.update s i p, ⟨i, p⟩, hp, by simp⟩

def response (s : Config X) (r : Request X D) : Config X :=
  (exists_response s r).choose

theorem response_serves (s : Config X) (r : Request X D) :
    Serves (response s r) r.options := (exists_response s r).choose_spec

section Metric
variable [∀ i, MetricSpace (X i)]

def d1 (x y : Config X) : ℝ := ∑ i, dist (x i) (y i)

theorem d1_nonneg (x y : Config X) : 0 ≤ d1 x y :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

@[simp] theorem d1_self (x : Config X) : d1 x x = 0 := by simp [d1]

theorem d1_comm (x y : Config X) : d1 x y = d1 y x := by
  simp only [d1, dist_comm]

theorem d1_triangle (x y z : Config X) : d1 x z ≤ d1 x y + d1 y z := by
  unfold d1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => dist_triangle (x i) (y i) (z i)

@[simp] theorem d1_eq_zero_iff (x y : Config X) : d1 x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    apply dist_eq_zero.mp
    have hi : dist (x i) (y i) ≤ d1 x y :=
      Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ i)
    exact le_antisymm (by simpa [h] using! hi) dist_nonneg
  · rintro rfl; exact d1_self _

theorem d1_update_split (x y : Config X) (i : Fin k) :
    d1 x (Function.update x i (y i)) + d1 (Function.update x i (y i)) y = d1 x y := by
  classical
  unfold d1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

/-- Extra within-request movements can be charged before shortcutting. -/
def travelCost (s : Config X) : List (Config X) → ℝ
  | [] => 0
  | x :: xs => d1 s x + travelCost x xs

def travelEnd (s : Config X) : List (Config X) → Config X
  | [] => s
  | x :: xs => travelEnd x xs

omit [∀ i, MetricSpace (X i)] in
theorem travelEnd_append (s : Config X) (xs ys : List (Config X)) :
    travelEnd s (xs ++ ys) = travelEnd (travelEnd s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih x

theorem travelCost_nonneg (s : Config X) (xs : List (Config X)) :
    0 ≤ travelCost s xs := by
  induction xs generalizing s with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (d1_nonneg _ _) (ih _)

theorem endpoint_cost_le (s : Config X) (xs : List (Config X)) :
    d1 s (travelEnd s xs) ≤ travelCost s xs := by
  induction xs generalizing s with
  | nil => simp [travelEnd, travelCost]
  | cons x xs ih =>
    exact (d1_triangle s x _).trans (add_le_add_right (ih x) _)

theorem travelCost_change_start (s t : Config X) (xs : List (Config X)) :
    travelCost s xs ≤ d1 s t + travelCost t xs := by
  cases xs with
  | nil => simpa [travelCost] using! d1_nonneg s t
  | cons x xs =>
    simpa only [travelCost, add_assoc] using! add_le_add_left (d1_triangle s t x) (travelCost x xs)

theorem travelCost_append (s : Config X) (xs ys : List (Config X)) :
    travelCost s (xs ++ ys) = travelCost s xs + travelCost (travelEnd s xs) ys := by
  induction xs generalizing s with
  | nil => simp [travelCost, travelEnd]
  | cons x xs ih => simp [travelCost, travelEnd, ih, add_assoc]

theorem travelCost_sublist (s : Config X) {xs ys : List (Config X)} (h : xs.Sublist ys) :
    travelCost s xs ≤ travelCost s ys := by
  induction h generalizing s with
  | slnil => exact le_rfl
  | @cons xs ys a h ih =>
    exact (travelCost_change_start s a xs).trans (add_le_add_right (ih a) _)
  | @cons_cons xs ys a h ih => exact add_le_add_right (ih a) _

def historyCost (pos : List (Request X D) → Config X) (σ : List (Request X D)) : ℝ :=
  ∑ t ∈ Finset.range σ.length, d1 (pos (σ.take t)) (pos (σ.take (t + 1)))

@[simp] theorem historyCost_nil (pos : List (Request X D) → Config X) :
    historyCost pos [] = 0 := by simp [historyCost]

theorem historyCost_snoc (pos : List (Request X D) → Config X)
    (hist : List (Request X D)) (r : Request X D) :
    historyCost pos (hist ++ [r]) = historyCost pos hist +
      d1 (pos hist) (pos (hist ++ [r])) := by
  unfold historyCost
  simp only [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have h := Finset.mem_range.mp ht
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  · have hfull : (hist ++ [r]).take (hist.length + 1) = hist ++ [r] := by
      rw [show hist.length + 1 = (hist ++ [r]).length by simp, List.take_length]
    simp [hfull]

end Metric

structure OnlineAlg (s : Config X) (D : ℕ) where
  pos : List (Request X D) → Config X
  initial : pos [] = s
  legal : ∀ hist r, Serves (pos (hist ++ [r])) r.options

abbrev BoundedHistory (X : Fin k → Type u) (D T : ℕ) :=
  {hist : List (Request X D) // hist.length ≤ T}

instance {T : ℕ} [∀ i, Finite (X i)] : Finite (BoundedHistory X D T) := by
  classical
  letI := Fintype.ofFinite (Request X D)
  let encode : BoundedHistory X D T → Σ n : Fin (T + 1), List.Vector (Request X D) n.val :=
    fun h => ⟨⟨h.val.length, by have := h.property; omega⟩, ⟨h.val, rfl⟩⟩
  apply Finite.of_injective encode
  intro a b h
  exact Subtype.ext (congrArg (fun p => p.2.val) h)

/-- The domain itself is bounded, so a finite-metric horizon policy is a finite table. -/
@[ext] structure HorizonAlg (s : Config X) (D T : ℕ) where
  pos : BoundedHistory X D T → Config X
  initial : pos ⟨[], by simp⟩ = s
  legal : ∀ hist r (h : (hist ++ [r]).length ≤ T),
    Serves (pos ⟨hist ++ [r], h⟩) r.options

instance {s : Config X} {T : ℕ} [∀ i, Finite (X i)] : Finite (HorizonAlg s D T) :=
  Finite.of_injective HorizonAlg.pos (fun _ _ => HorizonAlg.ext)

def OnlineAlg.restrict {s : Config X} (A : OnlineAlg s D) (T : ℕ) : HorizonAlg s D T where
  pos hist := A.pos hist.val
  initial := A.initial
  legal hist r _ := A.legal hist r

/-- A total legal policy, including all histories of probability zero. -/
def followRequests (s : Config X) : OnlineAlg s D where
  pos hist := match hist.getLast? with
    | none => s
    | some r => response s r
  initial := rfl
  legal hist r := by simpa using! response_serves s r

def algCost [∀ i, MetricSpace (X i)] {s : Config X} (A : OnlineAlg s D)
    (σ : List (Request X D)) : ℝ := historyCost A.pos σ

end GeneralizedKServer.UpperBound
