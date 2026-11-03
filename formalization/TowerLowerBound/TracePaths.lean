module

public import TowerLowerBound.Model

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! Joining helpers to the outer coordinate, and converting designated serving
lists into the finite-index traces used by the public semantics. -/

noncomputable section
open scoped BigOperators

namespace GeneralizedKServer.TowerLowerBound

def joinConfig {d : ℕ} (x : Config d) (z : ℝ) : Config (d + 1) := Fin.lastCases z x

@[simp] theorem joinConfig_last {d : ℕ} (x : Config d) (z : ℝ) :
    joinConfig x z (Fin.last d) = z := by simp [joinConfig]

@[simp] theorem joinConfig_castSucc {d : ℕ} (x : Config d) (z : ℝ) (i : Fin d) :
    joinConfig x z i.castSucc = x i := by simp [joinConfig]

theorem d1_join {d : ℕ} (x y : Config d) (z w : ℝ) :
    d1 (joinConfig x z) (joinConfig y w) = d1 x y + |z - w| := by
  unfold d1
  rw [Fin.sum_univ_castSucc]
  simp only [joinConfig_castSucc, joinConfig_last]

theorem joinConfig_update_helper {d : ℕ} (x : Config d) (z v : ℝ) (i : Fin d) :
    Function.update (joinConfig x z) i.castSucc v = joinConfig (Function.update x i v) z := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [Function.update_of_ne (ne_of_gt (Fin.castSucc_lt_last i))]
  · by_cases hk : k = i
    · subst k; simp
    · simp [Function.update_of_ne hk, Function.update_of_ne (show k.castSucc ≠ i.castSucc from fun h => hk (Fin.castSucc_inj.mp h))]

theorem joinConfig_update_last {d : ℕ} (x : Config d) (z v : ℝ) :
    Function.update (joinConfig x z) (Fin.last d) v = joinConfig x v := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp

theorem nat_dist_cast (x y : ℕ) : (Nat.dist x y : ℝ) = |(x : ℝ) - (y : ℝ)| := by
  rcases le_total x y with h | h
  · have hr : (x : ℝ) ≤ y := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hr)]
    ring
  · have hr : (y : ℝ) ≤ x := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr hr)]

def pathAt {k : ℕ} (start : Config k) : List (Config k) → ℕ → Config k
  | _, 0 => start
  | [], _ + 1 => start
  | x :: xs, t + 1 => pathAt x xs t

@[simp] theorem pathAt_zero {k : ℕ} (start : Config k) (xs : List (Config k)) : pathAt start xs 0 = start := by
  cases xs <;> rfl

theorem pathAt_get {k : ℕ} (start : Config k) (xs : List (Config k)) (t : ℕ) (ht : t < xs.length) :
    pathAt start xs (t + 1) = xs[t] := by
  induction xs generalizing start t with
  | nil => simp at ht
  | cons x xs ih =>
    cases t with
    | zero => simp [pathAt]
    | succ t => exact ih x t (by simpa using! ht)

theorem pathAt_sum_cost {k : ℕ} (start : Config k) (xs : List (Config k)) :
    (∑ t : Fin xs.length, d1 (pathAt start xs t.val) (pathAt start xs (t.val + 1))) =
      travelCost start xs := by
  induction xs generalizing start with
  | nil => simp [travelCost]
  | cons x xs ih =>
    change (∑ t : Fin (xs.length + 1), d1 (pathAt start (x :: xs) t.val)
      (pathAt start (x :: xs) (t.val + 1))) = _
    rw [Fin.sum_univ_succ (fun t : Fin (xs.length + 1) => d1 (pathAt start (x :: xs) t.val)
      (pathAt start (x :: xs) (t.val + 1)))]
    simp only [Fin.val_zero, Fin.val_succ, pathAt, pathAt_zero]
    rw [ih]
    rfl

def pointsTrace {k : ℕ} (σ : List (Request k)) (xs : List (Config k))
    (_hlen : xs.length = σ.length) : Trace σ where
  pos t := pathAt (zeroConfig k) xs t.val

theorem pointsTrace_cost {k : ℕ} (σ : List (Request k)) (xs : List (Config k))
    (hlen : xs.length = σ.length) :
    (pointsTrace σ xs hlen).cost = travelCost (zeroConfig k) xs := by
  change (∑ t : Fin σ.length, d1 (pathAt (zeroConfig k) xs t.val)
    (pathAt (zeroConfig k) xs (t.val + 1))) = _
  rw [← hlen]
  exact pathAt_sum_cost _ _

theorem pointsTrace_feasible {k : ℕ} (σ : List (Request k)) (xs : List (Config k))
    (h : List.Forall₂ Serves xs σ) : (pointsTrace σ xs h.length_eq).Feasible := by
  constructor
  · exact pathAt_zero _ _
  · intro t
    change Serves (pathAt (zeroConfig k) xs (t.val + 1)) (σ.get t)
    rw [pathAt_get _ _ _ (by rw [h.length_eq]; exact t.isLt)]
    exact h.get _ _

theorem pointsTrace_supported {k : ℕ} (M : Fin k → Finset ℝ) (hzero : ∀ i, 0 ∈ M i)
    (σ : List (Request k)) (xs : List (Config k)) (hlen : xs.length = σ.length)
    (hs : ∀ x ∈ xs, InSupport M x) : (pointsTrace σ xs hlen).Supported M := by
  intro t
  by_cases ht : t.val = 0
  · simpa only [pointsTrace, ht, pathAt_zero, InSupport, zeroConfig, Pi.zero_apply] using! hzero
  · have hidx : t.val - 1 < xs.length := by have := t.isLt; omega
    have hval : t.val = (t.val - 1) + 1 := by omega
    change InSupport M (pathAt (zeroConfig k) xs t.val)
    rw [hval, pathAt_get _ _ _ hidx]
    exact hs _ (List.getElem_mem _)

theorem travelCost_nonneg {k : ℕ} (start : Config k) (xs : List (Config k)) : 0 ≤ travelCost start xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => exact add_nonneg (d1_nonneg _ _) (ih x)

end GeneralizedKServer.TowerLowerBound
