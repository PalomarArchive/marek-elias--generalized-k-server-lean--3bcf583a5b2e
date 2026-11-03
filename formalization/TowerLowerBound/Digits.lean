module

public import Mathlib

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Zero-based binary strings and highest disagreement

`flipAt s` resets digits strictly below `s`, flips `s`, and keeps digits above
`s`. `topDiff` is only defined with a proof of inequality; there is no sentinel
digit for equal strings. `comparisonBits_digit` is the key locality identity.
-/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

abbrev Bits (n : ℕ) := Fin n → Bool

theorem bits_card (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

def flipAt {n : ℕ} (s : Fin n) (x : Bits n) : Bits n :=
  fun t => if t < s then false else if t = s then !(x t) else x t

@[simp] theorem flipAt_at {n : ℕ} (s : Fin n) (x : Bits n) :
    flipAt s x s = !(x s) := by simp [flipAt]

theorem flipAt_below {n : ℕ} (s : Fin n) (x : Bits n) (t : Fin n) (h : t < s) :
    flipAt s x t = false := by simp [flipAt, h]

theorem flipAt_above {n : ℕ} (s : Fin n) (x : Bits n) (t : Fin n) (h : s < t) :
    flipAt s x t = x t := by simp [flipAt, not_lt_of_ge h.le, ne_of_gt h]

theorem flipAt_ne {n : ℕ} (s : Fin n) (x : Bits n) : flipAt s x ≠ x := by
  intro h
  have hbit := congrFun h s
  simp only [flipAt_at] at hbit
  cases hx : x s <;> simp_all

theorem differing_nonempty {n : ℕ} (x y : Bits n) (h : x ≠ y) :
    (Finset.univ.filter fun t => x t ≠ y t).Nonempty := by
  classical
  by_contra hn
  apply h
  funext t
  by_contra ht
  exact hn ⟨t, by simp [ht]⟩

def topDiff {n : ℕ} (x y : Bits n) (h : x ≠ y) : Fin n := by
  classical
  exact (Finset.univ.filter fun t => x t ≠ y t).max' (differing_nonempty x y h)

theorem topDiff_ne {n : ℕ} (x y : Bits n) (h : x ≠ y) :
    x (topDiff x y h) ≠ y (topDiff x y h) := by
  classical
  exact (Finset.mem_filter.mp
    (Finset.max'_mem (Finset.univ.filter fun t : Fin n => x t ≠ y t) _)).2

theorem le_topDiff {n : ℕ} (x y : Bits n) (h : x ≠ y) (t : Fin n)
    (ht : x t ≠ y t) : t ≤ topDiff x y h := by
  classical
  exact Finset.le_max' _ t (by simp [ht])

theorem topDiff_above {n : ℕ} (x y : Bits n) (h : x ≠ y) (t : Fin n)
    (ht : topDiff x y h < t) : x t = y t := by
  by_contra hn
  exact (not_le_of_gt ht) (le_topDiff x y h t hn)

theorem topDiff_eq {n : ℕ} (x y : Bits n) (h : x ≠ y) (s : Fin n)
    (hs : x s ≠ y s) (higher : ∀ t, s < t → x t = y t) : topDiff x y h = s := by
  apply le_antisymm
  · by_contra hn
    exact topDiff_ne x y h (higher _ (lt_of_not_ge hn))
  · exact le_topDiff x y h s hs

theorem topDiff_flipAt {n : ℕ} (s : Fin n) (x : Bits n) :
    topDiff x (flipAt s x) (Ne.symm (flipAt_ne s x)) = s := by
  apply topDiff_eq
  · simpa only [flipAt_at] using! (show x s ≠ !(x s) by cases x s <;> decide)
  · intro t ht; exact (flipAt_above s x t ht).symm

private theorem bool_not_eq_of_ne (a b : Bool) (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

def comparisonBits {n : ℕ} (x b : Bits n) : Bits n := by
  classical
  exact if h : x = b then x else flipAt (topDiff x b h) x

@[simp] theorem comparisonBits_self {n : ℕ} (x : Bits n) : comparisonBits x x = x := by
  simp [comparisonBits]

/-- The output at digit `t` ignores the online digit at `t` and every finer digit. -/
theorem comparisonBits_digit {n : ℕ} (x b : Bits n) (t : Fin n) :
    comparisonBits x b t = if (∀ u, t < u → x u = b u) then b t else false := by
  classical
  by_cases h : x = b
  · subst b; simp [comparisonBits]
  · rw [comparisonBits, dif_neg h]
    let s := topDiff x b h
    change flipAt s x t = _
    rcases lt_trichotomy t s with hts | hts | hst
    · have hn : ¬ (∀ u, t < u → x u = b u) :=
        fun hall => topDiff_ne x b h (hall s hts)
      simp [flipAt_below s x t hts, hn]
    · subst t
      have higher : ∀ u, s < u → x u = b u := topDiff_above x b h
      simp only [flipAt_at, if_pos higher]
      exact bool_not_eq_of_ne _ _ (topDiff_ne x b h)
    · have higher : ∀ u, t < u → x u = b u :=
        fun u hu => topDiff_above x b h u (hst.trans hu)
      rw [flipAt_above s x t hst, if_pos higher]
      exact topDiff_above x b h t hst

theorem comparisonBits_digit_local {n : ℕ} (x x' b : Bits n) (t : Fin n)
    (higher : ∀ u, t < u → x u = x' u) :
    comparisonBits x b t = comparisonBits x' b t := by
  classical
  have heq : (∀ u, t < u → x u = b u) ↔ (∀ u, t < u → x' u = b u) := by
    constructor
    · intro h u hu; rw [← higher u hu]; exact h u hu
    · intro h u hu; rw [higher u hu]; exact h u hu
  simp only [comparisonBits_digit, heq]

end GeneralizedKServer.TowerLowerBound
