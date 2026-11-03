module

public import TowerLowerBound.Labels

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# Recursive requests and the comparison map (Definition 5.1)

The effective lower label depends on the online top string and the fixed
comparison label. No injectivity or surjectivity of `phi` is assumed.
-/

noncomputable section

namespace GeneralizedKServer.TowerLowerBound

def request : {d : ℕ} → Label d → Label d
  | 0, a => a
  | d + 1, a => (request a.1, flipAt (κ d a.1) a.2)

def effectiveLabel (d : ℕ) (x b : Bits (N d)) (lower : Label d) : Label d := by
  classical
  exact if h : x = b then lower else (κ d).symm (topDiff x b h)

@[simp] theorem effectiveLabel_self (d : ℕ) (x : Bits (N d)) (lower : Label d) :
    effectiveLabel d x x lower = lower := by simp [effectiveLabel]

def phi : {d : ℕ} → Label d → Label d → Label d
  | 0, a, _ => a
  | d + 1, a, b =>
      (phi a.1 (effectiveLabel d a.2 b.2 b.1), comparisonBits a.2 b.2)

@[simp] theorem request_lower {d : ℕ} (a : Label (d + 1)) :
    (request a).1 = request a.1 := rfl

@[simp] theorem request_top {d : ℕ} (a : Label (d + 1)) :
    (request a).2 = flipAt (κ d a.1) a.2 := rfl

@[simp] theorem phi_lower {d : ℕ} (a b : Label (d + 1)) :
    (phi a b).1 = phi a.1 (effectiveLabel d a.2 b.2 b.1) := rfl

@[simp] theorem phi_top {d : ℕ} (a b : Label (d + 1)) :
    (phi a b).2 = comparisonBits a.2 b.2 := rfl

/-- Every helper request differs from its online helper position. Vacuous at `d = 0`. -/
theorem request_ne {d : ℕ} (a : Label d) (i : Fin d) :
    labelCoord (request a) i ≠ labelCoord a i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [labelCoord_last, request_top] using! flipAt_ne (κ d a.1) a.2
    · simpa only [labelCoord_castSucc, request_lower] using! ih a.1 j

/-- The coordinate formula from Definition 5.1, expressed through the proved
prefix restriction and dependent-product coordinate API. -/
theorem request_coord {d : ℕ} (a : Label d) (i : Fin d) :
    labelCoord (request a) i =
      flipAt (κ i.val (labelRestrict a i.val (Nat.le_of_lt i.isLt))) (labelCoord a i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [labelCoord_last, request_top]
      change flipAt (κ d a.1) a.2 = flipAt (κ d (labelRestrict a d (Nat.le_succ d))) a.2
      rw [labelRestrict_lower]
    · simp only [labelCoord_castSucc, request_lower]
      change labelCoord (request a.1) j =
        flipAt (κ j.val (labelRestrict a j.val (Nat.le_of_lt j.castSucc.isLt))) (labelCoord a.1 j)
      rw [labelRestrict_succ a (Nat.le_of_lt j.isLt)]
      exact ih a.1 j

theorem request_topDiff {d : ℕ} (a : Label d) (i : Fin d) :
    topDiff (labelCoord a i) (labelCoord (request a) i) (Ne.symm (request_ne a i)) =
      κ i.val (labelRestrict a i.val (Nat.le_of_lt i.isLt)) := by
  apply topDiff_eq
  · rw [request_coord, flipAt_at]
    exact (Bool.not_ne_self _).symm
  · intro t ht
    rw [request_coord, flipAt_above _ _ _ ht]

theorem phi_diag {d : ℕ} (a : Label d) : phi a a = a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (phi a.1 (effectiveLabel d a.2 a.2 a.1), comparisonBits a.2 a.2) = a
    simp only [effectiveLabel_self, comparisonBits_self, ih]
    cases a
    rfl

/-- A distinct comparison label serves some helper coordinate of the request. -/
theorem phi_serves {d : ℕ} (a b : Label d) (h : b ≠ a) :
    ∃ i : Fin d, labelCoord (phi a b) i = labelCoord (request a) i := by
  classical
  induction d with
  | zero =>
    have heq : b = a := by cases a; cases b; rfl
    exact (h heq).elim
  | succ d ih =>
    by_cases ht : a.2 = b.2
    · have hl : b.1 ≠ a.1 := by
        intro heq
        exact h (Prod.ext heq ht.symm)
      obtain ⟨i, hi⟩ := ih a.1 b.1 hl
      refine ⟨i.castSucc, ?_⟩
      simpa only [labelCoord_castSucc, phi_lower, request_lower, effectiveLabel, dif_pos ht] using! hi
    · let s := topDiff a.2 b.2 ht
      let z := (κ d).symm s
      by_cases hz : a.1 = z
      · refine ⟨Fin.last d, ?_⟩
        simp only [labelCoord_last, phi_top, request_top]
        rw [comparisonBits, dif_neg ht]
        have hi : κ d a.1 = s := by rw [hz]; exact (κ d).apply_symm_apply s
        rw [hi]
      · obtain ⟨i, hi⟩ := ih a.1 z (Ne.symm hz)
        refine ⟨i.castSucc, ?_⟩
        simpa only [labelCoord_castSucc, phi_lower, request_lower, effectiveLabel, dif_neg ht]
          using hi

/-- Exact two-run locality (D): output digit `t` depends only on the fixed label
`b`, online helpers strictly above `i`, and online digits strictly above `t` at `i`. -/
theorem phi_digit_local : ∀ {d : ℕ} (a a' b : Label d) (i : Fin d) (t : Fin (N i.val)),
    (∀ j : Fin d, i < j → labelCoord a j = labelCoord a' j) →
    (∀ u : Fin (N i.val), t < u → labelCoord a i u = labelCoord a' i u) →
    labelCoord (phi a b) i t = labelCoord (phi a' b) i t := by
  intro d
  induction d with
  | zero => intro a a' b i; exact Fin.elim0 i
  | succ d ih =>
    intro a a' b i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro t _ digits
      simp only [labelCoord_last] at digits
      simpa only [labelCoord_last, phi_top] using!
        comparisonBits_digit_local a.2 a'.2 b.2 t digits
    · intro t higher digits
      have top : a.2 = a'.2 := by
        simpa only [labelCoord_last] using! higher (Fin.last d) (Fin.castSucc_lt_last j)
      have lowerHigher : ∀ q : Fin d, j < q → labelCoord a.1 q = labelCoord a'.1 q := by
        intro q hq
        simpa only [labelCoord_castSucc] using! higher q.castSucc hq
      have lowerDigits : ∀ u : Fin (N j.val), t < u →
          labelCoord a.1 j u = labelCoord a'.1 j u := by
        simpa only [labelCoord_castSucc] using! digits
      simp only [labelCoord_castSucc, phi_lower]
      rw [← top]
      exact ih a.1 a'.1 (effectiveLabel d a.2 b.2 b.1) j t lowerHigher lowerDigits

/-- Whole-coordinate locality, a convenient consequence of digit locality. -/
theorem phi_coord_local {d : ℕ} (a a' b : Label d) (i : Fin d)
    (higher : ∀ j : Fin d, i ≤ j → labelCoord a j = labelCoord a' j) :
    labelCoord (phi a b) i = labelCoord (phi a' b) i := by
  funext t
  apply phi_digit_local
  · intro j hj; exact higher j hj.le
  · intro u _; exact congrFun (higher i le_rfl) u

/-- Movement stability for any single-helper change, given an upper bound `s`
on its changed digits. The digit at `s` itself is preserved in the output. -/
theorem phi_update_stable {d : ℕ} (a a' b : Label d) (i : Fin d) (s : Fin (N i.val))
    (unchanged : ∀ j : Fin d, j ≠ i → labelCoord a j = labelCoord a' j)
    (above : ∀ u : Fin (N i.val), s < u → labelCoord a i u = labelCoord a' i u) :
    (∀ j : Fin d, i < j → labelCoord (phi a b) j = labelCoord (phi a' b) j) ∧
    (∀ t : Fin (N i.val), s ≤ t → labelCoord (phi a b) i t = labelCoord (phi a' b) i t) := by
  constructor
  · intro j hj
    apply phi_coord_local
    intro q hq
    exact unchanged q (ne_of_gt (lt_of_lt_of_le hj hq))
  · intro t ht
    apply phi_digit_local
    · intro j hj; exact unchanged j (ne_of_gt hj)
    · intro u hu; exact above u (lt_of_le_of_lt ht hu)

/-- The supplied bound in `phi_update_stable` can be the actual highest changed
digit of an arbitrary one-helper move, not just a requested move. -/
theorem phi_topDiff_stable {d : ℕ} (a a' b : Label d) (i : Fin d)
    (unchanged : ∀ j : Fin d, j ≠ i → labelCoord a j = labelCoord a' j)
    (h : labelCoord a i ≠ labelCoord a' i) :
    let s := topDiff (labelCoord a i) (labelCoord a' i) h
    (∀ j : Fin d, i < j → labelCoord (phi a b) j = labelCoord (phi a' b) j) ∧
    (∀ t : Fin (N i.val), s ≤ t → labelCoord (phi a b) i t = labelCoord (phi a' b) i t) := by
  exact phi_update_stable a a' b i _ unchanged (topDiff_above _ _ h)

/-- If the comparison output actually changes at helper `i`, its highest changed
digit is strictly finer. Equal outputs need no sentinel value for `topDiff`. -/
theorem phi_update_topDiff_lt {d : ℕ} (a a' b : Label d) (i : Fin d) (s : Fin (N i.val))
    (unchanged : ∀ j : Fin d, j ≠ i → labelCoord a j = labelCoord a' j)
    (above : ∀ u : Fin (N i.val), s < u → labelCoord a i u = labelCoord a' i u)
    (hout : labelCoord (phi a b) i ≠ labelCoord (phi a' b) i) :
    topDiff (labelCoord (phi a b) i) (labelCoord (phi a' b) i) hout < s := by
  by_contra hn
  have fixed := (phi_update_stable a a' b i s unchanged above).2
  exact topDiff_ne _ _ hout (fixed _ (le_of_not_gt hn))

/-- Equation (5.1) for a requested update, at the exact scale index named by `κ`.
This is the combinatorial input to the later geometric correction bound. -/
theorem phi_request_update_stable {d : ℕ} (a b : Label d) (i : Fin d) :
    let a' := labelUpdate a i (labelCoord (request a) i)
    let s := κ i.val (labelRestrict a i.val (Nat.le_of_lt i.isLt))
    (∀ j : Fin d, i < j → labelCoord (phi a b) j = labelCoord (phi a' b) j) ∧
    (∀ t : Fin (N i.val), s ≤ t → labelCoord (phi a b) i t = labelCoord (phi a' b) i t) := by
  apply phi_update_stable
  · intro j hj
    exact (labelCoord_update_ne a i (labelCoord (request a) i) j hj).symm
  · intro u hu
    rw [labelCoord_update_same, request_coord, flipAt_above _ _ _ hu]

end GeneralizedKServer.TowerLowerBound
