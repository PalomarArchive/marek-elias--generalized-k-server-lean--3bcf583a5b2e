module

public import UpperBound.Constants

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-!
# The numerical profile-rank induction (RF4)

This module isolates the strengthened numerical induction. `RankDerivation`
records the local inequalities that the flat operations must supply; it is not
an assumed geometric theorem. `Generated.bounded_tail` in `Profiles` constructs it.
-/

namespace GeneralizedKServer.UpperBound

def rankBound (D C Q r : ℕ) : ℕ := (D + C ^ 2) * 2 ^ (Q - 1 - r) - C ^ 2

theorem rankBound_add (D C Q r : ℕ) :
    rankBound D C Q r + C ^ 2 = (D + C ^ 2) * 2 ^ (Q - 1 - r) := by
  apply Nat.sub_add_cancel
  calc
    C ^ 2 ≤ D + C ^ 2 := Nat.le_add_left _ _
    _ ≤ (D + C ^ 2) * 2 ^ (Q - 1 - r) := Nat.le_mul_of_pos_right _ (by positivity)

theorem le_rankBound (D C Q r : ℕ) : D ≤ rankBound D C Q r := by
  have h := rankBound_add D C Q r
  have hm : D + C ^ 2 ≤ (D + C ^ 2) * 2 ^ (Q - 1 - r) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem rankBound_antitone (D C Q : ℕ) {r s : ℕ} (hrs : r ≤ s) :
    rankBound D C Q s ≤ rankBound D C Q r := by
  unfold rankBound
  apply Nat.sub_le_sub_right
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rankBound_step (D C Q r : ℕ) (hr : r + 1 < Q) :
    2 * rankBound D C Q (r + 1) + C ^ 2 = rankBound D C Q r := by
  have h₀ := rankBound_add D C Q r
  have h₁ := rankBound_add D C Q (r + 1)
  have he : Q - 1 - r = (Q - 1 - (r + 1)) + 1 := by omega
  rw [he, pow_succ (2 : ℕ)] at h₀
  nlinarith

/-- An expression's rank/count derivation for one dimension, once its higher
counts have been bounded. Quotients may reduce rank; an intersection with an
equal input rank cannot increase that input's count. -/
inductive RankDerivation (D C Q : ℕ) : ℕ → ℕ → Prop
  | leaf (r n : ℕ) (rank_lt : r < Q) (count_le : n ≤ D) : RankDerivation D C Q r n
  | image {r n r' n' : ℕ} (input : RankDerivation D C Q r n)
      (rank_le : r' ≤ r) (count_le : n' ≤ n) : RankDerivation D C Q r' n'
  | inter {r₁ n₁ r₂ n₂ r n : ℕ}
      (left : RankDerivation D C Q r₁ n₁) (right : RankDerivation D C Q r₂ n₂)
      (rank_left : r ≤ r₁) (rank_right : r ≤ r₂)
      (equal_left : r = r₁ → n ≤ n₁) (equal_right : r = r₂ → n ≤ n₂)
      (count_le : n ≤ n₁ + n₂ + C ^ 2) : RankDerivation D C Q r n

theorem RankDerivation.rank_lt {D C Q r n : ℕ} (h : RankDerivation D C Q r n) : r < Q := by
  induction h with
  | leaf r n hr hn => exact hr
  | image input hr hn ih => omega
  | inter left right hl hr el er hn ihl ihr => omega

/-- The strengthened symbolic bound, proved without expanding any tower-size integer. -/
theorem RankDerivation.bound {D C Q r n : ℕ} (h : RankDerivation D C Q r n) :
    n ≤ rankBound D C Q r := by
  induction h with
  | leaf r n hr hn => exact hn.trans (le_rankBound _ _ _ _)
  | image input hr hn ih => exact hn.trans (ih.trans (rankBound_antitone _ _ _ hr))
  | @inter r₁ n₁ r₂ n₂ r n left right hl hr el er hn ihl ihr =>
    by_cases he₁ : r = r₁
    · exact (el he₁).trans (he₁ ▸ ihl)
    by_cases he₂ : r = r₂
    · exact (er he₂).trans (he₂ ▸ ihr)
    have hl' : r + 1 ≤ r₁ := by omega
    have hr' : r + 1 ≤ r₂ := by omega
    have hQ : r + 1 < Q := lt_of_le_of_lt hl' left.rank_lt
    have bl := ihl.trans (rankBound_antitone D C Q hl')
    have br := ihr.trans (rankBound_antitone D C Q hr')
    rw [← rankBound_step D C Q r hQ]
    omega

end GeneralizedKServer.UpperBound
