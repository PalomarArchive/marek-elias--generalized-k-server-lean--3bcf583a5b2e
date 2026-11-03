module

public import UpperBound.ProfileInduction
public import UpperBound.ProfileRank

/-! # The support-size recurrence from equations (5)–(6)

The tail is stored in increasing dimension order, hence decreasing support size.
This ordering is exactly the existing mixed-radix profile convention. The
recurrence is well-founded on support size, independent of the ambient dimension.
-/

@[expose] public section
namespace GeneralizedKServer.UpperBound.SupportRecurrence
open scoped BigOperators

def b : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let bs := List.ofFn (fun j : Fin r => (r + 1).choose (r - j.val) * b (r - j.val))
    rankBound (r + 1) bs.sum (Profile.size bs) 0
termination_by r => r

def tail (r : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin (r - 1) => r.choose (r - 1 - j.val) * b (r - 1 - j.val))

def C (r : ℕ) : ℕ := (tail r).sum
def P (r : ℕ) : ℕ := Profile.size (tail r)

@[simp] theorem tail_length (r : ℕ) : (tail r).length = r - 1 := by simp [tail]

@[simp] theorem tail_get (r j : ℕ) (hj : j < (tail r).length) :
    (tail r)[j] = r.choose (r - 1 - j) * b (r - 1 - j) := by simp [tail]

theorem b_eq_rankBound {r : ℕ} (hr : 0 < r) : b r = rankBound r (C r) (P r) 0 := by
  cases r with
  | zero => omega
  | succ r => rw [b]; rfl

theorem recurrence {r : ℕ} (hr : 0 < r) :
    b r = (r + C r ^ 2) * 2 ^ (P r - 1) - C r ^ 2 := by
  rw [b_eq_rankBound hr]
  simp only [rankBound, Nat.sub_zero]

theorem le_b {r : ℕ} (hr : 0 < r) : r ≤ b r := by
  rw [b_eq_rankBound hr]
  exact le_rankBound _ _ _ _

theorem b_pos {r : ℕ} (hr : 0 < r) : 0 < b r := hr.trans_le (le_b hr)

@[simp] theorem b_zero : b 0 = 0 := by rw [b]
@[simp] theorem b_one : b 1 = 1 := by norm_num [b, List.ofFn_succ, rankBound, Profile.size]
@[simp] theorem b_two : b 2 = 20 := by norm_num [b, List.ofFn_succ, rankBound, Profile.size]

theorem b_three : b 3 = 3972 * 2 ^ 243 - 3969 := by norm_num [b, List.ofFn_succ, rankBound, Profile.size]

/-- Reindex the descending dimension profile by its increasing support size. -/
@[to_additive]
theorem prod_reverse_supports {M : Type*} [CommMonoid M] (f : ℕ → M) (r : ℕ) :
    (∏ j : Fin (r - 1), f (r - 1 - j.val)) = ∏ s ∈ Finset.Ico 1 r, f s := by
  apply Finset.prod_bij (fun (j : Fin (r - 1)) _ => r - 1 - j.val)
  · intro j _
    simp only [Finset.mem_Ico]
    have := j.isLt
    omega
  · intro a _ c _ he
    apply Fin.ext
    have := a.isLt
    have := c.isLt
    omega
  · intro s hs
    obtain ⟨hs1, hsr⟩ := Finset.mem_Ico.mp hs
    refine ⟨⟨r - 1 - s, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp
    omega
  · intro j _; rfl

theorem C_eq_sum (r : ℕ) : C r = ∑ s ∈ Finset.Ico 1 r, r.choose s * b s := by
  unfold C tail
  rw [List.sum_ofFn]
  exact sum_reverse_supports (fun s => r.choose s * b s) r

theorem P_eq_prod (r : ℕ) : P r = ∏ s ∈ Finset.Ico 1 r, (r.choose s * b s + 1) := by
  unfold P Profile.size tail
  rw [List.map_ofFn, List.prod_ofFn]
  exact prod_reverse_supports (fun s => r.choose s * b s + 1) r

/-- Equations (5)–(6), literally indexed by support sizes 1 through r-1. -/
theorem recurrence_explicit {r : ℕ} (hr : 0 < r) :
    b r = (r + (∑ s ∈ Finset.Ico 1 r, r.choose s * b s) ^ 2) *
      2 ^ ((∏ s ∈ Finset.Ico 1 r, (r.choose s * b s + 1)) - 1) -
      (∑ s ∈ Finset.Ico 1 r, r.choose s * b s) ^ 2 := by
  rw [recurrence hr, C_eq_sum, P_eq_prod]

theorem b_three_lt : b 3 < 2 ^ 255 := by rw [b_three]; norm_num

end GeneralizedKServer.UpperBound.SupportRecurrence
