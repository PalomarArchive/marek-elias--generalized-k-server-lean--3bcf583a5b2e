module

public import UpperBound.ComponentProfiles

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Mixed-radix ranks, with the highest dimension most significant -/

namespace GeneralizedKServer.UpperBound.Profile

def size (bs : List ℕ) : ℕ := (bs.map (· + 1)).prod
def rank : List ℕ → (ℕ → ℕ) → ℕ
  | [], _ => 0
  | b :: bs, p => p 0 + (b + 1) * rank bs (fun j => p (j + 1))
def Bounded (bs : List ℕ) (p : ℕ → ℕ) : Prop := ∀ j (hj : j < bs.length), p j ≤ bs[j]

theorem bounded_tail {b : ℕ} {bs : List ℕ} {p : ℕ → ℕ} (h : Bounded (b :: bs) p) :
    Bounded bs (fun j => p (j + 1)) := fun j hj => h (j + 1) (by simp; omega)

theorem rank_lt {bs : List ℕ} {p : ℕ → ℕ} (h : Bounded bs p) : rank bs p < size bs := by
  induction bs generalizing p with
  | nil => simp [rank, size]
  | cons b bs ih =>
    have hh : p 0 ≤ b := h 0 (by simp)
    have ht := ih (bounded_tail h)
    have hm := Nat.mul_le_mul_left (b + 1) (Nat.succ_le_of_lt ht)
    simp only [rank, size, List.map_cons, List.prod_cons]
    dsimp only [size] at hm
    nlinarith

theorem rank_congr {bs : List ℕ} {p q : ℕ → ℕ}
    (h : ∀ j, j < bs.length → p j = q j) : rank bs p = rank bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    rw [rank, rank, h 0 (by simp), ih]
    intro j hj
    exact h (j + 1) (by simp; omega)

theorem rank_mono {bs : List ℕ} {p q : ℕ → ℕ}
    (h : ∀ j, j < bs.length → p j ≤ q j) : rank bs p ≤ rank bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    exact Nat.add_le_add (h 0 (by simp)) (Nat.mul_le_mul_left _
      (ih (fun j hj => h (j + 1) (by simp; omega))))

theorem rank_injective {bs : List ℕ} {p q : ℕ → ℕ}
    (hp : Bounded bs p) (hq : Bounded bs q) (he : rank bs p = rank bs q) :
    ∀ j, j < bs.length → p j = q j := by
  induction bs generalizing p q with
  | nil => simp
  | cons b bs ih =>
    have hp₀ : p 0 < b + 1 := Nat.lt_succ_of_le (hp 0 (by simp))
    have hq₀ : q 0 < b + 1 := Nat.lt_succ_of_le (hq 0 (by simp))
    have hhead := congrArg (fun n => n % (b + 1)) he
    simp only [rank, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp₀, Nat.mod_eq_of_lt hq₀] at hhead
    have htail : rank bs (fun j => p (j + 1)) = rank bs (fun j => q (j + 1)) := by
      simp only [rank, hhead, Nat.add_left_cancel_iff] at he
      exact Nat.eq_of_mul_eq_mul_left (by omega) he
    intro j hj
    cases j with
    | zero => exact hhead
    | succ j => exact ih (bounded_tail hp) (bounded_tail hq) htail j (by simp_all)

theorem rank_lt_of_last {bs : List ℕ} {p q : ℕ → ℕ}
    (hp : Bounded bs p) {d : ℕ} (hd : d < bs.length) (hpd : p d < q d)
    (hhigh : ∀ e, d < e → e < bs.length → p e = q e) : rank bs p < rank bs q := by
  induction bs generalizing p q d with
  | nil => simp at hd
  | cons b bs ih =>
    cases d with
    | zero =>
      have he : rank bs (fun j => p (j + 1)) = rank bs (fun j => q (j + 1)) :=
        rank_congr (fun j hj => hhigh (j + 1) (by omega) (by simp; omega))
      simp only [rank, he]
      omega
    | succ d =>
      have ht := ih (bounded_tail hp) (d := d) (by simp_all) hpd
        (fun e he he' => hhigh (e + 1) (by omega) (by simp; omega))
      have hh : p 0 ≤ b := hp 0 (by simp)
      have hm := Nat.mul_le_mul_left (b + 1) (Nat.succ_le_of_lt ht)
      simp only [rank]
      nlinarith

end GeneralizedKServer.UpperBound.Profile
