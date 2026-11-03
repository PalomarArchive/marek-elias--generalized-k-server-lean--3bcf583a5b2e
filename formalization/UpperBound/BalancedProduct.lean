module

public import UpperBound.CategoryBudget

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Discrete balancing of the retained-anchor product (Lemma 11.1)

A maximum exists on the finite set of tuples with bounded sum. It exhausts the
budget, and moving a unit between entries differing by at least two improves it.
-/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound.BalancedProduct
variable {k : ℕ}

def weight (q : Fin k → ℕ) : ℝ := ∏ i, (1 + 2 * q i : ℝ)

def candidates (k n : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin k → Fin (n + 1))).image (fun q i => (q i).val)).filter
    (fun q => (∑ i, q i) ≤ n)

theorem mem_candidates (n : ℕ) (q : Fin k → ℕ) : q ∈ candidates k n ↔ (∑ i, q i) ≤ n := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro hq
    refine Finset.mem_filter.mpr ⟨?_, hq⟩
    let q' : Fin k → Fin (n + 1) := fun i => ⟨q i, by
      have hi := (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hq
      omega⟩
    exact Finset.mem_image.mpr ⟨q', Finset.mem_univ _, rfl⟩

theorem exists_maximizer (n : ℕ) : ∃ q : Fin k → ℕ,
    (∑ i, q i) ≤ n ∧ ∀ p : Fin k → ℕ, (∑ i, p i) ≤ n → weight p ≤ weight q := by
  have hn : (candidates k n).Nonempty := ⟨fun _ => 0, (mem_candidates n _).mpr (by simp)⟩
  obtain ⟨q, hq, hmax⟩ := (candidates k n).exists_max_image weight hn
  exact ⟨q, (mem_candidates n q).mp hq, fun p hp => hmax p ((mem_candidates n p).mpr hp)⟩

theorem sum_split (q : Fin k → ℕ) (i : Fin k) :
    (∑ j, q j) = q i + ∑ j ∈ Finset.univ.erase i, q j :=
  (Finset.add_sum_erase _ q (Finset.mem_univ i)).symm

theorem weight_split (q : Fin k → ℕ) (i : Fin k) :
    weight q = (1 + 2 * q i : ℝ) * ∏ j ∈ Finset.univ.erase i, (1 + 2 * q j : ℝ) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem sum_pair (q : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) :
    (∑ l, q l) = q i + q j + ∑ l ∈ (Finset.univ.erase i).erase j, q l := by
  rw [sum_split q i, ← Finset.add_sum_erase _ q (show j ∈ Finset.univ.erase i by simp [hij.symm])]
  omega

theorem weight_pair (q : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) :
    weight q = (1 + 2 * q i : ℝ) * (1 + 2 * q j : ℝ) *
      ∏ l ∈ (Finset.univ.erase i).erase j, (1 + 2 * q l : ℝ) := by
  rw [weight_split q i, ← Finset.mul_prod_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm])]
  ring

theorem maximizer_full (hk : 0 < k) (n : ℕ) (q : Fin k → ℕ) (hq : (∑ i, q i) ≤ n)
    (hmax : ∀ p : Fin k → ℕ, (∑ i, p i) ≤ n → weight p ≤ weight q) : (∑ i, q i) = n := by
  classical
  by_contra he
  let i : Fin k := ⟨0, hk⟩
  let p := Function.update q i (q i + 1)
  have hs : (∑ j, p j) = (∑ j, q j) + 1 := by
    rw [sum_split p i, sum_split q i]
    have he : (∑ j ∈ Finset.univ.erase i, p j) = ∑ j ∈ Finset.univ.erase i, q j :=
      Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
    simp only [he, p, Function.update_self]
    omega
  have hb := hmax p (by omega)
  rw [weight_split p i, weight_split q i] at hb
  have hp : (∏ j ∈ Finset.univ.erase i, (1 + 2 * p j : ℝ)) =
      ∏ j ∈ Finset.univ.erase i, (1 + 2 * q j : ℝ) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [show p j = q j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [hp] at hb
  simp only [p, Function.update_self, Nat.cast_add, Nat.cast_one] at hb
  have hpos : 0 < ∏ j ∈ Finset.univ.erase i, (1 + 2 * q j : ℝ) := Finset.prod_pos (fun _ _ => by positivity)
  nlinarith

theorem maximizer_balanced (n : ℕ) (q : Fin k → ℕ) (hq : (∑ i, q i) ≤ n)
    (hmax : ∀ p : Fin k → ℕ, (∑ i, p i) ≤ n → weight p ≤ weight q) : ∀ i j, q i ≤ q j + 1 := by
  classical
  intro i j
  by_contra hbad
  have hbig : q j + 2 ≤ q i := by omega
  have hij : i ≠ j := by intro he; subst j; omega
  have hi : 1 ≤ q i := by omega
  let p := Function.update (Function.update q i (q i - 1)) j (q j + 1)
  have hpi : p i = q i - 1 := by simp [p, hij]
  have hpj : p j = q j + 1 := by simp [p]
  have he (l : Fin k) (hl : l ∈ (Finset.univ.erase i).erase j) : p l = q l := by
    obtain ⟨hlj, hli, _⟩ := Finset.mem_erase.mp hl |>.imp_right Finset.mem_erase.mp
    simp [p, Function.update_of_ne hlj, Function.update_of_ne hli]
  have hs : (∑ l, p l) = ∑ l, q l := by
    calc
      _ = p i + p j + ∑ l ∈ (Finset.univ.erase i).erase j, p l := sum_pair p i j hij
      _ = (q i - 1) + (q j + 1) + ∑ l ∈ (Finset.univ.erase i).erase j, q l := by
        rw [hpi, hpj, Finset.sum_congr rfl he]
      _ = q i + q j + ∑ l ∈ (Finset.univ.erase i).erase j, q l := by omega
      _ = _ := (sum_pair q i j hij).symm
  have hb := hmax p (by rw [hs]; exact hq)
  rw [weight_pair p i j hij, weight_pair q i j hij, hpi, hpj] at hb
  have hp : (∏ l ∈ (Finset.univ.erase i).erase j, (1 + 2 * p l : ℝ)) =
      ∏ l ∈ (Finset.univ.erase i).erase j, (1 + 2 * q l : ℝ) := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [he l hl]
  rw [hp] at hb
  have hpos : 0 < ∏ l ∈ (Finset.univ.erase i).erase j, (1 + 2 * q l : ℝ) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have hpair := (mul_le_mul_iff_left₀ hpos).mp hb
  have hbig' : (q j : ℝ) + 2 ≤ q i := by exact_mod_cast hbig
  push_cast [Nat.cast_sub hi] at hpair
  nlinarith

end GeneralizedKServer.UpperBound.BalancedProduct
