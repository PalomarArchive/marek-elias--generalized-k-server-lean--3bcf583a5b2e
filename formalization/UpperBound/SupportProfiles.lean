module

public import UpperBound.SupportBounds
public import UpperBound.WitnessBudget

/-! # Refined component profiles and witness constants

The profile has entries binomial(k,k-d) * b(k-d), in increasing dimension order.
Its box size is exactly the product H_k in equation (8); F_k = H_k ^ H_k.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace GeneralizedKServer.UpperBound
open scoped BigOperators
namespace SupportRecurrence

def profile (k : ℕ) : List ℕ :=
  List.ofFn (fun d : Fin k => k.choose (k - d.val) * b (k - d.val))

def H (k : ℕ) : ℕ := Profile.size (profile k)
def F (k : ℕ) : ℕ := H k ^ H k

@[simp] theorem profile_length (k : ℕ) : (profile k).length = k := by simp [profile]

@[simp] theorem profile_get (k d : ℕ) (hd : d < (profile k).length) :
    (profile k)[d] = k.choose (k - d) * b (k - d) := by simp only [profile, List.getElem_ofFn]

/-- Equation (8), with support sizes 1 through k. -/
theorem H_eq_prod (k : ℕ) : H k = ∏ s ∈ Finset.Ico 1 (k + 1), (k.choose s * b s + 1) := by
  unfold H Profile.size profile
  rw [List.map_ofFn, List.prod_ofFn]
  have h := prod_reverse_supports (fun s => k.choose s * b s + 1) (k + 1)
  simp only [Nat.add_sub_cancel] at h
  exact h

theorem H_pos (k : ℕ) : 0 < H k := by
  rw [H_eq_prod]
  exact Finset.prod_pos (fun _ _ => Nat.zero_lt_succ _)
theorem F_pos (k : ℕ) : 0 < F k := pow_pos (H_pos k) _

/-- Binary hierarchy pruning gives a bound no larger than the stated H^H. -/
theorem witnessBudget_le (k r : ℕ) : witnessBudget (H k) r ≤ F k := by
  have hpos := H_pos k
  by_cases he : H k = 1
  · simp [witnessBudget, F, he]
  · have htwo : 2 ≤ H k := by omega
    exact (Nat.pow_le_pow_left htwo _).trans (Nat.pow_le_pow_right hpos (by omega))

@[simp] theorem H_zero : H 0 = 1 := by simp [H, Profile.size, profile]
@[simp] theorem F_zero : F 0 = 1 := by simp [F]
@[simp] theorem H_one : H 1 = 2 := by norm_num [H, Profile.size, profile, List.ofFn_succ]
@[simp] theorem F_one : F 1 = 4 := by norm_num [F]
@[simp] theorem H_two : H 2 = 63 := by norm_num [H, Profile.size, profile, List.ofFn_succ]

end SupportRecurrence

namespace StandardGenerated
universe u
variable {k : ℕ} {A : Fin k → Type u}

theorem profile_bounded {S : Finset (Flat A)} (h : StandardGenerated k S) :
    Profile.Bounded (SupportRecurrence.profile k) (Flat.count S) := by
  intro d hd
  have hdk : d < k := by simpa only [SupportRecurrence.profile_length] using hd
  have hh := h.dimension_count_le (k - d) (Nat.sub_le _ _)
  have he : k - (k - d) = d := by omega
  simpa only [he, SupportRecurrence.profile_get] using hh

def supportRank (S : Finset (Flat A)) : ℕ := Profile.rank (SupportRecurrence.profile k) (Flat.count S)

theorem supportRank_lt {S : Finset (Flat A)} (h : StandardGenerated k S) :
    supportRank S < SupportRecurrence.H k := Profile.rank_lt h.profile_bounded

theorem supportRank_image_le {B : Fin k → Type u} (q : ∀ i, A i → B i) (S : Finset (Flat A)) :
    supportRank (Flat.image q S) ≤ supportRank S :=
  Profile.rank_mono (fun j _ => Flat.image_count_le q S j)

theorem supportRank_strict {S T : Finset (Flat A)} (hS : StandardGenerated k S)
    (hT : StandardGenerated k T) (hc : Components.Covers S T) (hne : S ≠ T) :
    supportRank S < supportRank T :=
  Flat.rank_lt_of_covers hS.antichain hT.proper hc hne (SupportRecurrence.profile k)
    (SupportRecurrence.profile_length k).symm hS.profile_bounded

end StandardGenerated
end GeneralizedKServer.UpperBound
