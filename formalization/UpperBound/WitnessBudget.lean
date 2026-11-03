module

public import UpperBound.Profiles

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace GeneralizedKServer.UpperBound

def witnessBudget (H r : ℕ) : ℕ := 2 ^ (H - 1 - r)

theorem witnessBudget_pos (H r : ℕ) : 0 < witnessBudget H r := by unfold witnessBudget; positivity

theorem witnessBudget_antitone (H : ℕ) {r s : ℕ} (h : r ≤ s) : witnessBudget H s ≤ witnessBudget H r :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem witnessBudget_branch {H r s t : ℕ} (hs : s < H) (_ht : t < H) (hrs : r < s) (hrt : r < t) :
    witnessBudget H s + witnessBudget H t ≤ witnessBudget H r := by
  have hbs := witnessBudget_antitone H (show r + 1 ≤ s by omega)
  have hbt := witnessBudget_antitone H (show r + 1 ≤ t by omega)
  have he : H - 1 - r = (H - 1 - (r + 1)) + 1 := by omega
  have hb : witnessBudget H r = 2 * witnessBudget H (r + 1) := by
    simp only [witnessBudget, he, pow_succ]
    omega
  omega

theorem witnessBudget_le_F (k D r : ℕ) : witnessBudget (Constants.H k D) r ≤ Constants.F k D := by
  have hpos := Constants.H_pos k D
  by_cases he : Constants.H k D = 1
  · simp [witnessBudget, Constants.F, he]
  · have htwo : 2 ≤ Constants.H k D := by omega
    exact (Nat.pow_le_pow_left htwo _).trans (Nat.pow_le_pow_right hpos (by omega))

end GeneralizedKServer.UpperBound
