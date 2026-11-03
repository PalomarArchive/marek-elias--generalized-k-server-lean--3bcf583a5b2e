module

public import UpperBound.LinkageThresholds

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Radial ultrametric symbols and finite named pseudoultrametrics -/

noncomputable section
attribute [local instance] Classical.propDecidable
open scoped NNReal
namespace GeneralizedKServer.UpperBound

structure Radial where
  cost : ℝ≥0
  deriving DecidableEq

namespace Radial
@[ext] theorem ext {a b : Radial} (h : a.cost = b.cost) : a = b := by cases a; cases b; congr
instance : Zero Radial := ⟨⟨0⟩⟩

def distance (a b : Radial) : ℝ := if a = b then 0 else max (a.cost : ℝ) b.cost

theorem nonneg (a b : Radial) : 0 ≤ distance a b := by unfold distance; split <;> positivity

theorem triangle_max (a b c : Radial) : distance a c ≤ max (distance a b) (distance b c) := by
  by_cases hac : a = c
  · subst c
    rw [distance, if_pos rfl]
    exact (nonneg a b).trans (le_max_left _ _)
  · by_cases hab : a = b
    · subst b; exact le_max_right _ _
    · by_cases hbc : b = c
      · subst c; exact le_max_left _ _
      · simp only [distance, if_neg hac, if_neg hab, if_neg hbc]
        exact max_le ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _))

instance : MetricSpace Radial where
  dist := distance
  dist_self a := by simp [distance]
  dist_comm a b := by simp [distance, eq_comm, max_comm]
  dist_triangle a b c := (triangle_max a b c).trans (max_le_add_of_nonneg (nonneg a b) (nonneg b c))
  eq_of_dist_eq_zero := by
    intro a b h
    by_contra hn
    rw [distance, if_neg hn] at h
    have ha : (a.cost : ℝ) = 0 := le_antisymm (h ▸ le_max_left _ _) a.cost.coe_nonneg
    have hb : (b.cost : ℝ) = 0 := le_antisymm (h ▸ le_max_right _ _) b.cost.coe_nonneg
    exact hn (ext (NNReal.eq (ha.trans hb.symm)))

instance : IsUltrametricDist Radial := ⟨triangle_max⟩

theorem dist_le_cost (a b : Radial) : dist a b ≤ max (a.cost : ℝ) b.cost := by
  change distance a b ≤ _
  unfold distance
  split
  · positivity
  · exact le_rfl

@[simp] theorem dist_zero (a : Radial) : dist a 0 = a.cost := by
  change (if a = 0 then 0 else max (a.cost : ℝ) (0 : Radial).cost) = _
  by_cases h : a = 0
  · simp [h]; rfl
  · rw [if_neg h]
    exact max_eq_left a.cost.coe_nonneg

@[simp] theorem zero_dist (a : Radial) : dist 0 a = a.cost := by rw [dist_comm, dist_zero]

end Radial

structure NameMetric (P : ℕ) where
  dist : Fin P → Fin P → ℝ
  nonneg : ∀ a b, 0 ≤ dist a b
  self : ∀ a, dist a a = 0
  comm : ∀ a b, dist a b = dist b a
  triangle : ∀ a b c, dist a c ≤ max (dist a b) (dist b c)

namespace NameMetric
instance {P : ℕ} : CoeFun (NameMetric P) (fun _ => Fin P → Fin P → ℝ) := ⟨NameMetric.dist⟩

def ofLinkage {P : ℕ} (q : Fin P → Fin P → ℝ) (hq : ∀ a b, q a b = q b a) : NameMetric P where
  dist := SingleLinkage.distance q
  nonneg := SingleLinkage.nonneg q
  self := SingleLinkage.self q
  comm := SingleLinkage.comm q hq
  triangle := SingleLinkage.triangle_max q

theorem ball_congr {P : ℕ} (u : NameMetric P) {x y : Fin P} {r : ℝ} (hxy : u x y < r) (j : Fin P) :
    u j x < r ↔ u j y < r := by
  constructor
  · intro h; exact (u.triangle j x y).trans_lt (max_lt h hxy)
  · intro h; exact (u.triangle j y x).trans_lt (max_lt h (by simpa only [u.comm y x] using! hxy))

theorem ball_eq_distance {P : ℕ} (u : NameMetric P) {x y z : Fin P} (hz : u x z < u x y) : u z y = u x y := by
  apply le_antisymm
  · exact (u.triangle z x y).trans (max_le (by rw [u.comm z x]; exact hz.le) le_rfl)
  · exact (le_max_iff.mp (u.triangle x z y)).resolve_left (not_le.mpr hz)

end NameMetric
end GeneralizedKServer.UpperBound
