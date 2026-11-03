module

public import UpperBound.BallQuotients

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # A finite binary ultrametric hierarchy, retaining zero-distance labels

Binary splits may retain the parent's radius on one child. This avoids any
restriction on branching rank, and also permits formal zero-radius splits.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.Hierarchy
universe u
variable {T : Type u} [PseudoMetricSpace T] [IsUltrametricDist T]

def radius (S : Finset T) (hS : S.Nonempty) : ℝ :=
  (S ×ˢ S).sup' (hS.product hS) (fun p => dist p.1 p.2)

omit [IsUltrametricDist T] in
theorem dist_le_radius {S : Finset T} (hS : S.Nonempty) {a b : T} (ha : a ∈ S) (hb : b ∈ S) :
    dist a b ≤ radius S hS := by
  exact Finset.le_sup' (fun p : T × T => dist p.1 p.2) (show (a, b) ∈ S ×ˢ S from Finset.mem_product.mpr ⟨ha, hb⟩)

omit [IsUltrametricDist T] in
theorem radius_nonneg {S : Finset T} (hS : S.Nonempty) : 0 ≤ radius S hS := by
  obtain ⟨a, ha⟩ := hS
  simpa only [dist_self] using! dist_le_radius ⟨a, ha⟩ ha ha

omit [IsUltrametricDist T] in
theorem radius_le {S : Finset T} (hS : S.Nonempty) {R : ℝ}
    (h : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ R) : radius S hS ≤ R := by
  apply Finset.sup'_le
  rintro ⟨a, b⟩ hab
  exact h a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2

omit [IsUltrametricDist T] in
theorem radius_mono {S V : Finset T} (hS : S.Nonempty) (hV : V.Nonempty) (h : S ⊆ V) :
    radius S hS ≤ radius V hV := radius_le hS (fun _ ha _ hb => dist_le_radius hV (h ha) (h hb))

omit [IsUltrametricDist T] in
theorem radius_singleton (a : T) : radius {a} (Finset.singleton_nonempty a) = 0 := by
  simp [radius]

theorem exists_split {S : Finset T} (hS : S.Nonempty) (hcard : 1 < S.card) :
    ∃ L R : Finset T, L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L ∪ R = S ∧
      L.card < S.card ∧ R.card < S.card ∧
      ∀ a ∈ L, ∀ b ∈ R, dist a b = radius S hS := by
  have make (L : Finset T) (hLS : L ⊆ S) (hL : L.Nonempty) (hout : (S \ L).Nonempty)
      (hc : ∀ a ∈ L, ∀ b ∈ S \ L, dist a b = radius S hS) :
      ∃ L R : Finset T, L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L ∪ R = S ∧
        L.card < S.card ∧ R.card < S.card ∧
        ∀ a ∈ L, ∀ b ∈ R, dist a b = radius S hS := by
    refine ⟨L, S \ L, hL, hout, ?_, Finset.union_sdiff_of_subset hLS, ?_, ?_, hc⟩
    · exact Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_sdiff.mp hb).2 ha)
    · apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hLS, ?_⟩
      intro he
      simp [he] at hout
    · apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro he
      obtain ⟨a, ha⟩ := hL
      have hmem : a ∈ S \ L := by rw [he]; exact hLS ha
      exact (Finset.mem_sdiff.mp hmem).2 ha
  by_cases hpos : 0 < radius S hS
  · obtain ⟨⟨p, q⟩, hpq, heq⟩ := Finset.exists_mem_eq_sup' (hS.product hS) (fun p => dist p.1 p.2)
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    let L := S.filter (fun a => dist p a < radius S hS)
    apply make L (Finset.filter_subset _ _) ⟨p, by simp [L, hp, hpos]⟩
    · refine ⟨q, Finset.mem_sdiff.mpr ⟨hq, ?_⟩⟩
      simp only [L, Finset.mem_filter, not_and, not_lt]
      intro _
      exact le_of_eq heq
    · intro a ha b hb
      obtain ⟨haS, hpa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbS, hbL⟩ := Finset.mem_sdiff.mp hb
      have hpb : radius S hS ≤ dist p b := by
        by_contra hn
        exact hbL (Finset.mem_filter.mpr ⟨hbS, by linarith⟩)
      apply le_antisymm (dist_le_radius hS haS hbS)
      have htri := dist_triangle_max p a b
      exact (le_max_iff.mp (hpb.trans htri)).resolve_left (not_le.mpr hpa)
  · have hS' := hS
    obtain ⟨p, hp⟩ := hS'
    have hzero : radius S hS = 0 := le_antisymm (le_of_not_gt hpos) (radius_nonneg hS)
    apply make {p} (Finset.singleton_subset_iff.mpr hp) (Finset.singleton_nonempty p)
    · have : 0 < (S \ {p}).card := by simp [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp)]; omega
      exact Finset.card_pos.mp this
    · intro a ha b hb
      have hle := dist_le_radius hS ((Finset.singleton_subset_iff.mpr hp) ha) (Finset.mem_sdiff.mp hb).1
      exact le_antisymm hle (hzero ▸ dist_nonneg)

end GeneralizedKServer.UpperBound.Hierarchy
