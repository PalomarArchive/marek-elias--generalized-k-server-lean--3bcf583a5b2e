module

public import UpperBound.SelectionRelations
public import UpperBound.WitnessBudget

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Bounded supports for the exact hierarchy relations

At a binary intersection we retain one child if it already gives the output.
Otherwise both child ranks are strictly larger than the output rank. Induction
gives `2^(H-1-rank)` original labels, hence the manuscript's `F = H^H`.
This proves the witness bound without a separate minimal-tree pruning argument.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound
universe u v
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
variable {T : Type v} [PseudoMetricSpace T] [IsUltrametricDist T]

namespace Realizes

omit [IsUltrametricDist T] in
theorem project_exact (req : T → Cross X) (S J : Finset T) (hS : S.Nonempty)
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hle : r ≤ R)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ r) (V : Finset (Flat (BallAlphabet X r hr)))
    (hV : ∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req S J r hr z) :
    ∀ z, z ∈ Flat.unionCarrier (Flat.image (fun _ => Balls.project hr hR hle) V) ↔ Realizes req S J R hR z := by
  intro z
  rw [Flat.image_carrier _ (fun _ => Balls.project_surjective hr hR hle)]
  rw [Realizes.project_iff req S J hS hr hR hle hdiam z]
  exact exists_congr (fun y => and_congr_left (fun _ => hV y))

omit [IsUltrametricDist T] in
theorem drop_right_iff (req : T → Cross X) {L R J : Finset T} (hdis : Disjoint L R)
    (hj : J ⊆ L) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ a ∈ L, ∀ b ∈ R, dist a b = r) (z : Config (BallAlphabet X r hr)) :
    Realizes req (L ∪ R) J r hr z ↔ Realizes req L J r hr z := by
  simpa only [Finset.union_empty, and_iff_left (Realizes.empty req R r hr z)] using!
    split_iff req hdis hj (Finset.empty_subset R) hr hc z

omit [IsUltrametricDist T] in
theorem drop_left_iff (req : T → Cross X) {L R J : Finset T} (hdis : Disjoint L R)
    (hj : J ⊆ R) {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ a ∈ L, ∀ b ∈ R, dist a b = r) (z : Config (BallAlphabet X r hr)) :
    Realizes req (L ∪ R) J r hr z ↔ Realizes req R J r hr z := by
  simpa only [Finset.empty_union, and_iff_right (Realizes.empty req L r hr z)] using!
    split_iff req hdis (Finset.empty_subset L) hj hr hc z

end Realizes

/-- The hierarchy argument needs only a finite, strictly monotone relation rank. -/
structure RelationRank (k : ℕ) where
  size : ℕ
  Valid : {A : Fin k → Type u} → Finset (Flat A) → Prop
  rank : {A : Fin k → Type u} → Finset (Flat A) → ℕ
  inter_valid : ∀ {A : Fin k → Type u} {S T : Finset (Flat A)}, Valid S → Valid T → Valid (Flat.inter S T)
  image_valid : ∀ {A B : Fin k → Type u} (q : ∀ i, A i → B i) {S : Finset (Flat A)},
    (∀ i, Function.Surjective (q i)) → Valid S → Valid (Flat.image q S)
  rank_lt : ∀ {A : Fin k → Type u} {S : Finset (Flat A)}, Valid S → rank S < size
  rank_image_le : ∀ {A B : Fin k → Type u} (q : ∀ i, A i → B i) (S : Finset (Flat A)),
    rank (Flat.image q S) ≤ rank S
  rank_strict : ∀ {A : Fin k → Type u} {S T : Finset (Flat A)}, Valid S → Valid T →
    Components.Covers S T → S ≠ T → rank S < rank T

theorem exists_ranked_relation_witness (model : RelationRank.{u} k) (req : T → Cross X)
    (hleaf : ∀ a, model.Valid (Flat.cross (Realizes.requestCross (req a))))
    (S : Finset T) (hS : S.Nonempty) :
    ∃ V : Finset (Flat (BallAlphabet X (Hierarchy.radius S hS) (Hierarchy.radius_nonneg hS))),
      model.Valid V ∧
      (∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req S S _ _ z) ∧
      ∃ J ⊆ S, J.card ≤ witnessBudget model.size (model.rank V) ∧
        ∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req S J _ _ z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hone : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hone
      have base : ∃ V : Finset (Flat (BallAlphabet X 0 (le_refl 0))), model.Valid V ∧
          (∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req {a} {a} 0 (le_refl 0) z) ∧
          ∃ J ⊆ {a}, J.card ≤ witnessBudget model.size (model.rank V) ∧
            ∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req {a} J 0 (le_refl 0) z := by
        let V := Flat.cross (Realizes.requestCross (req a))
        have hexact : ∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req {a} {a} 0 (le_refl 0) z :=
          fun z => (Flat.cross_carrier _ z).trans (Realizes.singleton_iff req a z).symm
        exact ⟨V, hleaf a, hexact,
          {a}, Finset.Subset.refl _, by simpa using! witnessBudget_pos model.size (model.rank V), hexact⟩
      have transfer (r : ℝ) (hr : 0 ≤ r) (he : r = 0) :
          ∃ V : Finset (Flat (BallAlphabet X r hr)), model.Valid V ∧
          (∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req {a} {a} r hr z) ∧
          ∃ J ⊆ {a}, J.card ≤ witnessBudget model.size (model.rank V) ∧
            ∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req {a} J r hr z := by
        subst r
        exact base
      exact transfer _ _ (Hierarchy.radius_singleton a)
    have htwo : 1 < S.card := by have := Finset.card_pos.mpr hS; omega
    obtain ⟨L, R, hL, hR, hdis, hLR, hLc, hRc, hcross⟩ := Hierarchy.exists_split hS htwo
    have hLS : L ⊆ S := hLR ▸ Finset.subset_union_left
    have hRS : R ⊆ S := hLR ▸ Finset.subset_union_right
    obtain ⟨VL, hVL, eL, JL, hjL, hcL, eJL⟩ := ih L (Finset.ssubset_iff_subset_ne.mpr
      ⟨hLS, fun h => by rw [h] at hLc; omega⟩) hL
    obtain ⟨VR, hVR, eR, JR, hjR, hcR, eJR⟩ := ih R (Finset.ssubset_iff_subset_ne.mpr
      ⟨hRS, fun h => by rw [h] at hRc; omega⟩) hR
    let r := Hierarchy.radius S hS
    let hr := Hierarchy.radius_nonneg hS
    let qL : ∀ i, BallAlphabet X (Hierarchy.radius L hL) (Hierarchy.radius_nonneg hL) i → BallAlphabet X r hr i :=
      fun _ => Balls.project (Hierarchy.radius_nonneg hL) hr (Hierarchy.radius_mono hL hS hLS)
    let qR : ∀ i, BallAlphabet X (Hierarchy.radius R hR) (Hierarchy.radius_nonneg hR) i → BallAlphabet X r hr i :=
      fun _ => Balls.project (Hierarchy.radius_nonneg hR) hr (Hierarchy.radius_mono hR hS hRS)
    let PL := Flat.image qL VL
    let PR := Flat.image qR VR
    have hPL : model.Valid PL  := model.image_valid qL (fun _ => Balls.project_surjective _ _ _) hVL
    have hPR : model.Valid PR  := model.image_valid qR (fun _ => Balls.project_surjective _ _ _) hVR
    have projectL (J : Finset T) (e : ∀ z, z ∈ Flat.unionCarrier VL ↔ Realizes req L J _ _ z) :
        ∀ z, z ∈ Flat.unionCarrier PL ↔ Realizes req L J r hr z :=
      Realizes.project_exact req L J hL _ _ _ (fun _ ha _ hb => Hierarchy.dist_le_radius hL ha hb) VL e
    have projectR (J : Finset T) (e : ∀ z, z ∈ Flat.unionCarrier VR ↔ Realizes req R J _ _ z) :
        ∀ z, z ∈ Flat.unionCarrier PR ↔ Realizes req R J r hr z :=
      Realizes.project_exact req R J hR _ _ _ (fun _ ha _ hb => Hierarchy.dist_le_radius hR ha hb) VR e
    let V := Flat.inter PL PR
    have hV : model.Valid V := model.inter_valid hPL hPR
    have exactV : ∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req S S r hr z := by
      intro z
      rw [Flat.inter_carrier, Set.mem_inter_iff, projectL L eL z, projectR R eR z]
      simpa only [hLR] using! (Realizes.split_iff req hdis (Finset.Subset.refl L) (Finset.Subset.refl R) hr hcross z).symm
    refine ⟨V, hV, exactV, ?_⟩
    by_cases heL : V = PL
    · refine ⟨JL, hjL.trans hLS, hcL.trans ?_, ?_⟩
      · apply witnessBudget_antitone
        simpa only [heL] using! (model.rank_image_le qL VL)
      · intro z
        rw [heL, projectL JL eJL z]
        simpa only [hLR] using! (Realizes.drop_right_iff req hdis hjL hr hcross z).symm
    by_cases heR : V = PR
    · refine ⟨JR, hjR.trans hRS, hcR.trans ?_, ?_⟩
      · apply witnessBudget_antitone
        simpa only [heR] using! (model.rank_image_le qR VR)
      · intro z
        rw [heR, projectR JR eJR z]
        simpa only [hLR] using! (Realizes.drop_left_iff req hdis hjR hr hcross z).symm
    have hl : model.rank V < model.rank VL :=
      (model.rank_strict hV hPL (Flat.inter_covers_left PL PR) heL).trans_le (model.rank_image_le qL VL)
    have hr' : model.rank V < model.rank VR :=
      (model.rank_strict hV hPR (Flat.inter_covers_right PL PR) heR).trans_le (model.rank_image_le qR VR)
    refine ⟨JL ∪ JR, Finset.union_subset (hjL.trans hLS) (hjR.trans hRS), ?_, ?_⟩
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hcL hcR).trans
        (witnessBudget_branch (model.rank_lt hVL) (model.rank_lt hVR) hl hr'))
    · intro z
      rw [Flat.inter_carrier, Set.mem_inter_iff, projectL JL eJL z, projectR JR eJR z]
      simpa only [hLR] using! (Realizes.split_iff req hdis hjL hjR hr hcross z).symm


/-- The original arbitrary-cross rank is an instance of the shared hierarchy interface. -/
def generatedRelationRank (k D : ℕ) : RelationRank.{u} k where
  size := Constants.H k D
  Valid := Generated k D
  rank := Generated.rank (D := D)
  inter_valid := Generated.inter
  image_valid := by
    intro A B q S hq h
    exact .image q hq h
  rank_lt := Generated.rank_lt
  rank_image_le := by
    intro A B q S
    exact Generated.rank_image_le q
  rank_strict := Generated.rank_strict

theorem exists_relation_witness (req : T → Cross X) (hwidth : ∀ a, (req a).card ≤ D)
    (S : Finset T) (hS : S.Nonempty) :
    ∃ V : Finset (Flat (BallAlphabet X (Hierarchy.radius S hS) (Hierarchy.radius_nonneg hS))),
      Generated k D V ∧
      (∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req S S _ _ z) ∧
      ∃ J ⊆ S, J.card ≤ witnessBudget (Constants.H k D) (Generated.rank (D := D) V) ∧
        ∀ z, z ∈ Flat.unionCarrier V ↔ Realizes req S J _ _ z := by
  exact exists_ranked_relation_witness (generatedRelationRank k D) req
    (fun a => Flat.cross_generated _ (Finset.card_image_le.trans (hwidth a))) S hS

end GeneralizedKServer.UpperBound
