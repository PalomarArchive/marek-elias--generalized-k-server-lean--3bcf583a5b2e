module

public import UpperBound.StandardRelations
public import UpperBound.SupportRecurrence

/-! # Support-wise bounds for canonical components (Theorem 3.1)

A strong induction on the retained support size surrounds the structural
expression induction. Core identities let the existing rank/count derivation
apply at dimension `k - |I|`, without changing the ambient coordinate type.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable

namespace GeneralizedKServer.UpperBound.StandardGenerated
open scoped BigOperators
open SupportRecurrence
universe u

/-- The ambient dimension is universally quantified outside the support-size
induction. In particular `b r` has no hidden dependence on the ambient `k`. -/
theorem support_bound (r : ℕ) : ∀ {k : ℕ} {A : Fin k → Type u} {S : Finset (Flat A)},
    StandardGenerated k S → ∀ I : Finset (Fin k), I.card = r →
      (S.filter (fun f => f.support = I)).card ≤ b r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro k A S hS I hI
    by_cases hr : r = 0
    · subst r
      have he : S.filter (fun f => f.support = I) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨hf, hs⟩ := Finset.mem_filter.mp hf
        have hp := Flat.support_nonempty_of_proper hS.proper hf
        have := Finset.card_pos.mpr hp
        rw [hs] at this
        omega
      simp [he]
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hrk : r ≤ k := by
      have := Finset.card_le_card (Finset.subset_univ I)
      simpa only [Finset.card_univ, Fintype.card_fin, hI] using this
    let d := k - r
    let bs := tail r
    have hdr : d + r = k := Nat.sub_add_cancel hrk
    have hlen : k ≤ d + 1 + bs.length := by simp only [bs, tail_length]; omega
    have tailBound {A : Fin k → Type u} {S : Finset (Flat A)} (h : StandardGenerated k S) :
        Profile.Bounded bs (fun j => Flat.count (Flat.core I S) (d + 1 + j)) := by
      intro j hj
      have hjr : j < r - 1 := by simpa only [bs, tail_length] using hj
      have hs : r - 1 - j < r := by omega
      have hc := Flat.core_count_le I S (d + 1 + j) (r - 1 - j) (b (r - 1 - j))
        (by omega) (fun J hJ => ih _ hs h J (Finset.mem_powersetCard.mp hJ).2)
      simpa only [bs, tail_get, hI] using hc
    have deriv {A : Fin k → Type u} {S : Finset (Flat A)} (h : StandardGenerated k S) :
        RankDerivation r bs.sum (Profile.size bs)
          (Profile.rank bs (fun j => Flat.count (Flat.core I S) (d + 1 + j)))
          (Flat.count (Flat.core I S) d) := by
      induction h with
      | leaf R hR =>
        exact .leaf _ _ (Profile.rank_lt (tailBound (.leaf R hR)))
          ((Finset.card_filter_le _ _).trans ((Flat.core_cross_card_le I hR).trans_eq hI))
      | @image A B S q hq input hder =>
        rw [Flat.core_image]
        exact .image hder (Profile.rank_mono (fun j _ => Flat.image_count_le q (Flat.core I S) _))
          (Flat.image_count_le q (Flat.core I S) d)
      | @inter A S T left right hleft hright =>
        have whole := StandardGenerated.inter left right
        have anti := (whole.core I).antichain
        have hleftRank := Flat.rank_le_of_covers anti (left.core I).proper
          (by rw [Flat.core_inter]; exact Flat.inter_covers_left _ _) bs (d + 1) hlen (tailBound whole)
        have hrightRank := Flat.rank_le_of_covers anti (right.core I).proper
          (by rw [Flat.core_inter]; exact Flat.inter_covers_right _ _) bs (d + 1) hlen (tailBound whole)
        have eqCounts {V : Finset (Flat A)} (hv : StandardGenerated k V)
            (he : Profile.rank bs (fun j => Flat.count (Flat.core I (Flat.inter S T)) (d + 1 + j)) =
              Profile.rank bs (fun j => Flat.count (Flat.core I V) (d + 1 + j))) :
            ∀ e, d < e → Flat.count (Flat.core I (Flat.inter S T)) e = Flat.count (Flat.core I V) e := by
          intro e he'
          by_cases hek : e < k
          · have hidx : e - (d + 1) < bs.length := by simp only [bs, tail_length]; omega
            have hh := Profile.rank_injective (tailBound whole) (tailBound hv) he _ hidx
            simpa only [Nat.add_sub_of_le (show d + 1 ≤ e by omega)] using hh
          · rw [Flat.count_zero (whole.core I).proper (by omega), Flat.count_zero (hv.core I).proper (by omega)]
        refine .inter hleft hright hleftRank hrightRank ?_ ?_ ?_
        · intro he
          have hc := Flat.inter_count_le_of_above_eq_left (Flat.core I S) (Flat.core I T) d
            (by simpa only [Flat.core_inter] using eqCounts left he)
          simpa only [Flat.core_inter] using hc
        · intro he
          have hc := Flat.inter_count_le_of_above_eq_right (Flat.core I S) (Flat.core I T) d
            (by simpa only [Flat.core_inter] using eqCounts right he)
          simpa only [Flat.core_inter] using hc
        · have hc := Flat.inter_count_le (Flat.core I S) (Flat.core I T) d bs.sum
            (Flat.above_card_le (left.core I).proper bs d hlen (tailBound left))
            (Flat.above_card_le (right.core I).proper bs d hlen (tailBound right))
          simpa only [Flat.core_inter] using hc
    have hc := (deriv hS).bound.trans (rankBound_antitone r bs.sum (Profile.size bs) (Nat.zero_le _))
    have he : Components.layer Flat.dim (Flat.core I S) d = S.filter (fun f => f.support = I) := by
      ext f
      simp only [Components.layer, Finset.mem_filter, Flat.mem_core]
      constructor
      · rintro ⟨⟨hf, hs⟩, hd⟩
        have hcard := Flat.dim_add_support_card f
        exact ⟨hf, Finset.eq_of_subset_of_card_le hs (by omega)⟩
      · rintro ⟨hf, hs⟩
        refine ⟨⟨hf, hs ▸ Finset.Subset.refl I⟩, ?_⟩
        have hh := Flat.dim_add_support_card f
        rw [hs, hI] at hh
        omega
    change (Components.layer Flat.dim (Flat.core I S) d).card ≤ _ at hc
    rw [he] at hc
    rw [b_eq_rankBound hrpos]
    exact hc

/-- Every exact fixed support has the paper's dimension-independent bound. -/
theorem exact_support_count_le {k : ℕ} {A : Fin k → Type u} {S : Finset (Flat A)}
    (h : StandardGenerated k S) (I : Finset (Fin k)) :
    (S.filter (fun f => f.support = I)).card ≤ b I.card := support_bound _ h I rfl

/-- There are at most binomial(k,s) * b_s components of dimension k-s. -/
theorem dimension_count_le {k : ℕ} {A : Fin k → Type u} {S : Finset (Flat A)}
    (h : StandardGenerated k S) (s : ℕ) (hs : s ≤ k) :
    Flat.count S (k - s) ≤ k.choose s * b s := by
  have hc := Flat.core_count_le Finset.univ S (k - s) s (b s) (Nat.sub_add_cancel hs)
    (fun J hJ => by
      have he := (Finset.mem_powersetCard.mp hJ).2
      simpa only [he] using h.exact_support_count_le J)
  simpa only [Flat.core_univ, Finset.card_univ, Fintype.card_fin] using hc

end GeneralizedKServer.UpperBound.StandardGenerated
