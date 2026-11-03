module

public import UpperBound.Flats

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Inclusion and dimension profiles of canonical components -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.Components

universe u
variable {P : Type u} [PartialOrder P]

def layer (dim : P → ℕ) (S : Finset P) (d : ℕ) : Finset P := S.filter (fun a => dim a = d)
def count (dim : P → ℕ) (S : Finset P) (d : ℕ) : ℕ := (layer dim S d).card
def above (dim : P → ℕ) (S : Finset P) (d : ℕ) : Finset P := S.filter (fun a => d < dim a)

theorem Antichain.subset {S T : Finset P} (hS : Antichain S) (h : T ⊆ S) : Antichain T :=
  fun a ha b hb hab => hS a (h ha) b (h hb) hab

/-- The highest dimension at which distinct canonical representations differ
has strictly fewer components in the smaller relation. -/
theorem exists_last_difference (dim : P → ℕ)
    (hstrict : ∀ {a b : P}, a < b → dim a < dim b)
    {S T : Finset P} (hS : Antichain S) (hST : Covers S T) (hne : S ≠ T) :
    ∃ d, count dim S d < count dim T d ∧
      (∀ e, d < e → layer dim S e = layer dim T e) := by
  let E := (S \ T) ∪ (T \ S)
  have hE : E.Nonempty := by
    by_contra hn
    have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hne
    ext a
    have hx : a ∉ E := by rw [he]; simp
    simp only [E, Finset.mem_union, Finset.mem_sdiff] at hx
    tauto
  obtain ⟨a, ha, hmax⟩ := E.exists_max_image dim hE
  let d := dim a
  have high (e : ℕ) (he : d < e) : layer dim S e = layer dim T e := by
    ext b
    simp only [layer, Finset.mem_filter]
    have hb : dim b = e → (b ∈ S ↔ b ∈ T) := by
      intro hbe
      by_contra hn
      have hbE : b ∈ E := by simp [E]; tauto
      have := hmax b hbE
      omega
    tauto
  have sub : layer dim S d ⊆ layer dim T d := by
    intro b hb
    obtain ⟨hbS, hbd⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨?_, hbd⟩
    by_contra hbT
    obtain ⟨c, hc, hbc⟩ := hST b hbS
    have hnebc : b ≠ c := by rintro rfl; exact hbT hc
    have hcS : c ∉ S := fun hcS => hnebc (hS b hbS c hcS hbc)
    have hbc' := hstrict (lt_of_le_of_ne hbc hnebc)
    have hcE : c ∈ E := by simp [E, hc, hcS]
    have := hmax c hcE
    omega
  have haT : a ∈ T ∧ a ∉ S := by
    have haE := ha
    simp only [E, Finset.mem_union, Finset.mem_sdiff] at haE
    rcases haE with ⟨haS, haT⟩ | h
    · have hmem : a ∈ layer dim S d := Finset.mem_filter.mpr ⟨haS, rfl⟩
      exact False.elim (haT (Finset.mem_filter.mp (sub hmem)).1)
    · exact h
  refine ⟨d, ?_, high⟩
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
  intro he
  have : a ∈ layer dim S d := he ▸ (Finset.mem_filter.mpr ⟨haT.1, rfl⟩ : a ∈ layer dim T d)
  exact haT.2 (Finset.mem_filter.mp this).1

theorem eq_of_counts (dim : P → ℕ)
    (hstrict : ∀ {a b : P}, a < b → dim a < dim b)
    {S T : Finset P} (hS : Antichain S) (hST : Covers S T)
    (hc : ∀ d, count dim S d = count dim T d) : S = T := by
  by_contra hn
  obtain ⟨d, hd, _⟩ := exists_last_difference dim hstrict hS hST hn
  rw [hc d] at hd
  exact (lt_irrefl _ hd)

theorem above_eq_of_counts (dim : P → ℕ)
    (hstrict : ∀ {a b : P}, a < b → dim a < dim b)
    {S T : Finset P} (hS : Antichain S) (hST : Covers S T) (d : ℕ)
    (hc : ∀ e, d < e → count dim S e = count dim T e) :
    above dim S d = above dim T d := by
  have hmono {a b : P} (h : a ≤ b) : dim a ≤ dim b := by
    rcases eq_or_lt_of_le h with rfl | h
    · rfl
    · exact (hstrict h).le
  apply eq_of_counts dim hstrict (hS.subset (Finset.filter_subset _ _))
  · intro a ha
    obtain ⟨haS, had⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, hb, hab⟩ := hST a haS
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, had.trans_le (hmono hab)⟩, hab⟩
  · intro e
    change count dim (above dim S d) e = count dim (above dim T d) e
    by_cases he : d < e
    · have hfilter (V : Finset P) : layer dim (above dim V d) e = layer dim V e := by
        ext a
        simp only [layer, above, Finset.mem_filter]
        grind
      simpa only [count, hfilter] using! hc e he
    · have hfilter (V : Finset P) : layer dim (above dim V d) e = ∅ := by
        ext a
        simp only [layer, above, Finset.mem_filter, Finset.notMem_empty, iff_false]
        omega
      simp only [count, hfilter]

/-- Equality of the higher counts makes the next count monotone, although
ordinary inclusion alone does not make individual counts monotone. -/
theorem count_le_of_above_eq (dim : P → ℕ)
    (hstrict : ∀ {a b : P}, a < b → dim a < dim b)
    {S T : Finset P} (hS : Antichain S) (hST : Covers S T) (d : ℕ)
    (hc : ∀ e, d < e → count dim S e = count dim T e) :
    count dim S d ≤ count dim T d := by
  have he := above_eq_of_counts dim hstrict hS hST d hc
  apply Finset.card_le_card
  intro a ha
  obtain ⟨haS, had⟩ := Finset.mem_filter.mp ha
  obtain ⟨b, hbT, hab⟩ := hST a haS
  have hab' : a = b := by
    by_contra hn
    have hdb : d < dim b := had ▸ hstrict (lt_of_le_of_ne hab hn)
    have hbhigh : b ∈ above dim S d := he ▸ (Finset.mem_filter.mpr ⟨hbT, hdb⟩ : b ∈ above dim T d)
    exact hn (hS a haS b (Finset.mem_filter.mp hbhigh).1 hab)
  exact Finset.mem_filter.mpr ⟨hab' ▸ hbT, had⟩

end GeneralizedKServer.UpperBound.Components
