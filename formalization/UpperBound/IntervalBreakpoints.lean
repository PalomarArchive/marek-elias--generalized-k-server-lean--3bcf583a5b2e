module

public import UpperBound.IntervalIntegral

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # A common finite grid containing every cap and every endpoint -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace GeneralizedKServer.UpperBound.IntervalPolynomial

theorem exists_breakpoints {M : ℕ} (z s : Fin M → ℝ)
    (hz : ∀ i, 0 < z i) (hzm : Monotone z) (hs0 : ∀ i, 0 ≤ s i) (hsz : ∀ i, s i ≤ z i) :
    ∃ (N : ℕ) (t : ℕ → ℝ) (a : Fin M → ℕ) (b : Fin M → Fin N),
      t 0 = 0 ∧ Monotone t ∧ (∀ n, 0 < n → n ≤ N → 0 < t n) ∧
      (∀ i, a i ≤ (b i).val + 1) ∧ Monotone b ∧
      (∀ i, s i = t (a i)) ∧ ∀ i, z i = t ((b i).val + 1) := by
  let U : Finset ℝ := insert 0 ((Finset.univ.image z) ∪ (Finset.univ.image s))
  have hU : U.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hcard : 0 < U.card := Finset.card_pos.mpr hU
  let N := U.card - 1
  have hN : U.card = N + 1 := by dsimp [N]; omega
  let e : Fin (N + 1) ≃o U := U.orderIsoOfFin hN
  have hnn (x : U) : 0 ≤ x.val := by
    have hx := x.property
    rcases Finset.mem_insert.mp hx with he | hu
    · exact he ▸ le_rfl
    · rcases Finset.mem_union.mp hu with hz' | hs'
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz'
        exact hi ▸ (hz i).le
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs'
        exact hi ▸ hs0 i
  have he0 : (e 0).val = 0 := by
    apply le_antisymm
    · have h := e.monotone (show (0 : Fin (N + 1)) ≤ e.symm ⟨0, Finset.mem_insert_self _ _⟩ from Fin.zero_le _)
      simpa only [e.apply_symm_apply] using! h
    · exact hnn _
  let t : ℕ → ℝ := fun n => (e ⟨min n N, by omega⟩).val
  have ht (j : Fin (N + 1)) : t j.val = (e j).val := by
    dsimp only [t]
    congr 2
    apply Fin.ext
    exact Nat.min_eq_left (by omega)
  have ht0 : t 0 = 0 := by simpa using! (ht 0).trans he0
  have htm : Monotone t := by
    intro n m hnm
    apply e.monotone
    exact min_le_min_right N hnm
  have htp (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) : 0 < t n := by
    have h := e.strictMono (show (0 : Fin (N + 1)) < ⟨n, by omega⟩ from hn)
    change (e 0).val < (e ⟨n, by omega⟩).val at h
    rw [he0, ← ht] at h
    exact h
  have hszmem (i : Fin M) : s i ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hzzmem (i : Fin M) : z i ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  let ai : Fin M → Fin (N + 1) := fun i => e.symm ⟨s i, hszmem i⟩
  let bi : Fin M → Fin (N + 1) := fun i => e.symm ⟨z i, hzzmem i⟩
  have hae (i : Fin M) : (e (ai i)).val = s i := congrArg Subtype.val (e.apply_symm_apply _)
  have hbe (i : Fin M) : (e (bi i)).val = z i := congrArg Subtype.val (e.apply_symm_apply _)
  have hbp (i : Fin M) : 0 < (bi i).val := by
    have h : (e 0).val < (e (bi i)).val := by rw [he0, hbe]; exact hz i
    exact (e.lt_iff_lt).mp h
  let b : Fin M → Fin N := fun i => ⟨(bi i).val - 1, by have := (bi i).isLt; have := hbp i; omega⟩
  have hbval (i : Fin M) : (b i).val + 1 = (bi i).val := by dsimp only [b]; have := hbp i; omega
  refine ⟨N, t, fun i => (ai i).val, b, ht0, htm, htp, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hbval]
    have h : ai i ≤ bi i := (e.le_iff_le).mp (show (e (ai i)).val ≤ (e (bi i)).val by
      rw [hae, hbe]; exact hsz i)
    exact h
  · intro i j hij
    have h : bi i ≤ bi j := (e.le_iff_le).mp (show (e (bi i)).val ≤ (e (bi j)).val by
      rw [hbe, hbe]; exact hzm hij)
    exact Nat.sub_le_sub_right h 1
  · intro i
    rw [ht, hae]
  · intro i
    rw [hbval, ht, hbe]

end GeneralizedKServer.UpperBound.IntervalPolynomial
