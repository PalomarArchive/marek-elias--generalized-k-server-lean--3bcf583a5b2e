module

public import UpperBound.PhysicalHidden

@[expose] public section

-- Preserve the elaboration transparency used by the original Lean 4.24 proofs.
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-! # Both selector estimates for the same actual moving-pool rule -/

noncomputable section
open scoped BigOperators
namespace GeneralizedKServer.UpperBound
namespace FiniteLaw

theorem fiber_const {Ω O : Type*} [Fintype Ω] [Fintype O] (P : FiniteLaw Ω) (o : O) :
    P.fiber (fun _ => o) o = P := by
  apply ext
  intro ω
  have h := P.map_mul_fiber (fun _ => o) o ω
  simpa only [map_const, pure_apply, if_pos rfl, if_true, one_mul] using! h

theorem conditionalLaw_const {Ω O S : Type*} [Fintype Ω] [Fintype O] [Fintype S]
    (P : FiniteLaw Ω) (o : O) (Y : Ω → S) : P.conditionalLaw (fun _ => o) o Y = P.map Y := by
  unfold conditionalLaw
  rw [fiber_const]

theorem support_exists {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω) : ∃ ω, P ω ≠ 0 := by
  by_contra! h
  have ht := P.total
  simp only [h, Finset.sum_const_zero, zero_ne_one] at ht

theorem map_transport_le {Ω S : Type*} [Fintype Ω] [Fintype S] (P : FiniteLaw Ω)
    (f g : Ω → S) (d : S → S → ℝ) : W1 d (P.map f) (P.map g) ≤ P.expect (fun ω => d (f ω) (g ω)) := by
  apply (transportCost_le d ((Coupling.diagonal P).map f g)).trans_eq
  change ((Coupling.diagonal P).map f g).cost d = _
  rw [Coupling.cost_map]
  exact P.expect_map (fun a => (a, a)) _

end FiniteLaw
namespace MovingConverter
open MovingPools
universe u v w
variable {k D : ℕ} {X : Fin k → Type u} [∀ i, MetricSpace (X i)] [∀ i, Fintype (X i)]
variable {θ : ℝ} {S : DyadicScales (Targets X θ)} {m : ℕ} {ε : ℝ}
variable {Ω : Type v} [Fintype Ω] {O : Type w} [Fintype O]

theorem auxiliary_position_eq (F : Moments.SelectorMap S m D ε) (hθ : 0 < θ) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N n : ℕ) (hn : n ≤ N)
    (s : Ω × Paths X N) (hs : sampleLaw hθ x₀ P obs Y href N s ≠ 0) :
    Moments.position F zero (auxLaw hθ x₀ (Features.posteriors P obs Y s.1)) n =
      Moments.position F zero (Features.posteriors (sampleLaw hθ x₀ P obs Y href N)
        (fun t => obs t ∘ Prod.fst) (hiddenAux hθ x₀ P obs Y href N) s) n := by
  apply congrArg F
  apply Features.states_congr
  intro t ht
  exact (hiddenAux_posterior hθ x₀ P obs Y href N t (ht.trans hn) s.1
    (sampleLaw_support hθ x₀ P obs Y href N s hs)).symm

theorem bayesian_auxiliary (F : Moments.SelectorMap S m D ε) (hm : 0 < m) (hθ : 0 < θ) (x₀ : Config X)
    (P : FiniteLaw Ω) (obs : ℕ → Ω → O) (Y : ℕ → Ω → Config X)
    (href : ∀ t, FiniteLaw.Refines (obs t) (obs (t + 1))) (N : ℕ) :
    P.expect (fun ω => TransferGeometry.movement
      (Moments.position F zero (auxLaw hθ x₀ (Features.posteriors P obs Y ω))) N) ≤
      (64 / 3 : ℝ) * k * 2 ^ k * (m : ℝ) ^ 2 *
        (sampleLaw hθ x₀ P obs Y href N).expect
          (fun s => TransferGeometry.movement (fun n => hiddenAux hθ x₀ P obs Y href N n s) N) := by
  rw [← sampleLaw_fst hθ x₀ P obs Y href N]
  have he : (sampleLaw hθ x₀ P obs Y href N).expect (fun s => TransferGeometry.movement
      (Moments.position F zero (auxLaw hθ x₀ (Features.posteriors P obs Y s.1))) N) =
      (sampleLaw hθ x₀ P obs Y href N).expect (fun s => TransferGeometry.movement
      (Moments.position F zero (Features.posteriors (sampleLaw hθ x₀ P obs Y href N)
        (fun t => obs t ∘ Prod.fst) (hiddenAux hθ x₀ P obs Y href N) s)) N) := by
    apply FiniteLaw.expect_congr_support
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    have hlt := Finset.mem_range.mp ht
    rw [auxiliary_position_eq F hθ x₀ P obs Y href N t (by omega) s hs,
      auxiliary_position_eq F hθ x₀ P obs Y href N (t + 1) (by omega) s hs]
  rw [he]
  exact Moments.bayesian_movement F hm zero (sampleLaw hθ x₀ P obs Y href N)
    (fun t => obs t ∘ Prod.fst) (hiddenAux hθ x₀ P obs Y href N)
    (fun t => (href t).pullback Prod.fst) (hiddenAux_initial hθ x₀ P obs Y href N) N

omit [Fintype O] in
theorem deterministic_auxiliary (F : Moments.SelectorMap S m D ε) (hm : 0 < m) (hθ : 0 < θ) (x₀ : Config X)
    (P : FiniteLaw Ω) (Y : ℕ → Ω → Config X) (N : ℕ) :
    TransferGeometry.movement (Moments.position F zero (auxLaw hθ x₀ (fun t => P.map (Y t)))) N ≤
      (2 : ℝ) ^ (k + 3) * k * m *
        (sampleLaw hθ x₀ P (fun _ _ => ()) Y (fun _ => ⟨id, rfl⟩) N).expect
          (fun s => TransferGeometry.movement
            (fun n => hiddenAux hθ x₀ P (fun _ _ => ()) Y (fun _ => ⟨id, rfl⟩) N n s) N) := by
  let Q := sampleLaw hθ x₀ P (fun _ _ => ()) Y (fun _ => ⟨id, rfl⟩) N
  let Z := hiddenAux hθ x₀ P (fun _ _ => ()) Y (fun _ => ⟨id, rfl⟩) N
  obtain ⟨ω, hω⟩ := P.support_exists
  have hpost : Features.posteriors P (fun _ _ => ()) Y ω = fun t => P.map (Y t) := by
    funext t
    exact FiniteLaw.conditionalLaw_const P () (Y t)
  have hlaw (n : ℕ) (hn : n ≤ N) : Q.map (Z n) = auxLaw hθ x₀ (fun t => P.map (Y t)) n := by
    have hh := hiddenAux_posterior hθ x₀ P (fun _ _ => ()) Y (fun _ => ⟨id, rfl⟩) N n hn ω hω
    rw [hpost] at hh
    change Q.conditionalLaw (fun _ => ()) () (Z n) = _ at hh
    rw [FiniteLaw.conditionalLaw_const] at hh
    exact hh
  have hmove := Moments.deterministic_movement F hm zero (auxLaw hθ x₀ (fun t => P.map (Y t)))
    (auxLaw_initial hθ x₀ _) N
  apply hmove.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold TransferGeometry.movement
  rw [FiniteLaw.expect_sum_finset]
  apply Finset.sum_le_sum
  intro t ht
  have hlt := Finset.mem_range.mp ht
  rw [← hlaw t (by omega), ← hlaw (t + 1) (by omega)]
  exact Q.map_transport_le (Z t) (Z (t + 1)) d1

end MovingConverter
end GeneralizedKServer.UpperBound
