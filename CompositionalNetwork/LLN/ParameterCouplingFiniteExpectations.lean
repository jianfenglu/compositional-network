module

public import CompositionalNetwork.LLN.ParameterCouplingExpectations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Exact fixed-time expected finite trajectory differences
This is (158) and (160) before inserting the auxiliary continuum
approximation. The only probabilistic hypothesis is integrability;
no independence between the finite and auxiliary flows is asserted.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace CompositionalNetwork

variable {Ω Z Θ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

omit [InnerProductSpace ℝ Θ] in
private theorem integrable_parameterCouplingSampleMeanSquare
    (ξ : Measure Ω) (L : ℕ+) (θ₁ θ₂ : ℝ → Ω → Fin L → Θ) (t : ℝ)
    (hI : ∀ j, Integrable (fun ω => ‖θ₁ t ω j - θ₂ t ω j‖ ^ 2) ξ) :
    Integrable (fun ω => parameterCouplingSampleMeanSquare L (θ₁ t ω) (θ₂ t ω)) ξ := by
  unfold parameterCouplingSampleMeanSquare
  exact (integrable_finset_sum Finset.univ (fun j _ => hI j)).const_mul _

omit [CompleteSpace Z] in
/-- Equation (158) with expectation under the common initialization law. -/
theorem finiteForward_sq_expectation_le_parameterCoupling
    (ξ : Measure Ω) (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (θ₁ θ₂ : ℝ → Ω → Fin L → Θ) (t : ℝ)
    (hI : ∀ j, Integrable (fun ω => ‖θ₁ t ω j - θ₂ t ω j‖ ^ 2) ξ)
    (x : Z) (i : Fin (L.val + 1))
    (hF : Integrable (fun ω => ‖forwardState L φ (θ₁ t ω) x i -
      forwardState L φ (θ₂ t ω) x i‖ ^ 2) ξ) :
    (∫ ω, ‖forwardState L φ (θ₁ t ω) x i - forwardState L φ (θ₂ t ω) x i‖ ^ 2 ∂ξ) ≤
      (Real.exp K * max 1 (K : ℝ)) ^ 2 *
        parameterCouplingError ξ L.val (fun t j ω => θ₁ t ω j - θ₂ t ω j) t := by
  have hi := integrable_parameterCouplingSampleMeanSquare ξ L θ₁ θ₂ t hI
  have hBound := integral_mono hF (hi.const_mul ((Real.exp K * max 1 (K : ℝ)) ^ 2))
    (fun ω => forwardState_sameInput_sq_sub_le_parameterMean L hReg (θ₁ t ω) (θ₂ t ω) x i)
  change (∫ ω, ‖forwardState L φ (θ₁ t ω) x i - forwardState L φ (θ₂ t ω) x i‖ ^ 2 ∂ξ) ≤
    ∫ ω, (Real.exp K * max 1 (K : ℝ)) ^ 2 * parameterCouplingSampleMeanSquare L (θ₁ t ω) (θ₂ t ω) ∂ξ at hBound
  rwa [integral_const_mul, integral_parameterCouplingSampleMeanSquare ξ L θ₁ θ₂ t hI] at hBound

/-- Equation (160) for the exact network adjoints. The terminal
residual cap is uniform over labels, as it is on compact data support. -/
theorem finiteAdjoint_sq_expectation_le_parameterCoupling
    (ξ : Measure Ω) (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (hZZ : ∀ z a, ‖fderiv ℝ (fun x => continuumStatePartial φ x a) z‖ ≤ (K : ℝ))
    (hZΘ : ∀ z a, ‖fderiv ℝ (continuumStatePartial φ z) a‖ ≤ (K : ℝ))
    (θ₁ θ₂ : ℝ → Ω → Fin L → Θ) (t : ℝ)
    (hI : ∀ j, Integrable (fun ω => ‖θ₁ t ω j - θ₂ t ω j‖ ^ 2) ξ)
    (x y : Z) (i : Fin (L.val + 1)) {M : ℝ}
    (hM : ∀ᵐ ω ∂ξ, max ‖networkOutput L φ (θ₁ t ω) x - y‖
      ‖networkOutput L φ (θ₂ t ω) x - y‖ ≤ M)
    (hd : ∀ a, Differentiable ℝ (fun z => φ z a))
    (hF : Integrable (fun ω => ‖networkAdjoint L φ hd (θ₁ t ω) x y i -
      networkAdjoint L φ hd (θ₂ t ω) x y i‖ ^ 2) ξ) :
    let Cq := Real.exp K * max 1 (K : ℝ)
    let Cp := Real.exp K * max 1 ((K : ℝ) * (Real.exp K * M))
    (∫ ω, ‖networkAdjoint L φ hd (θ₁ t ω) x y i - networkAdjoint L φ hd (θ₂ t ω) x y i‖ ^ 2 ∂ξ) ≤
      (3 * Cp ^ 2 * (2 * Cq ^ 2 + 1)) *
        parameterCouplingError ξ L.val (fun t j ω => θ₁ t ω j - θ₂ t ω j) t := by
  intro Cq Cp
  have hi := integrable_parameterCouplingSampleMeanSquare ξ L θ₁ θ₂ t hI
  have hPoint : ∀ᵐ ω ∂ξ, ‖networkAdjoint L φ hd (θ₁ t ω) x y i -
        networkAdjoint L φ hd (θ₂ t ω) x y i‖ ^ 2 ≤
        (3 * Cp ^ 2 * (2 * Cq ^ 2 + 1)) * parameterCouplingSampleMeanSquare L (θ₁ t ω) (θ₂ t ω) :=
    hM.mono fun ω hω => networkAdjoint_sameData_sq_sub_le_parameterMean L hReg hZZ hZΘ
      (θ₁ t ω) (θ₂ t ω) x y hω i
  have hBound := integral_mono_ae hF (hi.const_mul (3 * Cp ^ 2 * (2 * Cq ^ 2 + 1))) hPoint
  change (∫ ω, ‖networkAdjoint L φ hd (θ₁ t ω) x y i - networkAdjoint L φ hd (θ₂ t ω) x y i‖ ^ 2 ∂ξ) ≤
    ∫ ω, (3 * Cp ^ 2 * (2 * Cq ^ 2 + 1)) * parameterCouplingSampleMeanSquare L (θ₁ t ω) (θ₂ t ω) ∂ξ at hBound
  rwa [integral_const_mul, integral_parameterCouplingSampleMeanSquare ξ L θ₁ θ₂ t hI] at hBound

omit [InnerProductSpace ℝ Z] [CompleteSpace Z] in
/-- Final triangle step of Theorem 3.4. The two layerwise estimates must
already be under the same initialization law. -/
theorem trainedForward_sq_expectation_le_of_two_errors
    (ξ : Measure Ω) {L : ℕ} {C₁ C₂ : ℝ}
    (p q : Ω → Z) (r : Z)
    (h₁ : Integrable (fun ω => ‖p ω - q ω‖ ^ 2) ξ)
    (h₂ : Integrable (fun ω => ‖q ω - r‖ ^ 2) ξ)
    (h₃ : Integrable (fun ω => ‖p ω - r‖ ^ 2) ξ)
    (hA : (∫ ω, ‖p ω - q ω‖ ^ 2 ∂ξ) ≤ C₁ / (L : ℝ))
    (hB : (∫ ω, ‖q ω - r‖ ^ 2 ∂ξ) ≤ C₂ / (L : ℝ)) :
    (∫ ω, ‖p ω - r‖ ^ 2 ∂ξ) ≤ (2 * (C₁ + C₂)) / (L : ℝ) := by
  calc
    _ ≤ _ := parameterCoupling_sq_error_integral_split ξ p q (fun _ => r) h₃ h₁ h₂
    _ ≤ 2 * (C₁ / (L : ℝ) + C₂ / (L : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
    _ = _ := by ring

end CompositionalNetwork
