module

public import CompositionalNetwork.CLT.PhysicalParameterReadoutGeometry
public import CompositionalNetwork.CLT.DataDuality

/-! Original data expectation over L², for the M and F matrix readouts. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ U E W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Z] [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
omit [NormedAddCommGroup Z] [NormedSpace ℝ Θ] in
theorem exists_parameterReadout_of_geometry {T : ℝ} (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ]
    (R : Icc (0 : ℝ) T → Depth × Θ → X × Z → U →L[ℝ] E)
    (B Ds Dt : ℝ≥0) (hR : ParameterReadoutGeometry ρ R B Ds Dt)
    (V : W →L[ℝ] Lp U 2 ρ) :
    ∃ J : Icc (0 : ℝ) T → Depth × Θ → W →L[ℝ] E,
      (∀ t q u, J t q u = ∫ xy, R t q xy (V u xy) ∂ρ) ∧
      (∀ t q, ‖J t q‖ ≤ (B : ℝ) * ‖V‖) ∧
      (∀ t, LipschitzWith (Ds * ‖V‖₊) (J t)) ∧
      (∀ t u q, ‖J t q - J u q‖ ≤ ((Dt : ℝ) * ‖V‖) * |(t : ℝ) - u|) := by
  let P (t : Icc (0 : ℝ) T) (q : Depth × Θ) : Lp U 2 ρ →L[ℝ] Lp E 2 ρ :=
    l2Kernel (R t q) (hR.meas t q) B.coe_nonneg (hR.norm_bound t q)
  let J (t : Icc (0 : ℝ) T) (q : Depth × Θ) : W →L[ℝ] E :=
    (dataExpectationL2 ρ).comp ((P t q).comp V)
  have hJsub (t u : Icc (0 : ℝ) T) (q r : Depth × Θ) {C : ℝ} (hC : 0 ≤ C)
      (hD : ∀ᵐ xy ∂ρ, ‖R t q xy - R u r xy‖ ≤ C) :
      ‖J t q - J u r‖ ≤ C * ‖V‖ := by
    dsimp [J]
    rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ 1 * (C * ‖V‖) := mul_le_mul (norm_dataExpectationL2_le ρ)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right
            (norm_l2Kernel_sub_le _ _ (hR.meas t q) (hR.meas u r) B.coe_nonneg B.coe_nonneg hC
              (hR.norm_bound t q) (hR.norm_bound u r) hD) (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · intro t q v
    dsimp [J]
    rw [dataExpectationL2_apply]
    exact integral_congr_ae (l2Kernel_ae_apply _ (hR.meas t q) B.coe_nonneg (hR.norm_bound t q) (V v))
  · intro t q
    dsimp [J]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ 1 * ((B : ℝ) * ‖V‖) := mul_le_mul (norm_dataExpectationL2_le ρ)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right
            (norm_l2Kernel_le _ (hR.meas t q) B.coe_nonneg (hR.norm_bound t q)) (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · intro t
    apply LipschitzWith.of_dist_le_mul (f := J t)
    intro q r
    rw [dist_eq_norm (J t q), NNReal.coe_mul, coe_nnnorm]
    exact (hJsub t t q r (mul_nonneg Ds.coe_nonneg dist_nonneg) (hR.space_bound t q r)).trans_eq
      (by ring)
  · intro t u q
    exact (hJsub t u q q (mul_nonneg Dt.coe_nonneg (abs_nonneg _)) (hR.time_bound t u q)).trans_eq
      (by ring)

end CompositionalNetwork.CLT
