import CompositionalNetwork.CLT.DiscreteSamplingCovariance
import CompositionalNetwork.CLT.CharacteristicTaylor

/-! Finite Cramér–Wold readouts of the actual weighted sample field (39). -/
namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Finset Filter
open scoped InnerProductSpace ProbabilityTheory

variable {𝒯 Θ H ι : Type*} [Fintype ι]
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The contribution of one true layer to any fixed finite linear readout.
One label is used across all depths, components and times of this row. -/
noncomputable def oneLayerSamplingReadout (L : ℕ+) (F : 𝒯 → Depth → Θ → H)
    (time : ι → 𝒯) (depth : ι → ℝ) (test : ι → H) (i : Fin L) (a : Θ) : ℝ :=
  ∑ j, forcingWeight L i (depth j) * ⟪F (time j) (layerDepth L i) a, test j⟫_ℝ

omit [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ] in
theorem sum_initializedSamplingField_inner_eq
    (L : ℕ+) (F : 𝒯 → Depth → Θ → H) (time : ι → 𝒯) (depth : ι → ℝ)
    (test : ι → H) (a : Fin L → Θ) :
    (∑ j, ⟪initializedSamplingField L F (time j) (depth j) a, test j⟫_ℝ) =
      (Real.sqrt (L.val : ℝ))⁻¹ * ∑ i, oneLayerSamplingReadout L F time depth test i (a i) := by
  simp only [initializedSamplingField, finiteSamplingField, real_inner_smul_left, sum_inner,
    oneLayerSamplingReadout, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-- Explicit finite-row Gaussian comparison for the Cramér–Wold test,
on the literal product of initial depth marginals. No Riemann, weak
convergence or path-tightness statement is yet used. -/
theorem initializedSamplingField_characteristic_comparison
    (L : ℕ+) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : 𝒯 → Depth → Θ → H) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ t s a, ‖F t s a‖ ≤ M) (hContinuous : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s h, (∫ a, ⟪F t s a, h⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (time : ι → 𝒯) (depth : ι → ℝ) (test : ι → H) (u : ℝ)
    (hu : |u / Real.sqrt (L.val : ℝ)| * (M * ∑ j, ‖test j‖) ≤ 1) :
    let B := M * ∑ j, ‖test j‖
    let c := u / Real.sqrt (L.val : ℝ)
    ‖scalarCharacteristic (independentInitializationLaw L μ₀)
        (fun a => ∑ j, ⟪initializedSamplingField L F (time j) (depth j) a, test j⟫_ℝ) u -
      Complex.exp ((-(c ^ 2 *
        (∑ i : Fin L, ∫ a, (oneLayerSamplingReadout L F time depth test i a) ^ 2
          ∂depthMarginal μ₀ (layerDepth L i)) / 2) : ℝ) : ℂ)‖ ≤
      (L.val : ℝ) * (Real.exp 1 * (|c| * B)^3 + (c^2 * B^2 / 2)^2) := by
  dsimp only
  let ν := independentInitializationLaw L μ₀
  let θ (i : Fin L) (a : Fin L → Θ) := a i
  let f := oneLayerSamplingReadout L F time depth test
  let G (i : Fin L) (j : ι) (a : Θ) :=
    forcingWeight L i (depth j) * ⟪F (time j) (layerDepth L i) a, test j⟫_ℝ
  have hG (i : Fin L) (j : ι) : Measurable (G i j) := measurable_const.mul
    (((hContinuous (time j) (layerDepth L i)).inner continuous_const).measurable)
  have hf (i : Fin L) : Measurable (f i) :=
    Finset.measurable_sum Finset.univ fun j _ => hG i j
  have hθ (i : Fin L) : Measurable (θ i) := measurable_pi_apply i
  have hMap (i : Fin L) (g : Θ → ℝ) (hg : Measurable g) :
      (∫ a, g (θ i a) ∂ν) = ∫ a, g a ∂depthMarginal μ₀ (layerDepth L i) := by
    rw [← independentInitializationLaw_map_eval L μ₀ i]
    exact (integral_map (hθ i).aemeasurable hg.aestronglyMeasurable).symm
  have hBG (i : Fin L) (j : ι) (a : Θ) : ‖G i j a‖ ≤ M * ‖test j‖ := by
    change ‖forcingWeight L i (depth j) * ⟪F _ _ a, test j⟫_ℝ‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (forcingWeight_nonneg L i (depth j))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (forcingWeight_le_one L i (depth j))).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBound _ _ _) (norm_nonneg _)))
  have hfBound (i : Fin L) (a : Θ) : |f i a| ≤ M * ∑ j, ‖test j‖ := by
    rw [← Real.norm_eq_abs, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hBG i j a)
  have hfCenter (i : Fin L) : (∫ a, f i (θ i a) ∂ν) = 0 := by
    rw [hMap i _ (hf i)]
    change (∫ a, ∑ j, G i j a ∂depthMarginal μ₀ (layerDepth L i)) = 0
    have hInt (j : ι) : Integrable (G i j) (depthMarginal μ₀ (layerDepth L i)) :=
      Integrable.of_bound (hG i j).aestronglyMeasurable _ (Eventually.of_forall (hBG i j))
    have hF := integral_finset_sum (μ := depthMarginal μ₀ (layerDepth L i)) Finset.univ
      (fun j _ => hInt j)
    rw [hF]
    apply Finset.sum_eq_zero
    intro j _
    change (∫ a, forcingWeight L i (depth j) * ⟪F _ _ a, test j⟫_ℝ ∂_) = 0
    rw [integral_const_mul, hCenter, mul_zero]
  have hCompare := norm_scalarCharacteristic_normalized_row_sub_gaussian_le
    L θ hθ (independentInitializationLaw_iIndepFun L μ₀) f hf hfCenter
    u (M * ∑ j, ‖test j‖) (by positivity)
    (fun i => Eventually.of_forall fun a => hfBound i (θ i a)) hu
  have hR (i : Fin L) : (∫ a, (f i (θ i a)) ^ 2 ∂independentInitializationLaw L μ₀) =
      ∫ a, (f i a) ^ 2 ∂depthMarginal μ₀ (layerDepth L i) :=
    hMap i _ ((hf i).pow_const 2)
  have hEq : scalarCharacteristic (independentInitializationLaw L μ₀)
      (fun a => ∑ j, ⟪initializedSamplingField L F (time j) (depth j) a, test j⟫_ℝ) u =
      scalarCharacteristic ν (fun a => ∑ i, f i (θ i a)) (u / Real.sqrt (L.val : ℝ)) := by
    unfold scalarCharacteristic
    apply integral_congr_ae
    apply Eventually.of_forall
    intro a
    change Complex.exp ((u : ℂ) *
      ((∑ j, ⟪initializedSamplingField L F (time j) (depth j) a, test j⟫_ℝ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((u / Real.sqrt (L.val : ℝ) : ℝ) : ℂ) *
        ((∑ i, f i (θ i a) : ℝ) : ℂ) * Complex.I)
    rw [sum_initializedSamplingField_inner_eq L F time depth test a]
    congr 1
    dsimp only [f, θ]
    push_cast
    ring
  rw [hEq]
  dsimp only at hCompare
  simp_rw [hR] at hCompare
  exact hCompare

end CompositionalNetwork
