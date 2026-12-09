import CompositionalNetwork.CLT.ProjectedSamplingMoment
import CompositionalNetwork.CLT.CompactLpApproximation
import CompositionalNetwork.CLT.PointwiseCompactness

/-! Exact pointwise variance tails from a compact common-path L² family. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter Finset
open scoped InnerProductSpace ENNReal

variable {𝒯 Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- If the actual depth-indexed profiles are continuous in common-path
L² at one fixed training time, all depth points and widths share one
finite-dimensional cutoff with a small *true* residual moment. No
Gaussian limit, weak compactness or field increment theorem is used. -/
theorem exists_uniform_projection_initializedSamplingField_L2_tail
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : 𝒯 → Depth → Θ → H) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ t s a, ‖F t s a‖ ≤ M) (hContinuous : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a, k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (t : 𝒯)
    (hLp : ∀ s : Depth, MemLp (fun γ : ParameterPath Θ => F t s (γ s)) 2 μ₀)
    (hDepth : Continuous (fun s : Depth => (hLp s).toLp (fun γ : ParameterPath Θ => F t s (γ s))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Submodule ℝ H) (P : H →L[ℝ] H), FiniteDimensional ℝ W ∧
      (∀ x, P x ∈ W) ∧ (∀ x, x - P x ∈ Wᗮ) ∧ (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      ∀ (L : ℕ+) (s : ℝ),
        (∫ a, ‖initializedSamplingField L F t s a - P (initializedSamplingField L F t s a)‖ ^ 2
          ∂independentInitializationLaw L μ₀) ≤ ε ^ 2 := by
  let U (s : Depth) := (hLp s).toLp (fun γ : ParameterPath Θ => F t s (γ s))
  have hK : IsCompact (Set.range U) := isCompact_range hDepth
  obtain ⟨W, P, hW, hPW, hPerp, hPN, hR⟩ := exists_common_projection_for_compact_Lp hK hε
  refine ⟨W, P, hW, hPW, hPerp, hPN, fun L s => ?_⟩
  let R : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - P
  have hRow (v : Depth) : (∫ a, ‖R (F t v a)‖ ^ 2 ∂depthMarginal μ₀ v) ≤ ε^2 := by
    have hE : (∫ γ, ‖R (F t v (γ v))‖ ^ 2 ∂μ₀) =
        ∫ γ, ‖U v γ - P (U v γ)‖ ^ 2 ∂μ₀ := by
      apply integral_congr_ae
      filter_upwards [(hLp v).coeFn_toLp] with γ hγ
      change U v γ = F t v (γ v) at hγ
      simp only [hγ, R, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
    unfold depthMarginal
    rw [integral_map (f := fun a => ‖R (F t v a)‖ ^ 2) (measurable_depthEval v).aemeasurable
      ((((R.continuous.comp (hContinuous t v)).norm).pow 2).measurable.aestronglyMeasurable), hE]
    exact (hR _ ⟨v, rfl⟩).le
  change (∫ a, ‖R (initializedSamplingField L F t s a)‖ ^ 2 ∂independentInitializationLaw L μ₀) ≤ _
  rw [integral_proj_initializedSamplingField_sq L μ₀ F hM hBound hContinuous hCenter]
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  calc
    _ ≤ (L.val : ℝ)⁻¹ * (∑ _ : Fin L, ε ^ 2) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hL.le)
      exact ((mul_le_mul_of_nonneg_left (hRow (layerDepth L i)) (sq_nonneg _))).trans
        (mul_le_of_le_one_left (sq_nonneg _) (by
          simpa using pow_le_pow_left₀ (forcingWeight_nonneg L i s) (forcingWeight_le_one L i s) 2))
    _ = _ := by simp [nsmul_eq_mul, hL.ne']

end CompositionalNetwork
