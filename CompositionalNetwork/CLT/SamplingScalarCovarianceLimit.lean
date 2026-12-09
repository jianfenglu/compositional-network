import CompositionalNetwork.CLT.ActualTraceCovarianceLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-! Scalar covariance convergence, with arbitrary tests (not required to
be unit or orthonormal). -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped InnerProductSpace

/-- Use all positive widths once in their natural asymptotic order. -/
def samplingWidth (n : ℕ) : ℕ+ := ⟨n+1,Nat.zero_lt_succ n⟩

theorem tendsto_samplingWidth_real :
    Tendsto (fun n => ((samplingWidth n).val:ℝ)) atTop atTop := by
  change Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop
  simp only [Nat.cast_add,Nat.cast_one]
  exact (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add
    (tendsto_const_nhds (x := (1:ℝ)))

theorem tendsto_samplingWidth_inv :
    Tendsto (fun n => ((samplingWidth n).val:ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_samplingWidth_real

theorem tendsto_inv_sqrt_samplingWidth :
    Tendsto (fun n => (Real.sqrt ((samplingWidth n).val:ℝ))⁻¹) atTop (nhds 0) := by
  have h : Tendsto (fun n => Real.sqrt (((samplingWidth n).val:ℝ)⁻¹))
      atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp tendsto_samplingWidth_inv
  simpa only [Real.sqrt_inv,Real.sqrt_zero] using h

variable {𝒯 Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem orthonormal_single_normalized (e : H) (he : e ≠ 0) :
    Orthonormal ℝ (fun _ : Unit => ‖e‖⁻¹ • e) := by
  apply orthonormal_iff_ite.2
  intro i j
  have h : ‖‖e‖⁻¹ • e‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)
  simp [h]

/-- The exact scalar covariance of (39) converges to the matching
single-label integrated covariance in (41). -/
theorem tendsto_initializedSamplingField_covariance
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (hMom : InitialPathMoment μ₀)
    (F : 𝒯 → Depth → Θ → H) {M C : ℝ} (hM : 0 ≤ M) (hC₀ : 0 ≤ C)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (hLip : ∀ t (r s : Depth) a b,
      ‖F t r a-F t s b‖ ≤ C*(|(r:ℝ)-(s:ℝ)|+dist a b))
    (t u : 𝒯) (s r : Depth) (e f : H) :
    Tendsto (fun n => ∫ a, ⟪initializedSamplingField (samplingWidth n) F t s a,e⟫_ℝ *
      ⟪initializedSamplingField (samplingWidth n) F u r a,f⟫_ℝ
      ∂independentInitializationLaw (samplingWidth n) μ₀) atTop
      (nhds (∫ x in (0:ℝ)..min (s:ℝ) (r:ℝ), samplingCovarianceDensity μ₀ F t u e f x)) := by
  by_cases he : e = 0
  · simp [he, samplingCovarianceDensity]
  by_cases hf : f = 0
  · simp [hf, samplingCovarianceDensity]
  let e' := ‖e‖⁻¹ • e
  let f' := ‖f‖⁻¹ • f
  obtain ⟨D,_,hD⟩ := initializedSamplingField_trace_covariance_error_le
    (fun _ : Unit => e') (fun _ : Unit => f') (orthonormal_single_normalized e he)
    (orthonormal_single_normalized f hf) μ₀ hMom F hM hC₀ hB hC hCenter hLip
  let A (n : ℕ) := ∫ a,
    ⟪initializedSamplingField (samplingWidth n) F t s a,e'⟫_ℝ *
    ⟪initializedSamplingField (samplingWidth n) F u r a,f'⟫_ℝ
    ∂independentInitializationLaw (samplingWidth n) μ₀
  let a := ∫ x in (0:ℝ)..min (s:ℝ) (r:ℝ), samplingCovarianceDensity μ₀ F t u e' f' x
  have hA : Tendsto A atTop (nhds a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g:=fun n => ((samplingWidth n).val:ℝ)⁻¹*(M^2+D)) ?_ ?_
    · intro n
      simpa only [A,a,Real.norm_eq_abs,Fintype.sum_unique] using hD (samplingWidth n) t u s r
    · simpa only [zero_mul] using tendsto_samplingWidth_inv.mul_const (M^2+D)
  have he' : e = ‖e‖ • e' := by
    dsimp [e']
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he),one_smul]
  have hf' : f = ‖f‖ • f' := by
    dsimp [f']
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hf),one_smul]
  have hprod (x y : H) : ⟪x,e⟫_ℝ*⟪y,f⟫_ℝ =
      (‖e‖*‖f‖)*(⟪x,e'⟫_ℝ*⟪y,f'⟫_ℝ) := by
    have hxe : ⟪x,e⟫_ℝ = ‖e‖*⟪x,e'⟫_ℝ := by
      conv_lhs => rw [he',real_inner_smul_right]
    have hyf : ⟪y,f⟫_ℝ = ‖f‖*⟪y,f'⟫_ℝ := by
      conv_lhs => rw [hf',real_inner_smul_right]
    rw [hxe,hyf]
    ring
  have hDensity (x : ℝ) : samplingCovarianceDensity μ₀ F t u e f x =
      (‖e‖*‖f‖)*samplingCovarianceDensity μ₀ F t u e' f' x := by
    simp_rw [samplingCovarianceDensity,hprod,integral_const_mul]
  simp_rw [hDensity,intervalIntegral.integral_const_mul,hprod,integral_const_mul]
  exact hA.const_mul (‖e‖*‖f‖)

end CompositionalNetwork
