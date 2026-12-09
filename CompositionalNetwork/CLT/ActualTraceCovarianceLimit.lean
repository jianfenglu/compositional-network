import CompositionalNetwork.CLT.TraceCoupled
import CompositionalNetwork.CLT.TraceRiemann
import CompositionalNetwork.CLT.DiscreteSamplingCovariance
import CompositionalNetwork.ContinuumMomentLaw

/-! Appendix C.2: actual covariance convergence in finite orthonormal trace
tests, uniformly in the rank of the tests. -/
namespace CompositionalNetwork
open MeasureTheory Set Finset Filter
open scoped InnerProductSpace NNReal

variable {𝒯 Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The continuum covariance integrand of (41), extended by clipping. -/
noncomputable def samplingCovarianceDensity
    (μ₀ : Measure (ParameterPath Θ)) (F : 𝒯 → Depth → Θ → H)
    (t u : 𝒯) (e f : H) (x : ℝ) : ℝ :=
  let s : Depth := projIcc 0 1 zero_le_one x
  ∫ a, ⟪F t s a,e⟫_ℝ * ⟪F u s a,f⟫_ℝ ∂depthMarginal μ₀ s

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem sample_cov_density_eq_common (μ₀ : Measure (ParameterPath Θ))
    (F : 𝒯 → Depth → Θ → H) (hC : ∀ t s, Continuous (F t s))
    (t u : 𝒯) (e f : H) (x : ℝ) :
    samplingCovarianceDensity μ₀ F t u e f x =
      crossSecondMoment μ₀
        (fun a : ParameterPath Θ => F t (projIcc 0 1 zero_le_one x) (a (projIcc 0 1 zero_le_one x)))
        (fun a : ParameterPath Θ => F u (projIcc 0 1 zero_le_one x) (a (projIcc 0 1 zero_le_one x))) e f := by
  let s : Depth := projIcc 0 1 zero_le_one x
  unfold samplingCovarianceDensity depthMarginal crossSecondMoment
  apply integral_map (continuous_eval_const s).measurable.aemeasurable
  exact ((((hC t s).inner continuous_const).mul
    ((hC u s).inner continuous_const)).measurable).aestronglyMeasurable

omit [MeasurableSpace Θ] [BorelSpace Θ] in
private theorem expected_initial_distance_le (μ₀ : Measure (ParameterPath Θ))
    [IsProbabilityMeasure μ₀] {B : ℝ} (hB : 0 ≤ B)
    (r s : Depth)
    (hInput : (∫⁻ γ, ENNReal.ofReal (‖γ r - γ s‖^2) ∂μ₀) ≤
      ENNReal.ofReal (B*|(r:ℝ)-(s:ℝ)|^2)) :
    (∫ γ : ParameterPath Θ, dist (γ r) (γ s) ∂μ₀) ≤
      Real.sqrt B*|(r:ℝ)-(s:ℝ)| := by
  obtain ⟨hI,hI2,hbound⟩ := depthMoment_bochner_of_lintegral r s hB hInput
  let d (γ : ParameterPath Θ) : ℝ := dist (γ r) (γ s)
  let D := ∫ γ, d γ ∂μ₀
  have hV : 0 ≤ ∫ γ, (d γ-D)^2 ∂μ₀ := integral_nonneg (fun _ => sq_nonneg _)
  simp_rw [show ∀ γ, (d γ-D)^2 = (d γ)^2-(2*D)*d γ+D^2 from fun _ => by ring] at hV
  have hI' : Integrable d μ₀ := hI
  have hI2' : Integrable (fun γ => d γ^2) μ₀ := hI2
  rw [integral_add (f := fun γ => d γ^2-(2*D)*d γ) (g := fun _ => D^2)
    (hI2'.sub (hI'.const_mul (2*D))) (integrable_const _),
    integral_sub hI2' (hI'.const_mul (2*D)), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hV
  have hD : D^2 ≤ ∫ γ, d γ ^ 2 ∂μ₀ := by
    change 0 ≤ (∫ γ, d γ ^ 2 ∂μ₀) - (2*D)*D + D^2 at hV
    nlinarith only [hV]
  exact le_of_sq_le_sq (hD.trans hbound) (by positivity)

/-- The standard finite-orthonormal-test rendering of the true covariance
limit. The error carries no loss depending on the test-family rank. -/
theorem initializedSamplingField_trace_covariance_error_le
    {ι : Type*} [Fintype ι] (e f : ι → H) (he : Orthonormal ℝ e) (hf : Orthonormal ℝ f)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (hMom : InitialPathMoment μ₀)
    (F : 𝒯 → Depth → Θ → H) {M C : ℝ} (hM : 0 ≤ M) (hC₀ : 0 ≤ C)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (hLip : ∀ t (r s : Depth) a b,
      ‖F t r a-F t s b‖ ≤ C*(|(r:ℝ)-(s:ℝ)|+dist a b))
    :
    ∃ D ≥ 0, ∀ (L : ℕ+) (t u : 𝒯) (s r : Depth), (∑ j, |(∫ a, ⟪initializedSamplingField L F t s a,e j⟫_ℝ *
        ⟪initializedSamplingField L F u r a,f j⟫_ℝ ∂independentInitializationLaw L μ₀) -
      ∫ x in (0:ℝ)..min (s:ℝ) (r:ℝ), samplingCovarianceDensity μ₀ F t u (e j) (f j) x|)
        ≤ (L.val:ℝ)⁻¹*(M^2+D) := by
  obtain ⟨B,hB₀,hInput⟩ := hMom.increments
  let D : ℝ≥0 := ⟨2*M*C*(1+Real.sqrt B), by positivity⟩
  refine ⟨D,D.coe_nonneg,?_⟩
  intro L t u s r
  let A (x : ℝ) (j : ι) := samplingCovarianceDensity μ₀ F t u (e j) (f j) x
  have hP (q : 𝒯) (v : Depth) :
      AEStronglyMeasurable (fun γ : ParameterPath Θ => F q v (γ v)) μ₀ :=
    ((hC q v).comp (continuous_eval_const v)).measurable.aestronglyMeasurable
  have hI (q q' : 𝒯) (v : Depth) (j : ι) :
      Integrable (fun a => ⟪F q v a,e j⟫_ℝ*⟪F q' v a,f j⟫_ℝ) (depthMarginal μ₀ v) := by
    apply Integrable.of_bound (((hC q v).inner continuous_const).mul
      ((hC q' v).inner continuous_const)).aestronglyMeasurable (M^2)
    refine Eventually.of_forall fun a => ?_
    rw [norm_mul, pow_two]
    exact mul_le_mul
      ((norm_inner_le_norm _ _).trans (by simpa [he.norm_eq_one j] using hB q v a))
      ((norm_inner_le_norm _ _).trans (by simpa [hf.norm_eq_one j] using hB q' v a))
      (norm_nonneg _) hM
  have hAb (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : (∑ j, |A x j|) ≤ M^2 := by
    let v : Depth := projIcc 0 1 zero_le_one x
    calc
      _ ≤ ∑ j, ∫ a, |⟪F t v a,e j⟫_ℝ*⟪F u v a,f j⟫_ℝ| ∂depthMarginal μ₀ v := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [A, samplingCovarianceDensity, v, Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ:=depthMarginal μ₀ v)
            (f:=fun a => ⟪F t v a,e j⟫_ℝ*⟪F u v a,f j⟫_ℝ))
      _ = ∫ a, ∑ j, |⟪F t v a,e j⟫_ℝ*⟪F u v a,f j⟫_ℝ| ∂depthMarginal μ₀ v :=
        (integral_finset_sum _ (fun j _ => (hI t u v j).abs)).symm
      _ ≤ ∫ _ : Θ, M^2 ∂depthMarginal μ₀ v := by
        apply integral_mono (integrable_finset_sum _ (fun j _ => (hI t u v j).abs))
          (integrable_const (M^2))
        intro a
        exact (sum_abs_rankOne_pairing_le Finset.univ he hf (F t v a) (F u v a)).trans
          (by rw [pow_two]; exact mul_le_mul (hB t v a) (hB u v a) (norm_nonneg _) hM)
      _ = _ := by simp
  have hAL (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      (∑ j, |A x j-A y j|) ≤ (D:ℝ)*|x-y| := by
    let v : Depth := projIcc 0 1 zero_le_one x
    let w : Depth := projIcc 0 1 zero_le_one y
    have hδ : |(v:ℝ)-(w:ℝ)| = |x-y| := by
      simp only [v,w, coe_projIcc, max_eq_right hx.1, max_eq_right hy.1,
        min_eq_right hx.2, min_eq_right hy.2]
    have hSec := sum_abs_crossSecondMoment_sub_le μ₀
      (fun γ => F t v (γ v)) (fun γ => F u v (γ v))
      (fun γ => F t w (γ w)) (fun γ => F u w (γ w))
      (hP t v) (hP u v) (hP t w) (hP u w) hM
      (Eventually.of_forall (fun γ => ⟨hB _ _ _,hB _ _ _,hB _ _ _,hB _ _ _⟩))
      Finset.univ he hf
    simp_rw [A,sample_cov_density_eq_common μ₀ F hC]
    apply hSec.trans
    have hId := (depthMoment_bochner_of_lintegral v w hB₀ (hInput v w)).1
    have hJ (q : 𝒯) :
        Integrable (fun γ : ParameterPath Θ => ‖F q v (γ v)-F q w (γ w)‖) μ₀ := by
      apply Integrable.of_bound ((hP q v).sub (hP q w)).norm (2*M)
      exact Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hB _ _ _) (hB _ _ _))
    rw [integral_add (hJ t) (hJ u)]
    have hJUb (q : 𝒯) : (∫ γ : ParameterPath Θ, ‖F q v (γ v)-F q w (γ w)‖ ∂μ₀) ≤
        C*((1+Real.sqrt B)*|x-y|) := by
      apply (integral_mono (hJ q) (((integrable_const |x-y|).add hId).const_mul C) (fun a => by
        simpa only [hδ] using hLip q v w (a v) (a w))).trans
      rw [integral_const_mul]
      change C*(∫ γ : ParameterPath Θ, |x-y| + dist (γ v) (γ w) ∂μ₀) ≤ _
      rw [integral_add (integrable_const _) hId, integral_const, probReal_univ, one_smul, add_mul, one_mul]
      have hb := expected_initial_distance_le μ₀ hB₀ v w (hInput v w)
      rw [hδ] at hb
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) hC₀
    apply (mul_le_mul_of_nonneg_left (add_le_add (hJUb t) (hJUb u)) hM).trans_eq
    dsimp [D]
    ring
  have hR := sum_abs_covariance_riemann_error_le L A (sq_nonneg M) hAb
    (D:=D) hAL s.property r.property
  have hCell (i : Fin L) : (projIcc 0 1 zero_le_one (llnDepthGrid L i.castSucc) : Depth) =
      layerDepth L i := by
    exact projIcc_of_mem zero_le_one (llnDepthGrid_mem_unitInterval L i.castSucc)
  have hCov (j : ι) :=
    initializedSamplingField_covariance L μ₀ F hB hC hCenter t u s r (e j) (f j)
  simp_rw [hCov]
  simpa only [A,samplingCovarianceDensity,hCell] using hR

end CompositionalNetwork
