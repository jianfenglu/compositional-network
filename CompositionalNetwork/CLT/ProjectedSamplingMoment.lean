import CompositionalNetwork.CLT.HilbertSecondMoment

/-! The full output projection tail has the exact finite variance. -/
namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped InnerProductSpace ProbabilityTheory

variable {𝒯 Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Before proving tightness, every bounded linear output residual has
the true layer-diagonal second moment. Take the residual to be the
complement of a finite-rank orthogonal projection. -/
theorem integral_proj_initializedSamplingField_sq
    (L : ℕ+) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : 𝒯 → Depth → Θ → H) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ t s a, ‖F t s a‖ ≤ M) (hContinuous : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a, k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (t : 𝒯) (s : ℝ) (P : H →L[ℝ] H) :
    (∫ a, ‖P (initializedSamplingField L F t s a)‖ ^ 2 ∂independentInitializationLaw L μ₀) =
      (L.val : ℝ)⁻¹ * ∑ i : Fin L, (forcingWeight L i s)^2 *
        (∫ a, ‖P (F t (layerDepth L i) a)‖ ^ 2 ∂depthMarginal μ₀ (layerDepth L i)) := by
  let ν := independentInitializationLaw L μ₀
  let θ (i : Fin L) (a : Fin L → Θ) := a i
  let v (i : Fin L) := F t (layerDepth L i)
  let w (i : Fin L) := forcingWeight L i s
  let f (i : Fin L) (a : Θ) := w i • P (v i a)
  let X (i : Fin L) (a : Fin L → Θ) := f i (θ i a)
  have hθ (i : Fin L) : Measurable (θ i) := measurable_pi_apply i
  letI : IsProbabilityMeasure ν := independentInitializationLaw_probability L μ₀
  have hVi (i : Fin L) : Integrable (v i) (depthMarginal μ₀ (layerDepth L i)) :=
    Integrable.of_bound (hContinuous t (layerDepth L i)).aestronglyMeasurable M
      (Eventually.of_forall (hBound t (layerDepth L i)))
  have hV₀ (i : Fin L) : (∫ a, v i a ∂depthMarginal μ₀ (layerDepth L i)) = 0 := by
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ (v i) (hVi i)
    intro k
    simpa only [real_inner_comm k, v] using hCenter t (layerDepth L i) k
  have hf (i : Fin L) : Measurable (f i) :=
    ((P.continuous.comp (hContinuous t (layerDepth L i))).const_smul _).measurable
  have hX (i : Fin L) : Measurable (X i) := (hf i).comp (hθ i)
  have hInd : iIndepFun X ν :=
    (independentInitializationLaw_iIndepFun L μ₀).comp f hf
  have hMapH (i : Fin L) :
      (∫ a, f i (θ i a) ∂ν) = ∫ a, f i a ∂depthMarginal μ₀ (layerDepth L i) := by
    rw [← independentInitializationLaw_map_eval L μ₀ i]
    exact (integral_map (hθ i).aemeasurable (hf i).aestronglyMeasurable).symm
  have hMapR (i : Fin L) (g : Θ → ℝ) (hg : Measurable g) :
      (∫ a, g (θ i a) ∂ν) = ∫ a, g a ∂depthMarginal μ₀ (layerDepth L i) := by
    rw [← independentInitializationLaw_map_eval L μ₀ i]
    exact (integral_map (hθ i).aemeasurable hg.aestronglyMeasurable).symm
  have hX₀ (i : Fin L) : (∫ a, X i a ∂ν) = 0 := by
    change (∫ a, f i (θ i a) ∂ν) = 0
    rw [hMapH]
    change (∫ a, w i • P (v i a) ∂depthMarginal μ₀ (layerDepth L i)) = 0
    rw [integral_smul, P.integral_comp_comm (hVi i), hV₀ i, map_zero, smul_zero]
  have hXb (i : Fin L) : ∀ᵐ a ∂ν, ‖X i a‖ ≤ ‖P‖ * M := by
    apply Eventually.of_forall
    intro a
    change ‖w i • P (v i (θ i a))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (forcingWeight_nonneg L i s)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (forcingWeight_le_one L i s)).trans
      ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hBound _ _ _) (norm_nonneg _)))
  have hSum := integral_norm_sum_sq_eq_sum_integral_norm_sq X hX hInd
    (mul_nonneg (norm_nonneg _) hM) hXb hX₀
  let c : ℝ := (Real.sqrt (L.val : ℝ))⁻¹
  have hC : c^2 = (L.val : ℝ)⁻¹ := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hSq (a : Fin L → Θ) :
      ‖P (initializedSamplingField L F t s a)‖ ^ 2 = c^2 * ‖∑ i, X i a‖ ^ 2 := by
    simp only [initializedSamplingField, finiteSamplingField, map_smul, map_sum, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, c, w, X, f, v, θ]
  simp_rw [hSq]
  rw [integral_const_mul, hC, hSum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hNorm (a : Fin L → Θ) :
      ‖X i a‖ ^ 2 = (w i)^2 * ‖P (v i (θ i a))‖ ^ 2 := by
    simp only [X, f, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hNorm]
  rw [integral_const_mul, hMapR i (fun a => ‖P (v i a)‖ ^ 2)]
  exact (((P.continuous.comp (hContinuous t (layerDepth L i))).norm).pow 2).measurable

end CompositionalNetwork
