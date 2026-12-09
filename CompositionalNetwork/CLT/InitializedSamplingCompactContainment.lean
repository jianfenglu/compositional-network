import CompositionalNetwork.CLT.PointwiseSamplingTail
import CompositionalNetwork.CLT.CommonPathLp
import CompositionalNetwork.CLT.ProjectionSecondMomentCompactness

/-! Pointwise compact containment for actual independent forcing at one
training time, before any path-space tightness theorem. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter Finset
open scoped InnerProductSpace ENNReal

variable {𝒯 Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The true one-time sample field is uniformly tight over all mesh
widths and all depths once the joint depth/label modulus is supplied.
The proof never invokes a Hilbert central limit theorem. -/
theorem initializedSamplingField_pointwise_compact_containment
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (hMoment : InitialPathMoment μ₀)
    (F : 𝒯 → Depth → Θ → H) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ t s a, ‖F t s a‖ ≤ M) (hContinuous : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s k, (∫ a, ⟪F t s a, k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (t : 𝒯) {C : ℝ}
    (hLip : ∀ r s a b, ‖F t r a - F t s b‖ ≤ C * (|(r : ℝ) - (s : ℝ)| + dist a b))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set H, IsCompact K ∧ ∀ (L : ℕ+) (s : ℝ),
      ((independentInitializationLaw L μ₀).map (initializedSamplingField L F t s)) Kᶜ ≤
        ENNReal.ofReal η := by
  have hLp (s : Depth) : MemLp (fun γ : ParameterPath Θ => F t s (γ s)) 2 μ₀ :=
    MemLp.of_bound (((hContinuous t s).comp (continuous_eval_const s)).measurable.aestronglyMeasurable)
      M (Eventually.of_forall fun γ => hBound t s (γ s))
  have hD := continuous_commonPath_samplingProfile_Lp_of_lipschitz μ₀ hMoment (F t) hLp hLip
  let W (L : ℕ+) (s : ℝ) := initializedSamplingField L F t s
  let μ (i : ℕ+ × ℝ) := (independentInitializationLaw i.1 μ₀).map (W i.1 i.2)
  have hW (L : ℕ+) (s : ℝ) : Measurable (W L s) := by
    unfold W initializedSamplingField finiteSamplingField
    exact (Finset.measurable_sum Finset.univ (fun i _ =>
      ((hContinuous t (layerDepth L i)).measurable.comp (measurable_pi_apply i)).const_smul
        (forcingWeight L i s))).const_smul _
  have hWnorm (L : ℕ+) (s : ℝ) (a : Fin L → Θ) :
      ‖W L s a‖ ≤ |(Real.sqrt (L.val : ℝ))⁻¹| * ((L.val : ℝ) * M) := by
    unfold W initializedSamplingField finiteSamplingField
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin L, M := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (forcingWeight_nonneg L i s)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (forcingWeight_le_one L i s)).trans (hBound _ _ _)
      _ = _ := by simp [nsmul_eq_mul]
  have hI (i : ℕ+ × ℝ) (P : H →L[ℝ] H) : Integrable (fun x => ‖P x‖ ^ 2) (μ i) := by
    let g (a : Fin i.1 → Θ) := ‖P (W i.1 i.2 a)‖ ^ 2
    let R := |(Real.sqrt (i.1.val : ℝ))⁻¹| * ((i.1.val : ℝ) * M)
    have hG : Measurable g :=
      ((P.continuous.measurable.comp (hW _ _)).norm).pow_const 2
    apply (integrable_map_measure (g := fun x => ‖P x‖ ^ 2)
      ((P.continuous.norm.pow 2).measurable.aestronglyMeasurable) (hW _ _).aemeasurable).2
    change Integrable g (independentInitializationLaw i.1 μ₀)
    apply Integrable.of_bound hG.aestronglyMeasurable ((‖P‖*R)^2)
    apply Eventually.of_forall
    intro a
    have hN := (P.le_opNorm (W i.1 i.2 a)).trans
      (mul_le_mul_of_nonneg_left (hWnorm i.1 i.2 a) (norm_nonneg _))
    change |‖P (W i.1 i.2 a)‖^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg ‖P (W i.1 i.2 a)‖)]
    exact pow_le_pow_left₀ (norm_nonneg _) hN 2
  have hMap (i : ℕ+ × ℝ) (P : H →L[ℝ] H) :
      (∫ x, ‖P x‖ ^ 2 ∂μ i) =
        ∫ a, ‖P (W i.1 i.2 a)‖ ^ 2 ∂independentInitializationLaw i.1 μ₀ :=
    integral_map (f := fun x => ‖P x‖ ^ 2) (hW _ _).aemeasurable
      (P.continuous.norm.pow 2).aestronglyMeasurable
  have hB (i : ℕ+ × ℝ) : (∫ x, ‖x‖ ^ 2 ∂μ i) ≤ M^2 := by
    let L := i.1
    let s := i.2
    let I : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    change (∫ x, ‖I x‖ ^ 2 ∂μ i) ≤ _
    rw [hMap]
    unfold W
    rw [integral_proj_initializedSamplingField_sq L μ₀ F hM hBound hContinuous hCenter]
    have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
    have hRow (j : Fin L) : (∫ a, ‖I (F t (layerDepth L j) a)‖^2 ∂depthMarginal μ₀ (layerDepth L j)) ≤ M^2 := by
      let f (a : Θ) := ‖I (F t (layerDepth L j) a)‖^2
      have hf (a : Θ) : f a ≤ M^2 := pow_le_pow_left₀ (norm_nonneg _) (hBound _ _ _) 2
      have hfi : Integrable f (depthMarginal μ₀ (layerDepth L j)) := Integrable.of_bound
        ((((I.continuous.comp (hContinuous t (layerDepth L j))).norm).pow 2).measurable.aestronglyMeasurable)
        (M^2) (Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f a from sq_nonneg _)]
          exact hf a)
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono_ae hfi (integrable_const (M^2)) (Eventually.of_forall hf)
    calc
      _ ≤ (L.val : ℝ)⁻¹ * ∑ _ : Fin L, M^2 := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hL.le)
        apply (mul_le_mul_of_nonneg_left (hRow j) (sq_nonneg _)).trans
        apply mul_le_of_le_one_left (sq_nonneg _)
        simpa using pow_le_pow_left₀ (forcingWeight_nonneg L j s) (forcingWeight_le_one L j s) 2
      _ = M^2 := by simp [nsmul_eq_mul, hL.ne']
  have hProj (ε : ℝ) (hε : 0 < ε) :
      ∃ (S : Submodule ℝ H) (P : H →L[ℝ] H), FiniteDimensional ℝ S ∧
        (∀ x, P x ∈ S) ∧ (∀ x, ‖P x‖ ≤ ‖x‖) ∧
        ∀ i : ℕ+ × ℝ, (∫ x, ‖x - P x‖^2 ∂μ i) ≤ ε^2 := by
    obtain ⟨S, P, hS, hPS, _, hPN, hTail⟩ :=
      exists_uniform_projection_initializedSamplingField_L2_tail μ₀ F hM hBound hContinuous
        hCenter t hLp hD hε
    refine ⟨S, P, hS, hPS, hPN, fun i => ?_⟩
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, W] using
      (hMap i (ContinuousLinearMap.id ℝ H - P)).trans_le (hTail i.1 i.2)
  obtain ⟨K, hK, hTK⟩ :=
    exists_compact_of_uniform_projection_secondMoments μ (sq_nonneg M) hI hB hProj hη
  exact ⟨K, hK, fun L s => hTK (L,s)⟩

end CompositionalNetwork
