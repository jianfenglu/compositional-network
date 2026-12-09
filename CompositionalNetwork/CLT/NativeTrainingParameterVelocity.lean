import CompositionalNetwork.CLT.NativeTrainingParameterClass
import CompositionalNetwork.CLT.ActualProfileDataModuli
import CompositionalNetwork.TrainingLipschitz

/-! Actual derivative continuity for the time-integrated C.12 native
training comparison. No continuity of the statistically sampled
remainder is taken as an independent assumption. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)

set_option maxHeartbeats 1500000 in
include h hReg in
theorem nativeTrainingAuxVelocity_continuous
    (s : Depth) (a : Θ) :
    Continuous (fun t : Icc (0 : ℝ) T =>
      continuumCoordinateVelocity ρ φ (z t) (p t) s (N.aux t s a)) := by
  let Time := Icc (0 : ℝ) T
  let G (t : Time) := N.aux t s a
  let jb := Function.uncurry (continuumParameterPartial φ)
  have hG : Continuous G := N.aux_continuous.comp (continuous_id.prodMk (continuous_const (y := (s,a))))
  have hJ : Continuous jb := (lipschitz_uncurry_from_partials hReg.parameterPartial_state_lipschitz
    hReg.parameterPartial_parameter_lipschitz).continuous
  obtain ⟨_,Cz,Cp,_,hCz,hCp,hTime⟩ := h.time_estimates hρ hReg
  obtain ⟨_,_,M,_,_,hM,hData⟩ := h.data_profiles_depth_time_moduli hρ hReg
  have hs (t : Time) : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
  let f (t : Time) (xy : X × Z) := -(jb (z t s xy.1,G t)).adjoint (p t s xy.1 xy.2)
  have he (t : Time) : continuumCoordinateVelocity ρ φ (z t) (p t) s (N.aux t s a) =
      ∫ xy, f t xy ∂ρ := by
    rw [continuumCoordinateVelocity,← integral_neg]
    rfl
  simp_rw [he]
  apply continuous_of_dominated (bound := fun _ => (K:ℝ)*M)
  · intro t
    letI := hs t
    have hz := continuumForward_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero (h.forward t t.property) s
    have hp := continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
      (h.forward t t.property) (h.adjoint t t.property) (finiteSolution_profile_bounds h K hReg t t.property).2 s
    have hJC : Continuous (fun xy : X × Z => jb (z t s xy.1,G t)) :=
      hJ.comp ((hz.comp continuous_fst).prodMk continuous_const)
    exact (((ContinuousLinearMap.adjoint.continuous.comp hJC).clm_apply hp).neg).aestronglyMeasurable
  · intro t
    filter_upwards [(hData t t.property t t.property s s).2] with xy hxy
    change ‖-(jb (z t s xy.1,G t)).adjoint (p t s xy.1 xy.2)‖ ≤ _
    rw [norm_neg]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hxy.2 (norm_nonneg _) K.coe_nonneg)
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hReg.parameter_bound _ _
  · exact integrable_const _
  · filter_upwards [ρ.support_mem_ae] with xy hxy
    have hz : Continuous (fun t : Time => z t s xy.1) := by
      let A : ℝ≥0 := ⟨Cz,hCz⟩
      apply (show LipschitzWith A (fun t : Time => z t s xy.1) from ?_).continuous
      apply LipschitzWith.of_dist_le_mul
      intro r t
      rw [dist_eq_norm]
      exact (hTime r r.property t t.property).2.1 s xy.1
    have hp : Continuous (fun t : Time => p t s xy.1 xy.2) := by
      let A : ℝ≥0 := ⟨Cp,hCp⟩
      apply (show LipschitzWith A (fun t : Time => p t s xy.1 xy.2) from ?_).continuous
      apply LipschitzWith.of_dist_le_mul
      intro r t
      rw [dist_eq_norm]
      exact (hTime r r.property t t.property).2.2 s xy hxy
    exact ((ContinuousLinearMap.adjoint.continuous.comp (hJ.comp (hz.prodMk hG))).clm_apply hp).neg

set_option maxHeartbeats 750000 in
include h hReg in
theorem nativeTrainingParameterVelocity_continuous
    (L : ℕ+) (a : Fin L → Θ) (j : Fin L) :
    Continuous (fun t : Icc (0 : ℝ) T => Real.sqrt (L.val : ℝ) •
      (layerVelocity ρ hρ L V φ hφ (N.trained L t a) j -
        continuumCoordinateVelocity ρ φ (z t) (p t) (layerDepth L j) (N.auxVector L t a j))) := by
  have hθ := (N.trained_continuous L).comp (continuous_id.prodMk (continuous_const (y := a)))
  have hL := (locallyLipschitz_layerVelocity ρ hρ L V φ hReg.smooth).continuous.comp hθ
  have hL' := (continuous_apply j).comp hL
  have hA := nativeTrainingAuxVelocity_continuous hρ h hReg N (layerDepth L j) (a j)
  exact continuous_const.smul (hL'.sub hA)

end CompositionalNetwork.CLT

