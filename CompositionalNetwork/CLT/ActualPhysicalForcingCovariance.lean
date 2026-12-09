import CompositionalNetwork.CLT.PhysicalSamplingLimitCovariance

/-! Eq. (41) and boundary (42) for the *same* canonical forcing law consumed
by the native trained weak transfer, not an additional Gaussian approximation. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Any already constructed weak limit of the exact canonical physical
forcing has (41) and the depth-zero property of (42). This uses uniqueness
only of the physical probability limit of the very same width sequence. -/
theorem actual_physicalSamplingLimit_covarianceCertificate
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (G : ℝ → Depth → Θ → Θ)
    (hG0 : ∀ s a, G 0 s a = a)
    (hGD : ∀ s a t, t ∈ Icc (0:ℝ) T → HasDerivWithinAt (fun u => G u s a)
      (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (hActual : ∀ (t : Icc (0:ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP)
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)]
    [BorelSpace C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)]
    (ν : ProbabilityMeasure C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ))
    (hν : Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (𝓝 ν)) :
    PhysicalForcingCovarianceCertificate
      (ν : Measure C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)) μ₀ F := by
  let H := SamplingProfileSpace ρ
  let W := C((Icc (0:ℝ) T) × Depth,H)
  let S := C(SamplingSquare,H)
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : SecondCountableTopology H := samplingProfileSpace_secondCountable ρ
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  obtain ⟨F₀,M,hM,hF₀,_,hB₀,hZ⟩ :=
    exists_centeredJointSamplingProfile_of_actualCharacteristic hT hρ hReg h G hG0 hGD hMom
  have hEq : F = F₀ := by
    funext t s a
    obtain ⟨_,_,h₁⟩ := hActual t s a
    obtain ⟨_,_,h₂⟩ := hF₀ t s a
    exact h₁.trans h₂.symm
  have hBF : ∀ t s a, ‖F t s a‖ ≤ M := hEq ▸ hB₀
  have hZF (t : Icc (0:ℝ) T) (s : Depth) :
      (∫ a, F t s a ∂depthMarginal μ₀ s) = 0 := hEq ▸ hZ t s
  have hCont (t : Icc (0:ℝ) T) (s : Depth) : Continuous (F t s) := hF.comp
    (continuous_const.prodMk continuous_id : Continuous (fun a : Θ => ((t,s),a)))
  have hC (t : Icc (0:ℝ) T) (s : Depth) (v : H) :
      (∫ a, ⟪F t s a,v⟫_ℝ ∂depthMarginal μ₀ s) = 0 := by
    have hInt : Integrable (F t s) (depthMarginal μ₀ s) :=
      Integrable.of_bound (hCont t s).aestronglyMeasurable M (Eventually.of_forall (hBF t s))
    calc
      _ = ∫ a, ⟪v,F t s a⟫_ℝ ∂depthMarginal μ₀ s :=
        integral_congr_ae (Eventually.of_forall fun a => real_inner_comm _ _)
      _ = ⟪v,∫ a, F t s a ∂depthMarginal μ₀ s⟫_ℝ := integral_inner hInt v
      _ = _ := by rw [hZF t s,inner_zero_right]
  obtain ⟨D,hD,hLip⟩ := actual_jointSamplingProfile_time_depth_label_modulus hT hρ hReg hMom h
    G hG0 hGD F hActual
  obtain ⟨ν₀,hν₀,hChar⟩ := initializedSamplingPath_tendsto_gaussian_characteristics
    hT μ₀ hMom F hF hM hD hBF hCont hC hLip
  let P : ProbabilityMeasure W := ν₀.map
    (continuous_samplingPathAtPhysicalTime hT).measurable.aemeasurable
  have hn : Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (𝓝 P) := initializedPhysicalSamplingPath_tendsto hT μ₀ F hF ν₀ hν₀
  have hId : ν = P := tendsto_nhds_unique hν hn
  rw [hId]
  exact physicalForcingCovarianceCertificate_from_normalized hT μ₀ F hF ν₀ hν₀ hChar

end CompositionalNetwork.CLT
