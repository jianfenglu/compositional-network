import CompositionalNetwork.CLT.GaussianPhysicalSamplingPath
import CompositionalNetwork.CLT.ActualWeightedJointSource

/-! Attach centered Banach Gaussianity to the already constructed
actual Proposition 4.1 physical weak law, on the very same profiles. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal InnerProductSpace

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- On the very same solved continuum characteristic, profile, and
weak limit as Proposition 4.1, all continuous linear probes are centered
Gaussian. This needs no trained fluctuation limit or Lemma 4.4. -/
theorem actual_physicalSamplingLimit_centeredGaussianDual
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
    (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0 : ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (hActual : ∀ (t : Icc (0 : ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP)
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)]
    [BorelSpace C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)]
    (ν : ProbabilityMeasure C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ))
    (hν : Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (𝓝 ν)) :
    CenteredGaussianDualCharacteristic (ν : Measure C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)) := by
  obtain ⟨F₀,M,hM,hF₀,_,hB,hZ⟩ :=
    exists_centeredJointSamplingProfile_of_actualCharacteristic hT hρ hReg h G hG0 hGD hMom
  have hEq : F = F₀ := by
    funext t s a
    obtain ⟨_,_,h₁⟩ := hActual t s a
    obtain ⟨_,_,h₂⟩ := hF₀ t s a
    exact h₁.trans h₂.symm
  have hBF : ∀ t s a, ‖F t s a‖ ≤ M := hEq ▸ hB
  have hZF (t : Icc (0:ℝ) T) (s : Depth) :
      (∫ a, F t s a ∂depthMarginal μ₀ s) = 0 := hEq ▸ hZ t s
  refine physicalSamplingPath_centeredGaussianDual_of_tendsto hT μ₀ F hF hM hBF ?_ ν hν
  intro t s v
  have hCont : Continuous (F t s) := hF.comp
    (continuous_const.prodMk continuous_id : Continuous (fun a : Θ => ((t,s),a)))
  have hInt : Integrable (F t s) (depthMarginal μ₀ s) :=
    Integrable.of_bound hCont.aestronglyMeasurable M (Eventually.of_forall (hBF t s))
  calc
    _ = ∫ a, ⟪v,F t s a⟫_ℝ ∂depthMarginal μ₀ s :=
      integral_congr_ae (Eventually.of_forall fun a => real_inner_comm _ _)
    _ = ⟪v,∫ a, F t s a ∂depthMarginal μ₀ s⟫_ℝ := integral_inner hInt v
    _ = _ := by rw [hZF t s,inner_zero_right]

end CompositionalNetwork.CLT
