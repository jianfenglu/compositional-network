import CompositionalNetwork.CLT.NativeWeightedColumnSum
import CompositionalNetwork.CLT.ActualWeightedJointSource
import CompositionalNetwork.CLT.WeightedCompactTimeMesh

/-! Compact containment in the honest physical response norm of C.10. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open PhysicalResponseModel
open scoped ENNReal NNReal InnerProductSpace

set_option maxSynthPendingDepth 3 in
/-- Currying and splitting the Hilbert direct sum into the product max
norm is contractive. The same assertion does not rely on any cutoff. -/
theorem lipschitzWith_physicalForcingOfSamplingPath
    {X Z : Type*} [MeasurableSpace X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [MeasurableSpace Z] {T : ℝ} {ρ : Measure (X × Z)} :
    LipschitzWith 1 (physicalForcingOfSamplingPath (T:=T) (ρ:=ρ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  rw [ContinuousMap.sub_apply,Prod.norm_def]
  apply max_le
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro s
    change ‖(u (t,s)).fst-(v (t,s)).fst‖ ≤ ‖u-v‖
    exact (WithLp.norm_fst_le (ForwardDataHilbert ρ) ((u-v) (t,s))).trans
      (ContinuousMap.norm_coe_le_norm _ _)
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro s
    change ‖(u (t,s)).snd-(v (t,s)).snd‖ ≤ ‖u-v‖
    exact (WithLp.norm_snd_le (ForwardDataHilbert ρ) ((u-v) (t,s))).trans
      (ContinuousMap.norm_coe_le_norm _ _)

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxHeartbeats 1600000 in
set_option maxSynthPendingDepth 3 in
/-- Compact response paths for the same physical response model, in the
product of the state path and the global unweighted canonical
representative path. That topology bounds every drawn label evaluation. -/
theorem nativeWeightedResponse_compact_containment
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {K : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K) (hMom : InitialPathMoment μ₀)
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (hActual : ∀ (t : Icc (0:ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set (PhysicalForcing T ρ × ResponsePath T (BoundedContinuousFunction (Depth×Θ) Θ)),
      IsCompact K ∧ ∀ (L : ℕ+),
      let W (a : Fin L → Θ) := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a)
      (independentInitializationLaw L μ₀)
        {a | ((m.coeff.solve hT (W a)).1,m.responseRepresentative hT (W a)) ∉ K} ≤ ENNReal.ofReal η := by
  letI : MeasurableSpace (SamplingProfileSpace ρ) := borel _
  letI : BorelSpace (SamplingProfileSpace ρ) := ⟨rfl⟩
  letI : SecondCountableTopology (SamplingProfileSpace ρ) := samplingProfileSpace_secondCountable ρ
  obtain ⟨F₀,M,hM,hF₀,_,hFB,hZero⟩ := exists_centeredJointSamplingProfile_of_actualCharacteristic
    hT hρ hReg hsol m.G m.characteristic_zero m.characteristic_deriv hMom
  have heq : F₀ = F := by
    funext t s a
    obtain ⟨hZ₀,hP₀,hJ₀⟩ := hF₀ t s a
    obtain ⟨hZ,hP,hJ⟩ := hActual t s a
    exact hJ₀.trans hJ.symm
  subst F₀
  obtain ⟨C,hC,hLip⟩ := actual_jointSamplingProfile_time_depth_label_modulus hT hρ hReg hMom hsol
    m.G m.characteristic_zero m.characteristic_deriv F hActual
  have hCont (t : Icc (0:ℝ) T) (s : Depth) : Continuous (F t s) := by
    have ht : Continuous (fun a : Θ => ((t,s),a)) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_apply] using hF.comp ht
  have hCenter (t : Icc (0:ℝ) T) (s : Depth) (k : SamplingProfileSpace ρ) :
      (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0 := by
    have hi : Integrable (F t s) (depthMarginal μ₀ s) :=
      Integrable.of_bound (hCont t s).aestronglyMeasurable M
        (Filter.Eventually.of_forall (hFB t s))
    have hc := (innerSL ℝ k).integral_comp_comm hi
    simp only [hZero t s,map_zero,innerSL_apply_apply] at hc
    simpa only [real_inner_comm] using hc
  obtain ⟨Q,hQ,hProb⟩ := initializedSamplingPath_compact_containment hT μ₀ hMom F hF hM hC
    hFB hCont hCenter hLip hη
  let U (w : C(SamplingSquare,SamplingProfileSpace ρ)) :=
    physicalForcingOfSamplingPath (samplingPathAtPhysicalTime hT w)
  let A (w : C(SamplingSquare,SamplingProfileSpace ρ)) := (m.coeff.solve hT (U w)).1
  let R (w : C(SamplingSquare,SamplingProfileSpace ρ)) :=
    (A w,m.responseRepresentative hT (U w))
  have hU : Continuous U := lipschitzWith_physicalForcingOfSamplingPath.continuous.comp
    (continuous_samplingPathAtPhysicalTime hT)
  have hA : Continuous A := continuous_fst.comp ((m.coeff.solve hT).continuous.comp hU)
  have hR : Continuous R := hA.prodMk ((m.point.profile hT).continuous.comp hA)
  refine ⟨R '' Q,hQ.image hR,?_⟩
  intro L W
  letI : MeasurableSpace C(SamplingSquare,SamplingProfileSpace ρ) := borel _
  letI : BorelSpace C(SamplingSquare,SamplingProfileSpace ρ) := ⟨rfl⟩
  have hmeas : Measurable (initializedSamplingPath hT L F hF) :=
    (continuous_initializedSamplingPath hT L F hF).measurable
  have hp := hProb L
  rw [Measure.map_apply hmeas hQ.isClosed.measurableSet.compl] at hp
  apply (measure_mono ?_).trans hp
  intro a ha haQ
  exact ha ⟨initializedSamplingPath hT L F hF a,haQ,rfl⟩

end CompositionalNetwork.CLT
