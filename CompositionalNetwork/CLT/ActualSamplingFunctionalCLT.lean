import CompositionalNetwork.CLT.ActualSamplingPathTightness
import CompositionalNetwork.CLT.SamplingCharacteristicLimit
import CompositionalNetwork.CLT.SamplingPathMeasureExt
import CompositionalNetwork.CLT.TightProbabilityIdentification

/-! Proposition 4.1: the native joint forcing converges in law in the
uniform continuous-path space. The limit is identified by all finite
Gaussian characteristic functions and the literal covariance (41). -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped InnerProductSpace NNReal ENNReal

section Generic
variable {Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [SecondCountableTopology Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable [MeasurableSpace C(SamplingSquare,H)] [BorelSpace C(SamplingSquare,H)]

/-- The probability law of the actual sampled continuous forcing. -/
noncomputable def initializedSamplingPathProbability {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (L : ℕ+) : ProbabilityMeasure C(SamplingSquare,H) :=
  ⟨_, Measure.isProbabilityMeasure_map
      ((continuous_initializedSamplingPath hT L F hF).measurable.aemeasurable
        (μ := independentInitializationLaw L μ₀))⟩

/-- The finite characteristic formula on the continuous-path law,
with the same full forward/adjoint readout for every test. -/
noncomputable def samplingPathGaussianCharacteristic {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) (F : Icc (0:ℝ) T → Depth → Θ → H)
    (j : SamplingReadout H) : ℂ :=
  Complex.exp ((-(j.frequency^2*limitSamplingReadoutVariance μ₀ F
      (fun i => samplingPhysicalTime hT (j.point i).1) (fun i => (j.point i).2) j.direction/2):ℝ):ℂ)

/-- A continuous limit law, obtained by tightness rather than by assuming a
Gaussian measure on path space. The covariance parameter of every finite
characteristic is the exact integrated covariance on the native profiles. -/
theorem initializedSamplingPath_tendsto_gaussian_characteristics {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC₀ : ∀ t s, Continuous (F t s))
    (h0 : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (hLip : ∀ t u : Icc (0:ℝ) T, ∀ s r : Depth, ∀ a b,
      ‖F t s a-F u r b‖ ≤ C*(|(t:ℝ)-(u:ℝ)|+|(s:ℝ)-(r:ℝ)|+dist a b)) :
    ∃ Q : ProbabilityMeasure C(SamplingSquare,H),
      Tendsto (fun n => initializedSamplingPathProbability hT μ₀ F hF (samplingWidth n))
        atTop (nhds Q) ∧
      ∀ j : SamplingReadout H, (∫ f, samplingReadoutTest j f ∂(Q : Measure _)) =
        samplingPathGaussianCharacteristic hT μ₀ F j := by
  let P (n : ℕ) := initializedSamplingPathProbability hT μ₀ F hF (samplingWidth n)
  let obs (j : SamplingReadout H) (Q : ProbabilityMeasure C(SamplingSquare,H)) :=
    ∫ f, samplingReadoutTest j f ∂(Q : Measure _)
  apply exists_tendsto_probability_of_compact_containment P obs
    (samplingPathGaussianCharacteristic hT μ₀ F)
  · intro η hη
    obtain ⟨K,hK,hP⟩ := initializedSamplingPath_compact_containment
      hT μ₀ hMom F hF hM hC hB hC₀ h0 hLip hη
    refine ⟨K,hK,fun n => ?_⟩
    have hm : (inferInstance : MeasurableSpace C(SamplingSquare,H)) = borel _ :=
      BorelSpace.measurable_eq
    change (@Measure.map _ _ _ (inferInstance : MeasurableSpace C(SamplingSquare,H))
      (initializedSamplingPath hT (samplingWidth n) F hF)
      (independentInitializationLaw (samplingWidth n) μ₀)) Kᶜ ≤ ENNReal.ofReal η
    rw [hm]
    exact hP (samplingWidth n)
  · exact fun j => continuous_integral_complex_boundedContinuousFunction (samplingReadoutTest j)
  · exact samplingPath_probability_ext
  · intro j
    let time (i : Fin j.count) := samplingPhysicalTime hT (j.point i).1
    let depth (i : Fin j.count) := (j.point i).2
    have hV := tendsto_samplingReadoutVariance μ₀ hMom F hM hC hB hC₀ h0
      (fun t s r a b => by simpa using hLip t t s r a b) time depth j.direction
    have hh := tendsto_samplingCharacteristic_of_variance μ₀ F hM hB hC₀ h0
      time depth j.direction j.frequency _ hV
    apply hh.congr
    intro n
    have hm := (continuous_initializedSamplingPath hT (samplingWidth n) F hF).measurable
    show _ = obs j (P n)
    change _ = ∫ f, samplingReadoutTest j f ∂(Measure.map _ _)
    rw [integral_map hm.aemeasurable (samplingReadoutTest j).continuous.aestronglyMeasurable]
    unfold scalarCharacteristic
    apply integral_congr_ae
    exact Eventually.of_forall fun a => (samplingReadoutTest_apply j (initializedSamplingPath hT _ F hF a)).symm

end Generic

section Native
variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- Native functional CLT for the jointly sampled forward and adjoint
forcing under the actual continuum solution.  Time is normalized by
`samplingPhysicalTime`, the identity in depth is literal, and (41)
is used through the Gaussian characteristic of every finite linear
readout. -/
theorem actual_samplingPath_functionalCLT
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    letI : MeasurableSpace C(SamplingSquare,SamplingProfileSpace ρ) := borel _
    letI : BorelSpace C(SamplingSquare,SamplingProfileSpace ρ) := ⟨rfl⟩
    ∃ (G : ℝ → Depth → Θ → Θ)
      (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
      (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
      (Q : ProbabilityMeasure C(SamplingSquare,SamplingProfileSpace ρ)),
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0:ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ t : Icc (0:ℝ) T, ∀ s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP) ∧
      Tendsto (fun n => initializedSamplingPathProbability hT μ₀ F hF (samplingWidth n))
        atTop (nhds Q) ∧
      ∀ j : SamplingReadout (SamplingProfileSpace ρ),
        (∫ f, samplingReadoutTest j f ∂(Q : Measure _)) =
          samplingPathGaussianCharacteristic hT μ₀ F j := by
  letI : MeasurableSpace (SamplingProfileSpace ρ) := borel _
  letI : BorelSpace (SamplingProfileSpace ρ) := ⟨rfl⟩
  letI : MeasurableSpace C(SamplingSquare,SamplingProfileSpace ρ) := borel _
  letI : BorelSpace C(SamplingSquare,SamplingProfileSpace ρ) := ⟨rfl⟩
  letI : SecondCountableTopology (SamplingProfileSpace ρ) := samplingProfileSpace_secondCountable ρ
  obtain ⟨G,F,M,hM,hG0,hGD,hG,hC,hB,hCenter⟩ := exists_actual_jointSamplingProfile hT hρ hReg h
  obtain ⟨C,hC₀,hLip⟩ := actual_jointSamplingProfile_time_depth_label_modulus hT hρ hReg hMom h
    G hG0 hGD F hG
  have hF := continuous_samplingProfile_of_modulus F hC₀ hLip
  obtain ⟨Q,hQ,hChar⟩ := initializedSamplingPath_tendsto_gaussian_characteristics
    hT μ₀ hMom F hF hM hC₀ hB hC hCenter hLip
  exact ⟨G,F,hF,Q,hG0,hGD,hG,hQ,hChar⟩

end Native

end CompositionalNetwork
