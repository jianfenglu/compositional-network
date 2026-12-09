import CompositionalNetwork.CLT.ActualPhysicalGaussianPath
import CompositionalNetwork.CLT.SamplingZeroDepth

/-! The exact finite-readout covariance certificate under the deterministic
time reparameterization used by Theorem 4.5. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped InnerProductSpace

variable {Θ H : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A normalized §4.1 limit certificate at covariance (41) carries
over verbatim to the true physical times and the same output law. -/
theorem physicalSamplingPathCharacteristic_from_normalized
    {T : ℝ} (hT : 0 ≤ T)
    [MeasurableSpace C(SamplingSquare,H)] [BorelSpace C(SamplingSquare,H)]
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,H)]
    [BorelSpace C((Icc (0:ℝ) T) × Depth,H)]
    (μ₀ : Measure (ParameterPath Θ))
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (Q : ProbabilityMeasure C(SamplingSquare,H))
    (hChar : ∀ j : SamplingReadout H,
      (∫ f, samplingReadoutTest j f ∂(Q : Measure C(SamplingSquare,H))) =
        samplingPathGaussianCharacteristic hT μ₀ F j)
    (m : ℕ) (time : Fin m → Icc (0:ℝ) T) (depth : Fin m → Depth)
    (test : Fin m → H) (u : ℝ) :
    let P := Q.map (continuous_samplingPathAtPhysicalTime hT).measurable.aemeasurable
    (∫ f : C((Icc (0:ℝ) T) × Depth,H),
      Complex.exp ((u:ℂ)*((∑ i, ⟪f (time i,depth i),test i⟫_ℝ : ℝ):ℂ)*
        Complex.I) ∂(P : Measure C((Icc (0:ℝ) T) × Depth,H))) =
      Complex.exp ((-(u^2*limitSamplingReadoutVariance μ₀ F time depth test/2):ℝ):ℂ) := by
  let D := C((Icc (0:ℝ) T) × Depth,H)
  let A : C(SamplingSquare,H) → D := samplingPathAtPhysicalTime hT
  let j : SamplingReadout H := ⟨m,fun i => (samplingNormalizedTime hT (time i),depth i),test,u⟩
  let g (f : D) := Complex.exp ((u:ℂ)*
    ((∑ i, ⟪f (time i,depth i),test i⟫_ℝ : ℝ):ℂ)*Complex.I)
  have hg : Continuous g := by
    apply Complex.continuous_exp.comp
    refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).mul continuous_const
    exact continuous_finset_sum _ (fun i _ => (continuous_eval_const _).inner continuous_const)
  change (∫ f : D, g f ∂Measure.map A (Q : Measure C(SamplingSquare,H))) = _
  rw [integral_map (continuous_samplingPathAtPhysicalTime hT).measurable.aemeasurable hg.aestronglyMeasurable]
  have hread (f : C(SamplingSquare,H)) : g (A f) = samplingReadoutTest j f := by
    rw [samplingReadoutTest_apply]
    rfl
  change (∫ f : C(SamplingSquare,H), g (A f) ∂(Q : Measure C(SamplingSquare,H))) = _
  simp_rw [hread]
  simpa only [samplingPathGaussianCharacteristic,j,samplingPhysicalTime_normalized] using hChar j

/-- The physical forcing law is supported on the depth-zero boundary
and has exactly the finite characteristic functions in (41). -/
def PhysicalForcingCovarianceCertificate
    {T : ℝ} [MeasurableSpace C((Icc (0:ℝ) T) × Depth,H)]
    (ν : Measure C((Icc (0:ℝ) T) × Depth,H))
    (μ₀ : Measure (ParameterPath Θ)) (F : Icc (0:ℝ) T → Depth → Θ → H) : Prop :=
  (∀ᵐ f : C((Icc (0:ℝ) T) × Depth,H) ∂ν, ∀ t : Icc (0:ℝ) T, f (t,0) = 0) ∧
  ∀ (m : ℕ) (time : Fin m → Icc (0:ℝ) T) (depth : Fin m → Depth)
    (test : Fin m → H) (u : ℝ),
      (∫ f : C((Icc (0:ℝ) T) × Depth,H),
        Complex.exp ((u:ℂ)*((∑ i, ⟪f (time i,depth i),test i⟫_ℝ : ℝ):ℂ)*
          Complex.I) ∂ν) =
        Complex.exp ((-(u^2*limitSamplingReadoutVariance μ₀ F time depth test/2):ℝ):ℂ)

/-- Preserve the actual covariance and boundary certificate under the
physical pushforward, with the same finite-depth law on both sides. -/
theorem physicalForcingCovarianceCertificate_from_normalized
    [BorelSpace Θ] [SecondCountableTopology Θ]
    {T : ℝ} (hT : 0 ≤ T)
    [MeasurableSpace C(SamplingSquare,H)] [BorelSpace C(SamplingSquare,H)]
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,H)] [BorelSpace C((Icc (0:ℝ) T) × Depth,H)]
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (Q : ProbabilityMeasure C(SamplingSquare,H))
    (hQ : Filter.Tendsto
      (fun n => initializedSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      Filter.atTop (nhds Q))
    (hChar : ∀ j : SamplingReadout H,
      (∫ f, samplingReadoutTest j f ∂(Q : Measure C(SamplingSquare,H))) =
        samplingPathGaussianCharacteristic hT μ₀ F j) :
    let P := Q.map (continuous_samplingPathAtPhysicalTime hT).measurable.aemeasurable
    PhysicalForcingCovarianceCertificate (P : Measure C((Icc (0:ℝ) T) × Depth,H)) μ₀ F := by
  let D := C((Icc (0:ℝ) T) × Depth,H)
  let A : C(SamplingSquare,H) → D := samplingPathAtPhysicalTime hT
  have hA : Continuous A := continuous_samplingPathAtPhysicalTime hT
  dsimp only
  constructor
  · have hzero := samplingPath_limit_zero_depth hT μ₀ F hF Q hQ
    change ∀ᵐ f : D ∂(Measure.map A (Q : Measure C(SamplingSquare,H))),
      ∀ t : Icc (0:ℝ) T, f (t,0) = 0
    apply (ae_map_iff hA.measurable.aemeasurable ?_).2
    · exact hzero.mono fun f hf t => hf (samplingNormalizedTime hT t)
    · have ht : IsClosed {f : D | ∀ t : Icc (0:ℝ) T, f (t,0) = 0} := by
        rw [show {f : D | ∀ t : Icc (0:ℝ) T, f (t,0)=0} =
          ⋂ t : Icc (0:ℝ) T, {f : D | f (t,0)=0} from by ext f; simp]
        exact isClosed_iInter fun t => isClosed_eq (continuous_eval_const _) continuous_const
      exact ht.measurableSet
  · exact physicalSamplingPathCharacteristic_from_normalized hT μ₀ F Q hChar

end CompositionalNetwork.CLT
