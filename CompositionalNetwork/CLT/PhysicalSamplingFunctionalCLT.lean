import CompositionalNetwork.CLT.SamplingPhysicalRectangle
import CompositionalNetwork.CLT.SamplingZeroDepth

/-! The native Proposition 4.1 on the literal physical rectangle, with
both the Gaussian law and the boundary condition needed in Proposition 4.3. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- Proposition 4.1 under the checked continuum characteristic. The
topology is the uniform topology on the physical `[0,T] × [0,1]`.
The limiting Gaussian finite readouts use the covariance (41) and are
supported on paths satisfying (42). -/
theorem actual_physicalSamplingPath_functionalCLT
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    let H := SamplingProfileSpace ρ
    let D := C((Icc (0:ℝ) T) × Depth,H)
    letI : MeasurableSpace C(SamplingSquare,H) := borel _
    letI : BorelSpace C(SamplingSquare,H) := ⟨rfl⟩
    letI : MeasurableSpace D := borel _
    letI : BorelSpace D := ⟨rfl⟩
    ∃ (G : ℝ → Depth → Θ → Θ)
      (F : Icc (0:ℝ) T → Depth → Θ → H)
      (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
      (Q : ProbabilityMeasure D),
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0:ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ t : Icc (0:ℝ) T, ∀ s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (G t) s a hZ hP) ∧
      Tendsto (fun n => initializedPhysicalSamplingPathProbability hT μ₀ F hF (samplingWidth n))
        atTop (nhds Q) ∧
      (∀ᵐ f : D ∂(Q : Measure D), ∀ t : Icc (0:ℝ) T, f (t,0) = 0) ∧
      ∀ (m : ℕ) (time : Fin m → Icc (0:ℝ) T) (depth : Fin m → Depth)
        (test : Fin m → H) (u : ℝ),
        (∫ f : D, Complex.exp ((u:ℂ)*((∑ i, ⟪f (time i,depth i),test i⟫_ℝ : ℝ):ℂ)*
          Complex.I) ∂(Q : Measure D)) =
        Complex.exp ((-(u^2*limitSamplingReadoutVariance μ₀ F time depth test/2):ℝ):ℂ) := by
  let H := SamplingProfileSpace ρ
  let D := C((Icc (0:ℝ) T) × Depth,H)
  letI : MeasurableSpace C(SamplingSquare,H) := borel _
  letI : BorelSpace C(SamplingSquare,H) := ⟨rfl⟩
  letI : MeasurableSpace D := borel _
  letI : BorelSpace D := ⟨rfl⟩
  obtain ⟨G,F,hF,Q,hG0,hGD,hG,hQ,hChar⟩ := actual_samplingPath_functionalCLT hT hρ hReg hMom h
  let A : C(SamplingSquare,H) → D := samplingPathAtPhysicalTime hT
  have hA : Continuous A := continuous_samplingPathAtPhysicalTime hT
  let P := Q.map hA.measurable.aemeasurable
  refine ⟨G,F,hF,P,hG0,hGD,hG, initializedPhysicalSamplingPath_tendsto hT μ₀ F hF Q hQ,?_,?_⟩
  · have hzero := samplingPath_limit_zero_depth hT μ₀ F hF Q hQ
    change ∀ᵐ f : D ∂(Measure.map A (Q : Measure C(SamplingSquare,H))),
      ∀ t : Icc (0:ℝ) T, f (t,0) = 0
    apply (ae_map_iff hA.measurable.aemeasurable ?_).2
    · exact hzero.mono fun f hf t => hf (samplingNormalizedTime hT t)
    · have ht : IsClosed {f : D | ∀ t : Icc (0:ℝ) T, f (t,0)=0} := by
        rw [show {f : D | ∀ t : Icc (0:ℝ) T, f (t,0)=0} =
          ⋂ t : Icc (0:ℝ) T, {f : D | f (t,0)=0} from by ext f; simp]
        exact isClosed_iInter fun t => isClosed_eq (continuous_eval_const _) continuous_const
      exact ht.measurableSet
  · intro m time depth test u
    let j : SamplingReadout H := ⟨m,
      fun i => (samplingNormalizedTime hT (time i),depth i),test,u⟩
    let g (f : D) := Complex.exp ((u:ℂ)*
      ((∑ i, ⟪f (time i,depth i),test i⟫_ℝ : ℝ):ℂ)*Complex.I)
    have hg : Continuous g := by
      apply Complex.continuous_exp.comp
      refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).mul continuous_const
      exact continuous_finset_sum _ (fun i _ => (continuous_eval_const _).inner continuous_const)
    change (∫ f : D, g f ∂Measure.map A (Q : Measure C(SamplingSquare,H))) = _
    rw [integral_map hA.measurable.aemeasurable hg.aestronglyMeasurable]
    have hread (f : C(SamplingSquare,H)) : g (A f) = samplingReadoutTest j f := by
      rw [samplingReadoutTest_apply]
      rfl
    simp_rw [hread]
    simpa only [samplingPathGaussianCharacteristic,j,samplingPhysicalTime_normalized] using hChar j

end CompositionalNetwork
