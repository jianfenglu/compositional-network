import CompositionalNetwork.CLT.ActualRawSamplingProfileModuli
import CompositionalNetwork.CLT.RawSamplingMaximalMoment

/-! The uniform raw forcing path moment at each actual data point. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- This is the probabilistic maximum supplier of Appendix C.9: all
widths, all times and all depths, at every data point of both supports. -/
theorem actual_rawSamplingPath_maximal_eighth
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (G : ℝ → Depth → Θ → Θ)
    (hG0 : ∀ s a, G 0 s a = a)
    (hGD : ∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
      (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t)
    :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ x ∈ (ρ.map Prod.fst).support,
        let F (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) :=
          forwardSamplingProfile φ (μ t) (z t) (G t) s a x
        ∃ hF : Continuous (fun y : (Icc (0:ℝ) T × Depth) × Θ => F y.1.1 y.1.2 y.2),
          ∀ L : ℕ+, (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L F hF a‖^8)
            ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B) ∧
      (∀ xy ∈ ρ.support,
        let F (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) :=
          adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a xy
        ∃ hF : Continuous (fun y : (Icc (0:ℝ) T × Depth) × Θ => F y.1.1 y.1.2 y.2),
          ∀ L : ℕ+, (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L F hF a‖^8)
            ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B) := by
  obtain ⟨MZ,MP,C,hMZ,hMP,hC,hB,hLip⟩ :=
    actual_rawSamplingProfiles_bounds_moduli hT hρ hReg hMom h G hG0 hGD
  obtain ⟨_,_,hG,_⟩ := h.sampling_characteristic_moduli hT hρ hReg hMom G hG0 hGD
  let M := max MZ MP
  let B := 30^8*(4*(hilbertEvenMomentConstant 4*(M^8+(C*T)^8))/
    (1-(4:ℝ)*(2⁻¹)^4/(7/8:ℝ)^8))
  have hM : 0 ≤ M := hMZ.trans (le_max_left _ _)
  have hK : 0 ≤ hilbertEvenMomentConstant 4 :=
    zero_le_one.trans (hilbert_evenMoment_independent_sum (Ω:=Fin (1:ℕ+)→Θ) (H:=Z)
      (ι:=Fin (1:ℕ+)) 4).1
  have hD : 0 < (1-(4:ℝ)*(2⁻¹)^4/(7/8:ℝ)^8) := by norm_num
  refine ⟨B,by dsimp [B]; positivity,?_,?_⟩
  · intro x hx
    let F (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) :=
      forwardSamplingProfile φ (μ t) (z t) (G t) s a x
    change ∃ hF : Continuous (fun y : (Icc (0:ℝ) T × Depth) × Θ => F y.1.1 y.1.2 y.2),
      ∀ L : ℕ+, (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L F hF a‖^8)
        ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B
    apply raw_samplingProfile_maximal_eighth hT μ₀ F hM hC
    · exact fun t s a => ((hB t s a).1 x hx).trans (le_max_left _ _)
    · intro t s
      obtain ⟨hc,hl⟩ := hG t t.property s
      exact integral_forwardSamplingProfile_eq_zero hReg μ₀ (μ t) (G t) s hc.measurable hl (z t) x
    · exact fun t u s r a b => (hLip t u s r a b).1 x hx
  · intro xy hxy
    let F (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) :=
      adjointSamplingProfile φ (μ t) (z t) (p t) (G t) s a xy
    change ∃ hF : Continuous (fun y : (Icc (0:ℝ) T × Depth) × Θ => F y.1.1 y.1.2 y.2),
      ∀ L : ℕ+, (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L F hF a‖^8)
        ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal B
    apply raw_samplingProfile_maximal_eighth hT μ₀ F hM hC
    · exact fun t s a => ((hB t s a).2 xy hxy).trans (le_max_right _ _)
    · intro t s
      obtain ⟨hc,hl⟩ := hG t t.property s
      exact integral_adjointSamplingProfile_eq_zero hReg μ₀ (μ t) (G t) s hc.measurable hl (z t) (p t) xy
    · exact fun t u s r a b => (hLip t u s r a b).2 xy hxy

end CompositionalNetwork
