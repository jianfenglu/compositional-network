import CompositionalNetwork.CLT.DyadicPathMaximalMoment
import CompositionalNetwork.CLT.InitializedSamplingPathTightness

/-! A uniform raw-field maximum moment, available before any stochastic
linearization of the trained dynamics. -/
namespace CompositionalNetwork
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

variable {Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The random forcing has a genuine uniform eighth moment of the
path supremum. This applies to raw forward/adjoint values at fixed
data points once C.1 is instantiated pointwise. -/
theorem lintegral_pow_eight_norm_initializedSamplingPath_le {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hB : ∀ t s a, ‖F t s a‖ ≤ M) (hC₀ : ∀ t s, Continuous (F t s))
    (h0 : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (hLip : ∀ t u : Icc (0:ℝ) T, ∀ s : Depth, ∀ a,
      ‖F t s a-F u s a‖ ≤ C*|(t:ℝ)-(u:ℝ)|)
    (L : ℕ+) :
    (∫⁻ a, ENNReal.ofReal (‖initializedSamplingPath hT L F hF a‖^8)
      ∂independentInitializationLaw L μ₀) ≤
      ENNReal.ofReal (30^8*(4*(hilbertEvenMomentConstant 4*(M^8+(C*T)^8))/
        (1-(4:ℝ)*(2⁻¹)^4/(7/8:ℝ)^8))) := by
  letI : MeasurableSpace C(SamplingSquare,H) := borel _
  letI : BorelSpace C(SamplingSquare,H) := ⟨rfl⟩
  have hK : 0 ≤ hilbertEvenMomentConstant 4 :=
    zero_le_one.trans (hilbert_evenMoment_independent_sum (Ω:=Fin L→Θ) (H:=H) (ι:=Fin L) 4).1
  refine lintegral_pow_eight_norm_samplingPath_le (independentInitializationLaw L μ₀)
    (initializedSamplingPath hT L F hF) (continuous_initializedSamplingPath hT L F hF).measurable
    ?_ (by positivity)
    (fun n e => integrable_samplingPath_increment_eighth hT L μ₀ F hF hB _ _)
    (initializedSamplingPath_edge_eighthMoment_le hT μ₀ F hF hM hC hB hC₀ h0 hLip L)
  intro a
  change initializedSamplingField L F (samplingPhysicalTime hT 0) (0:ℝ) a = 0
  have hw (i : Fin L) : forcingWeight L i 0 = 0 :=
    forcingWeight_eq_zero_of_le L i (llnDepthGrid_mem_unitInterval L i.castSucc).1
  simp [initializedSamplingField,finiteSamplingField,hw]

end CompositionalNetwork
