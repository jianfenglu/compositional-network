import CompositionalNetwork.CLT.ActualSamplingFunctionalCLT
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The native forcing and its weak limit are supported on paths vanishing
along the depth-zero edge, as required by (42). -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal

section Generic
variable {H : Type*} [NormedAddCommGroup H]

/-- The homogeneous initial-depth constraint. -/
def samplingZeroDepthSet : Set C(SamplingSquare,H) :=
  {f | ∀ τ : unitInterval, f (τ,0) = 0}

theorem isClosed_samplingZeroDepthSet : IsClosed (samplingZeroDepthSet (H:=H)) := by
  have eq : samplingZeroDepthSet (H:=H) =
      ⋂ τ : unitInterval, {f : C(SamplingSquare,H) | f (τ,0) = 0} := by
    ext f
    simp [samplingZeroDepthSet]
  rw [eq]
  exact isClosed_iInter fun τ => isClosed_eq (continuous_eval_const _) continuous_const

end Generic

section Forcing
variable {Θ H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup Θ]

theorem initializedSamplingPath_zero_depth {T : ℝ} (hT : 0 ≤ T)
    (F : Icc (0:ℝ) T → Depth → Θ → H)
     (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (L : ℕ+) (a : Fin L → Θ) (τ : unitInterval) :
    initializedSamplingPath hT L F hF a (τ,0) = 0 := by
  change initializedSamplingField L F (samplingPhysicalTime hT τ) (0:ℝ) a = 0
  have hw (i : Fin L) : forcingWeight L i 0 = 0 :=
    forcingWeight_eq_zero_of_le L i (llnDepthGrid_mem_unitInterval L i.castSucc).1
  simp [initializedSamplingField,finiteSamplingField,hw]

variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace C(SamplingSquare,H)] [BorelSpace C(SamplingSquare,H)]

theorem initializedSamplingPathProbability_zero_depth {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (L : ℕ+) :
    ((initializedSamplingPathProbability hT μ₀ F hF L :
      ProbabilityMeasure C(SamplingSquare,H)) : Measure C(SamplingSquare,H)) samplingZeroDepthSet = 1 := by
  change (Measure.map _ (independentInitializationLaw L μ₀)) samplingZeroDepthSet = 1
  rw [Measure.map_apply (continuous_initializedSamplingPath hT L F hF).measurable
    isClosed_samplingZeroDepthSet.measurableSet]
  have he : initializedSamplingPath hT L F hF ⁻¹' samplingZeroDepthSet = univ :=
    eq_univ_of_forall fun a => initializedSamplingPath_zero_depth hT F hF L a
  rw [he, measure_univ]

theorem samplingPath_limit_zero_depth {T : ℝ} (hT : 0 ≤ T)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : Icc (0:ℝ) T → Depth → Θ → H)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (Q : ProbabilityMeasure C(SamplingSquare,H))
    (hQ : Tendsto (fun n => initializedSamplingPathProbability hT μ₀ F hF (samplingWidth n))
      atTop (nhds Q)) :
    ∀ᵐ f : C(SamplingSquare,H) ∂(Q : Measure C(SamplingSquare,H)), ∀ τ : unitInterval, f (τ,0) = 0 := by
  rw [ae_iff]
  change (Q : Measure C(SamplingSquare,H)) samplingZeroDepthSetᶜ = 0
  rw [prob_compl_eq_zero_iff isClosed_samplingZeroDepthSet.measurableSet]
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ
    (isClosed_samplingZeroDepthSet (H:=H))
  have hpre (n : ℕ) :
      ((initializedSamplingPathProbability hT μ₀ F hF (samplingWidth n)) :
        Measure C(SamplingSquare,H)) samplingZeroDepthSet = 1 :=
    initializedSamplingPathProbability_zero_depth hT μ₀ F hF (samplingWidth n)
  simp_rw [hpre, limsup_const] at h
  exact le_antisymm prob_le_one h

end Forcing

end CompositionalNetwork
