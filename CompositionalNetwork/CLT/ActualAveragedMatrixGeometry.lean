module

public import CompositionalNetwork.CLT.AveragedMatrixKernel
public import CompositionalNetwork.CLT.LinearizationGeometry
import CompositionalNetwork.ContinuumFiniteMoment
import CompositionalNetwork.ContinuumMomentLaw
import CompositionalNetwork.ContinuumTimeEstimatesAssembly

/-! Uniform actual A/B geometry from the proved continuum profile estimates
and the original same-path initial moments. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 750000 in
theorem actual_averageMatrix_geometry
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (k : Z × Θ → E) (L : ℝ≥0) (hL : LipschitzWith L k) {M : ℝ} (hM : ∀ q, ‖k q‖ ≤ M)
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|)
    (hLaw : ∀ (t : Icc (0 : ℝ) T) (s : Depth),
      depthMarginal (μ t) s = Measure.map (G t s) (depthMarginal μ₀ s)) :
    (∀ (t : Icc (0 : ℝ) T) (s : Depth) x, ‖depthAverageMatrix k (μ t) s (z t s x)‖ ≤ M) ∧
    (∀ (t : Icc (0 : ℝ) T) (s : Depth), Continuous (fun x => depthAverageMatrix k (μ t) s (z t s x))) ∧
    ∃ Ds Dt : ℝ≥0,
      (∀ (t : Icc (0 : ℝ) T) (r s : Depth), ∀ᵐ x ∂ρ.map Prod.fst,
        ‖depthAverageMatrix k (μ t) r (z t r x) - depthAverageMatrix k (μ t) s (z t s x)‖
          ≤ (Ds : ℝ) * |(r : ℝ) - s|) ∧
      (∀ (t u : Icc (0 : ℝ) T) (s : Depth) (x : X),
        ‖depthAverageMatrix k (μ t) s (z t s x) - depthAverageMatrix k (μ u) s (z u s x)‖
          ≤ (Dt : ℝ) * |(t : ℝ) - u|) := by
  obtain ⟨Mpath, hMp, hPath⟩ := h.depthMoment_of_regularResidual hT hρ hMom K hReg
  obtain ⟨Dz, _, hDz, _, hDepth⟩ := actual_profile_depth_difference hρ h K hReg
  obtain ⟨_, Tz, _, _, hTz, _, hTime⟩ := h.time_estimates hρ hReg
  have hGcont (t : Icc (0 : ℝ) T) (s : Depth) : Continuous (G t s) := by
    apply (show LipschitzWith Cg (G t s) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul (f := G t s)
    intro a b
    simpa only [dist_eq_norm, sub_self, abs_zero, add_zero, mul_comm] using hGS t s s a b
  refine ⟨?_, ?_, ⟨(L : ℝ) * (Dz + Real.sqrt Mpath), by positivity⟩,
    ⟨(L : ℝ) * (Tz + Bg), by positivity⟩, ?_, ?_⟩
  · intro t s x
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
    exact norm_depthAverageMatrix_le k hM (μ t) s (z t s x)
  · intro t s
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
    have hDep : Continuous (depthAverageMatrix k (μ t) s) := by
      apply (show LipschitzWith L (depthAverageMatrix k (μ t) s) from ?_).continuous
      apply LipschitzWith.of_dist_le_mul (f := depthAverageMatrix k (μ t) s)
      intro a b
      rw [dist_eq_norm (depthAverageMatrix k (μ t) s a), dist_eq_norm a]
      exact norm_depthAverageMatrix_state_sub_le k L hL hM (μ t) s a b
    exact hDep.comp (continuumForward_continuous_data (μ t) K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero (h.forward t t.property) s)
  · intro t r s
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
    obtain ⟨hd, hdSq, hBm⟩ := depthMoment_bochner_of_lintegral r s hMp (hPath t t.property r s)
    filter_upwards [(hDepth t).2.1 r s] with x hx
    have H := norm_depthAverageMatrix_depth_sub_le k L hL hM (μ t) r s (z t r x) (z t s x)
      (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hd hdSq hBm
    refine H.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hx _) L.coe_nonneg) ?_)
    change (L : ℝ) * (Dz * |(r : ℝ) - s| + Real.sqrt Mpath * |(r : ℝ) - s|) ≤ _
    rw [← add_mul, ← mul_assoc]
    exact le_rfl
  · intro t u s x
    have H := norm_depthAverageMatrix_time_sub_le k L hL hM (μ t) (μ u) (depthMarginal μ₀ s) s
      (z t s x) (z u s x) (G t s) (G u s) (hGcont t s).measurable (hGcont u s).measurable
      (hLaw t s) (hLaw u s) (hGT t u s)
    have hZ := (hTime t t.property u u.property).2.1 s x
    refine H.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hZ _) L.coe_nonneg) ?_)
    change (L : ℝ) * (Tz * |(t : ℝ) - u| + (Bg : ℝ) * |(t : ℝ) - u|) ≤ _
    rw [← add_mul, ← mul_assoc]
    exact le_rfl

end CompositionalNetwork.CLT
