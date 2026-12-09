import CompositionalNetwork.CLT.PhysicalResponseModel
import CompositionalNetwork.CLT.NativeFluctuationFamily
import CompositionalNetwork.ContinuumMoment
import CompositionalNetwork.ContinuumDepthQuantitative

/-! The C.7/C.9 finite fluctuation family and the C.10/C.11 linear-response
representation use the identical original auxiliary characteristics. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]

theorem nativeFluctuationFamily_aux_eq_physicalModel
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)
    (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) :
    N.aux t s a = m.G t s a := by
  obtain ⟨D,hD,hv⟩ := h.depthVelocity_Lipschitz hρ K hReg
  have H := norm_characteristic_sub_le hD hv s s (N.aux_ode s a)
    (m.characteristic_deriv s a) t t.property
  rw [N.aux_init,m.characteristic_zero,sub_self,norm_zero,sub_self,abs_zero,add_zero,zero_mul] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))

end CompositionalNetwork.CLT
