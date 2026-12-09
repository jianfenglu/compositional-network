import CompositionalNetwork.CLT.NativeGridIntegrability
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The finite C.7 trajectories can be lifted to the actual Hilbert data
laws, not just normed via an extended integral. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Each true finite grid trajectory is in every data Lp, in particular
the physical L² classes used in C.12 and their genuine C.9 L⁴ norms. -/
theorem nativeGridFluctuation_memLp_of_compact
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (t : Icc (0 : ℝ) T) (L : ℕ+) (θ : Fin L → Θ)
    (hφ : ∀ a, Differentiable ℝ (fun z => φ z a)) (i : Fin (L.val+1)) (r : ℝ≥0∞) :
    MemLp (forwardGridFluctuation L V φ θ (z t) i) r (ρ.map Prod.fst) ∧
      MemLp (fun xy : X × Z => adjointGridFluctuation L V φ hφ θ (p t) i xy.1 xy.2) r ρ := by
  obtain ⟨_,_,hG,hH⟩ := actualGridDataContinuous h hReg t t.property L θ hφ i
  obtain ⟨B₁,hB₁⟩ := ((hρ.image continuous_fst).image hG).isBounded.exists_norm_le
  obtain ⟨B₂,hB₂⟩ := (hρ.image hH).isBounded.exists_norm_le
  letI : IsProbabilityMeasure (ρ.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  refine ⟨MemLp.of_bound hG.aestronglyMeasurable B₁ ?_, MemLp.of_bound hH.aestronglyMeasurable B₂ ?_⟩
  · apply (ae_map_iff measurable_fst.aemeasurable
      (isClosed_le hG.norm continuous_const).measurableSet).2
    filter_upwards [ρ.support_mem_ae] with xy hxy
    exact hB₁ _ ⟨xy.1,⟨xy,hxy,rfl⟩,rfl⟩
  · filter_upwards [ρ.support_mem_ae] with xy hxy
    exact hB₂ _ ⟨xy,hxy,rfl⟩

end CompositionalNetwork.CLT
