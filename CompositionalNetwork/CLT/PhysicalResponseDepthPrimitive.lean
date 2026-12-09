import CompositionalNetwork.CLT.Proposition43
import CompositionalNetwork.CLT.BoundedResponseDepthWindow
import CompositionalNetwork.CLT.DataOperatorMeasurability

/-! The actual physical C/D primitives in the solved state equations (47).
This switches the Hilbert parameter class to its proven canonical bounded
representative and charges a difference by the length of the depth window. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter Set
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
  {φ : Z → Θ → Z} {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
/-- Literal (249)/(250) parameter-coefficient terms, prior to adding the state
and source increments. (R) bounds the same response representative at the
fixed time, not a replacing independently sampled label. -/
theorem PhysicalResponseModel.boundedParameter_primitive_depthDifference
    (w : PhysicalResponseModel.PhysicalForcing T ρ) (t : Icc (0 : ℝ) T) (r s : Depth) (hrs : r ≤ s)
    (BC BD R : ℝ) (hBC : 0 ≤ BC) (hBD : 0 ≤ BD)
    (hC : ∀ q, ‖m.forward_parameter_matrix t q‖ ≤ BC)
    (hD : ∀ q, ‖m.adjoint_parameter_matrix t q‖ ≤ BD)
    (hCm : Continuous (m.forward_parameter_matrix t))
    (hDm : Continuous (m.adjoint_parameter_matrix t))
    (hR : ∀ q, ‖m.responseRepresentative hT w t q‖ ≤ R) :
    (‖m.coeff.C t ((m.coeff.solve hT w).2 t) s -
        m.coeff.C t ((m.coeff.solve hT w).2 t) r‖ ≤ BC*R*((s : ℝ)-r)) ∧
    (‖m.coeff.D t ((m.coeff.solve hT w).2 t) s -
        m.coeff.D t ((m.coeff.solve hT w).2 t) r‖ ≤ BD*R*((s : ℝ)-r)) := by
  let u := (m.coeff.solve hT w).2 t
  have hu := m.responseRepresentative_ae_class hT w t
  have huB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖u x‖ ≤ R := by
    filter_upwards [hu] with x hx
    exact hx ▸ hR x
  let C := m.forward_parameter_matrix t
  let D := m.adjoint_parameter_matrix t
  have hCa : AEStronglyMeasurable C (initialDepthLabelLaw μ₀) :=
    continuous_l2DataOperator_aestronglyMeasurable (ρ := ρ.map Prod.fst) hCm
  have hDa : AEStronglyMeasurable D (initialDepthLabelLaw μ₀) :=
    continuous_l2DataOperator_aestronglyMeasurable (ρ := ρ) hDm
  have hCb : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖C x‖ ≤ BC := ae_of_all _ hC
  have hDb : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖D x‖ ≤ BD := ae_of_all _ hD
  let Cint := initialPrefixKernel μ₀ C hCa hBC hCb
  let Dint := initialSuffixKernel μ₀ D hDa hBD hDb
  have hc (q : Depth) : m.coeff.C t u q = Cint u q :=
    (m.forward_parameter_integral t u q).trans (initialPrefixKernel_apply μ₀ C hCa hBC hCb u q).symm
  have hd (q : Depth) : m.coeff.D t u q = Dint u q :=
    (m.adjoint_parameter_integral t u q).trans (initialSuffixKernel_apply μ₀ D hDa hBD hDb u q).symm
  exact ⟨by rw [hc s,hc r]; exact
      (bounded_initialDepthKernels_depthDifference μ₀ C hCa hBC hCb u huB r s hrs).1,
    by rw [hd s,hd r]; exact
      (bounded_initialDepthKernels_depthDifference μ₀ D hDa hBD hDb u huB r s hrs).2⟩

end CompositionalNetwork.CLT
