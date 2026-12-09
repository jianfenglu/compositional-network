import CompositionalNetwork.CLT.NativeWeightedResponseCompact
import CompositionalNetwork.CLT.WeightedCompactSecantBudget

/-! Real same-model native C.10 time-mesh assembly. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal Topology

variable {X Z Θ H : Type*}
  [MeasurableSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {T : ℝ} {ρ : Measure (X × Z)} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem nativeWeightedRawReadout_compact_modulus
    (hT : 0 ≤ T) (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (R : ∀ L : ℕ+, Icc (0:ℝ) T → Fin L → Θ → PhysicalForcing T ρ →L[ℝ] H)
    {D : ℝ} (hD : 0 ≤ D)
    (hSec : ∀ (L : ℕ+) (t u : Icc (0:ℝ) T) (i : Fin L) (a : Θ) (w : PhysicalForcing T ρ),
      let S := (m.coeff.solve hT w).1
      let Q := m.responseRepresentative hT w
      ‖R L t i a w-R L u i a w‖ ≤ D*(‖S t-S u‖+‖Q t-Q u‖+
        dist t u*(‖S u‖+‖Q u‖)))
    (Q : Set (PhysicalForcing T ρ × ResponsePath T (BoundedContinuousFunction (Depth×Θ) Θ)))
    (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (L : ℕ+) (t u : Icc (0:ℝ) T) (i : Fin L) (a : Θ) (w : PhysicalForcing T ρ),
      ((m.coeff.solve hT w).1,m.responseRepresentative hT w) ∈ Q → dist t u < δ →
      ‖R L t i a w-R L u i a w‖ ≤ ε/8 := by
  obtain ⟨δ,hδ,hComp⟩ := compact_responseSecantBudget_uniform Q hQ hD (by positivity : 0 < ε/8)
  refine ⟨δ,hδ,?_⟩
  intro L t u i a w hw htu
  exact (hSec L t u i a w).trans (hComp _ hw t u htu)

end CompositionalNetwork.CLT
