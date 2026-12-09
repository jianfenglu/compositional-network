module

public import CompositionalNetwork.CLT.DataKernel

/-! Strong measurability of the original L² data operator, as an operator-valued field. -/

public section
namespace CompositionalNetwork.CLT

open MeasureTheory
open scoped ENNReal

theorem continuous_l2DataOperator_aestronglyMeasurable
    {A Ω E F : Type*} [MeasurableSpace A] [TopologicalSpace A] [BorelSpace A]
    [SecondCountableTopology A] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Measure Ω} {ν : Measure A} {K : A → E →L[ℝ] Lp F 2 ρ}
    (h : Continuous K) : AEStronglyMeasurable K ν :=
  h.aestronglyMeasurable

end CompositionalNetwork.CLT
