import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Joint weak convergence for independent copies with probability spaces
allowed to depend on width. -/
namespace CompositionalNetwork
open Filter MeasureTheory
open scoped Topology

variable {E F G : Type*}
  [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [PseudoMetricSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

/-- If the joint law at each width is the product of its marginal laws,
their continuous joint readout passes to the product of the limits. -/
theorem independentReadout_weak_convergence
    {X : ℕ → ProbabilityMeasure E} {Y : ℕ → ProbabilityMeasure F}
    {x : ProbabilityMeasure E} {y : ProbabilityMeasure F}
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    {g : E × F → G} (hg : Continuous g) :
    Tendsto (fun n => ((X n).prod (Y n)).map hg.measurable.aemeasurable) atTop
      (𝓝 ((x.prod y).map hg.measurable.aemeasurable)) := by
  have hprod : Tendsto (fun n => (X n).prod (Y n)) atTop (𝓝 (x.prod y)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (x,y)).comp (hX.prodMk_nhds hY)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hg

end CompositionalNetwork

