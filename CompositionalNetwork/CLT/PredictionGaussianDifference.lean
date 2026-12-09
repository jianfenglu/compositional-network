import CompositionalNetwork.CLT.IndependentReadout
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! A characteristic-function receiver for the independent prediction
limit, including degenerate centered Gaussian readouts. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- All continuous linear readouts have their centered Gaussian
characteristic with a quadratic variance under scalar dilations. -/
def CenteredGaussianDualCharacteristic (ν : Measure E) : Prop :=
  ∃ v : StrongDual ℝ E → ℝ, (∀ l, 0 ≤ v l) ∧
    (∀ l (c : ℝ), v (c • l) = c^2 * v l) ∧
    ∀ l, charFunDual ν l = Complex.exp ((-v l / 2 : ℝ) : ℂ)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem comp_difference_inl (l : StrongDual ℝ E) :
    (l.comp (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)).comp
      (ContinuousLinearMap.inl ℝ E E) = l := by
  ext x
  simp

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem comp_difference_inr (l : StrongDual ℝ E) :
    (l.comp (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)).comp
      (ContinuousLinearMap.inr ℝ E E) = - l := by
  ext x
  simp

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem dual_comp_scalar (l : StrongDual ℝ E) (a : ℝ) :
    l.comp (a • ContinuousLinearMap.id ℝ E) = a • l := by
  ext x
  simp

/-- Difference of independent copies of a centered Gaussian path
law is the actual square-root-two dilation of the same law. -/
theorem centeredGaussianDual_independentDifference_eq_sqrtTwo
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : CenteredGaussianDualCharacteristic ν) :
    (ν.prod ν).map (fun xy : E × E => xy.1 - xy.2) =
      ν.map (fun x => Real.sqrt 2 • x) := by
  rcases hν with ⟨v,_,hv,hChar⟩
  let D := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  let S := Real.sqrt 2 • ContinuousLinearMap.id ℝ E
  change (ν.prod ν).map (D : E × E → E) = ν.map (S : E → E)
  haveI : IsProbabilityMeasure ((ν.prod ν).map D) :=
    Measure.isProbabilityMeasure_map D.continuous.measurable.aemeasurable
  haveI : IsProbabilityMeasure (ν.map S) :=
    Measure.isProbabilityMeasure_map S.continuous.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  funext l
  rw [charFunDual_map,charFunDual_map,charFunDual_prod]
  dsimp only [D,S]
  rw [comp_difference_inl,comp_difference_inr,dual_comp_scalar,hChar,hChar,hChar]
  have hneg : -l = (-1:ℝ) • l := (neg_one_smul ℝ l).symm
  rw [hneg,hv,hv,Real.sq_sqrt (by norm_num), ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A centered Gaussian law is invariant under full sign reversal. -/
theorem centeredGaussianDual_map_neg
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : CenteredGaussianDualCharacteristic ν) :
    ν.map (fun x : E => -x) = ν := by
  rcases hν with ⟨v,_,hv,hChar⟩
  let D := (-1:ℝ) • ContinuousLinearMap.id ℝ E
  have hD : (D : E → E) = fun x : E => -x := by funext x; simp [D]
  rw [← hD]
  haveI : IsProbabilityMeasure (ν.map D) :=
    Measure.isProbabilityMeasure_map D.continuous.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  funext l
  rw [charFunDual_map]
  dsimp only [D]
  rw [dual_comp_scalar,hChar,hChar,hv]
  norm_num

/-- Characteristic-function diagonalization under independent product
and weak convergence, in the original Banach space (e.g. path space). -/
theorem independent_prediction_difference_weak
    (Q : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hQ : Tendsto Q atTop (𝓝 ν)) (hν : CenteredGaussianDualCharacteristic (ν : Measure E)) :
    let hm := (continuous_fst.sub continuous_snd :
      Continuous (fun xy : E × E => xy.1 - xy.2)).measurable
    let hs := (continuous_const.smul continuous_id :
      Continuous (fun x : E => Real.sqrt 2 • x)).measurable
    Tendsto (fun n => ((Q n).prod (Q n)).map hm.aemeasurable) atTop (𝓝 (ν.map hs.aemeasurable)) := by
  dsimp only
  have h := independentReadout_weak_convergence hQ hQ
    (continuous_fst.sub continuous_snd : Continuous (fun xy : E × E => xy.1 - xy.2))
  convert h using 1
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    centeredGaussianDual_independentDifference_eq_sqrtTwo (ν : Measure E) hν]

omit [CompleteSpace E] in
/-- At a fixed time, true sign symmetry yields zero Bochner mean. -/
theorem prediction_bochnerMean_eq_zero_of_neg
    (ν : Measure E) (hNeg : ν.map (fun x : E => -x) = ν) :
    ∫ x, x ∂ν = 0 := by
  have hh : (∫ x : E, x ∂ν) = -(∫ x : E, x ∂ν) := by
    calc
      _ = ∫ x : E, x ∂ν.map (fun x : E => -x) := by rw [hNeg]
      _ = ∫ x : E, -x ∂ν := by
        apply integral_map continuous_neg.measurable.aemeasurable
        exact continuous_id.aestronglyMeasurable
      _ = _ := integral_neg _
  have : (2:ℝ) • (∫ x : E, x ∂ν) = 0 := by
    rw [two_smul]
    nth_rw 1 [hh]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- A continuous linear image preserves the exact centered characteristic,
including point evaluation of the limiting prediction path. -/
theorem CenteredGaussianDualCharacteristic.map
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {ν : Measure E} (hν : CenteredGaussianDualCharacteristic ν) (A : E →L[ℝ] F) :
    CenteredGaussianDualCharacteristic (ν.map A) := by
  rcases hν with ⟨v,hv0,hv,hChar⟩
  refine ⟨fun l => v (l.comp A),fun l => hv0 _,?_,?_⟩
  · intro l c
    change v ((c • l).comp A) = c^2 * v (l.comp A)
    rw [ContinuousLinearMap.smul_comp,hv]
  · intro l
    rw [charFunDual_map, hChar]

end CompositionalNetwork.CLT
