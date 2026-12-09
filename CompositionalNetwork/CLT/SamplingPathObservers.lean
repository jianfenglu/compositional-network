import CompositionalNetwork.CLT.NativeSamplingPath
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Bounded continuous characteristic tests of finite path readouts. -/
namespace CompositionalNetwork
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Scalar joint test of one point in the forcing rectangle and any
Hilbert direction. -/
noncomputable def samplingEvalTest (x : SamplingSquare) (z : H) :
    C(SamplingSquare,H) →L[ℝ] ℝ :=
  (innerSL ℝ z).comp (ContinuousMap.evalCLM ℝ x)

theorem samplingEvalTest_apply (x : SamplingSquare) (z : H) (f : C(SamplingSquare,H)) :
    samplingEvalTest x z f = ⟪f x,z⟫_ℝ :=
  real_inner_comm (f x) z

/-- The finite linear readouts that determine a native path law. -/
structure SamplingReadout (H : Type*) where
  count : ℕ
  point : Fin count → SamplingSquare
  direction : Fin count → H
  frequency : ℝ

/-- An exponentiated readout is bounded by one, even on unbounded paths. -/
noncomputable def samplingReadoutTest (j : SamplingReadout H) :
    BoundedContinuousFunction C(SamplingSquare,H) ℂ := by
  let R := ∑ i : Fin j.count, samplingEvalTest (j.point i) (j.direction i)
  let g (f : C(SamplingSquare,H)) := Complex.exp ((j.frequency:ℂ)*(R f:ℂ)*Complex.I)
  have hg : Continuous g :=
    Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp R.continuous)).mul continuous_const)
  have hnorm (f : C(SamplingSquare,H)) : ‖g f‖ = 1 := by
    simp [g,Complex.norm_exp,Complex.mul_re]
  exact BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ 2
    (fun f u => by
      change dist (g f) (g u) ≤ 2
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans_eq (by rw [hnorm,hnorm]; norm_num))

theorem samplingReadoutTest_apply (j : SamplingReadout H) (f : C(SamplingSquare,H)) :
    samplingReadoutTest j f = Complex.exp ((j.frequency:ℂ)*
      ((∑ i, ⟪f (j.point i),j.direction i⟫_ℝ : ℝ):ℂ)*Complex.I) := by
  change Complex.exp ((j.frequency:ℂ) *
    (((∑ i, samplingEvalTest (j.point i) (j.direction i)) f : ℝ):ℂ)*Complex.I) = _
  simp only [ContinuousLinearMap.sum_apply,samplingEvalTest_apply]

/-- Weak continuity of the integral of one complex bounded continuous
function, using its two real components. -/
theorem continuous_integral_complex_boundedContinuousFunction
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : BoundedContinuousFunction X ℂ) :
    Continuous (fun P : ProbabilityMeasure X => ∫ x, f x ∂(P : Measure X)) := by
  let r := f.comp Complex.reCLM Complex.reCLM.lipschitz
  let i := f.comp Complex.imCLM Complex.imCLM.lipschitz
  have hr := ProbabilityMeasure.continuous_integral_boundedContinuousFunction r
  have hi := ProbabilityMeasure.continuous_integral_boundedContinuousFunction i
  have hEq (P : ProbabilityMeasure X) :
      (∫ x, f x ∂(P : Measure X)) =
        (∫ x, r x ∂(P : Measure X) : ℝ) + (∫ x, i x ∂(P : Measure X) : ℝ)*Complex.I := by
    rw [show (∫ x, r x ∂(P : Measure X)) = Complex.re (∫ x, f x ∂(P : Measure X))
      from Complex.reCLM.integral_comp_comm (f.integrable _)]
    rw [show (∫ x, i x ∂(P : Measure X)) = Complex.im (∫ x, f x ∂(P : Measure X))
      from Complex.imCLM.integral_comp_comm (f.integrable _)]
    exact (Complex.re_add_im _).symm
  simp_rw [hEq]
  exact (Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul continuous_const)

end CompositionalNetwork
