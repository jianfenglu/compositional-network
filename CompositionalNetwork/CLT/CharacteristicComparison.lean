import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Complex.Trigonometric

/-!
Scalar characteristic factors for the independent rows in Appendix C.2.
All products are kept in the closed unit disk, so no logarithm or choice
of a complex branch is needed.
-/

namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ProbabilityTheory

/-- Replace scalar factors one at a time, retaining the unit-disk bounds
of both the actual characteristic factors and their Gaussian comparators. -/
theorem norm_prod_sub_prod_le_sum_norm_sub
    {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have haS (j : ι) (hj : j ∈ s) := ha j (mem_insert_of_mem hj)
    have hbS (j : ι) (hj : j ∈ s) := hb j (mem_insert_of_mem hj)
    have hbi := hb i (mem_insert_self i s)
    let A := ∏ j ∈ s, a j
    let B := ∏ j ∈ s, b j
    have hA : ‖A‖ ≤ 1 := by
      simp only [A, norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) haS
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    change ‖a i * A - b i * B‖ ≤ ‖a i - b i‖ + _
    rw [show a i * A - b i * B = (a i - b i) * A + b i * (A - B) by ring]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hA)
        ((mul_le_of_le_one_left (norm_nonneg _) hbi).trans (ih haS hbS)))

/-- Characteristic function of a real random variable at a real scalar,
written as the Bochner integral used in the factor comparison. -/
noncomputable def scalarCharacteristic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (c : ℝ) : ℂ :=
  ∫ ω, Complex.exp ((c : ℂ) * (X ω : ℂ) * Complex.I) ∂μ

theorem norm_scalarCharacteristic_le_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (c : ℝ) : ‖scalarCharacteristic μ X c‖ ≤ 1 := by
  simpa [scalarCharacteristic] using (norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => Complex.exp ((c : ℂ) * (X ω : ℂ) * Complex.I)) (C := 1)
    (Eventually.of_forall fun ω => by simp [Complex.norm_exp, Complex.mul_re]))

theorem scalarCharacteristic_sum_of_iIndepFun
    {Ω Θ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype ι]
    {μ : Measure Ω} (θ : ι → Ω → Θ) (hθ : ∀ i, Measurable (θ i))
    (hInd : iIndepFun θ μ) (f : ι → Θ → ℝ) (hf : ∀ i, Measurable (f i)) (c : ℝ) :
    scalarCharacteristic μ (fun ω => ∑ i, f i (θ i ω)) c =
      ∏ i, scalarCharacteristic μ (fun ω => f i (θ i ω)) c := by
  let d (i : ι) (a : Θ) := Complex.exp ((c : ℂ) * (f i a : ℂ) * Complex.I)
  have hMeas (i : ι) : Measurable (d i) :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hf i))).mul measurable_const)
  unfold scalarCharacteristic
  simp only [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  exact hInd.integral_fun_prod_comp (fun i => (hθ i).aemeasurable)
    (fun i => (hMeas i).aestronglyMeasurable)

/-- Once scalar factor estimates are available, they sum with no
amplification. This statement allows different variances per layer. -/
theorem norm_scalarCharacteristic_sum_sub_gaussian_le
    {Ω Θ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [Fintype ι]
    {μ : Measure Ω} (θ : ι → Ω → Θ) (hθ : ∀ i, Measurable (θ i))
    (hInd : iIndepFun θ μ) (f : ι → Θ → ℝ) (hf : ∀ i, Measurable (f i))
    (c : ℝ) (v e : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hError : ∀ i, ‖scalarCharacteristic μ (fun ω => f i (θ i ω)) c -
      Complex.exp ((-(c ^ 2 * v i / 2) : ℝ) : ℂ)‖ ≤ e i) :
    ‖scalarCharacteristic μ (fun ω => ∑ i, f i (θ i ω)) c -
      Complex.exp ((-(c ^ 2 * (∑ i, v i) / 2) : ℝ) : ℂ)‖ ≤ ∑ i, e i := by
  rw [scalarCharacteristic_sum_of_iIndepFun θ hθ hInd f hf]
  have hG : Complex.exp ((-(c ^ 2 * (∑ i, v i) / 2) : ℝ) : ℂ) =
      ∏ i, Complex.exp ((-(c ^ 2 * v i / 2) : ℝ) : ℂ) := by
    rw [← Complex.exp_sum, ← Complex.ofReal_sum]
    congr 2
    simp [Finset.mul_sum, Finset.sum_div]
  rw [hG]
  letI : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  refine (norm_prod_sub_prod_le_sum_norm_sub Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)).trans ?_
  · exact norm_scalarCharacteristic_le_one μ _ c
  · rw [Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg (sq_nonneg c) (hv i)])
  · exact Finset.sum_le_sum (fun i _ => hError i)

end CompositionalNetwork
