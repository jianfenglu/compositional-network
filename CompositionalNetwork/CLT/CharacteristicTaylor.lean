import CompositionalNetwork.CLT.CharacteristicComparison

/-! Quadratic Taylor factor bound for the bounded readouts in C.2. -/

namespace CompositionalNetwork
open MeasureTheory Finset Filter

private theorem norm_imaginaryChar_sub_quadratic (c x : ℝ) (h : |c| * |x| ≤ 1) :
    ‖Complex.exp ((c : ℂ) * (x : ℂ) * Complex.I) -
      ((1 + ((c : ℂ) * Complex.I) * (x : ℂ)) - (c : ℂ)^2 / 2 * ((x ^ 2 : ℝ) : ℂ))‖ ≤
      Real.exp 1 * (|c| * |x|) ^ 3 := by
  let z : ℂ := (c : ℂ) * (x : ℂ) * Complex.I
  have hz : ‖z‖ = |c| * |x| := by simp [z, Real.norm_eq_abs]
  have hQ : (∑ m ∈ Finset.range 3, z ^ m / m.factorial) =
      (1 + ((c : ℂ) * Complex.I) * (x : ℂ)) - (c : ℂ)^2 / 2 * ((x ^ 2 : ℝ) : ℂ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
    dsimp only [z]
    rw [mul_pow, mul_pow, Complex.I_sq]
    ring
  change ‖Complex.exp z - _‖ ≤ _
  rw [← hQ]
  apply (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans
  rw [hz]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)).trans_eq
    (mul_comm _ _)

/-- A single bounded centered factor compares to its *own* Gaussian variance.
For the readouts of a finite array take (c=u/sqrt L). The two displayed
errors are of order (L^{-3/2}) and (L^{-2}) per factor. -/
theorem norm_scalarCharacteristic_sub_gaussian_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (hCenter : (∫ ω, X ω ∂μ) = 0)
    (c B : ℝ) (hB : 0 ≤ B) (hBound : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hc : |c| * B ≤ 1) :
    ‖scalarCharacteristic μ X c -
      Complex.exp ((-(c ^ 2 * (∫ ω, X ω ^ 2 ∂μ) / 2) : ℝ) : ℂ)‖ ≤
      Real.exp 1 * (|c| * B) ^ 3 + (c ^ 2 * B ^ 2 / 2) ^ 2 := by
  let A : ℂ := (c : ℂ) * Complex.I
  let D : ℂ := -(c : ℂ)^2 / 2
  let Q (ω : Ω) : ℂ := (1 + A * (X ω : ℂ)) + D * ((X ω ^ 2 : ℝ) : ℂ)
  let v : ℝ := ∫ ω, X ω ^ 2 ∂μ
  let d : ℝ := -(c ^ 2 * v / 2)
  let f (ω : Ω) : ℂ := Complex.exp ((c : ℂ) * (X ω : ℂ) * Complex.I)
  have hcu : Measurable (fun ω => (X ω : ℂ)) := Complex.continuous_ofReal.measurable.comp hX
  have hcs : Measurable (fun ω => ((X ω ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hX.pow_const 2)
  have hBsq : ∀ᵐ ω ∂μ, X ω ^ 2 ≤ B ^ 2 := by
    filter_upwards [hBound] with ω hω
    rw [← sq_abs (X ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hVI : Integrable (fun ω => X ω ^ 2) μ :=
    Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable (B ^ 2)
      (hBsq.mono fun ω hω => by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (X ω))] using hω)
  have hv₀ : 0 ≤ v := integral_nonneg fun ω => sq_nonneg (X ω)
  have hvB : v ≤ B ^ 2 := by
    simpa [v] using integral_mono_ae hVI (integrable_const (B ^ 2)) hBsq
  have hAI : Integrable (fun ω => A * (X ω : ℂ)) μ := by
    apply Integrable.const_mul _ _
    apply Integrable.of_bound hcu.aestronglyMeasurable B
    simpa using hBound
  have hDI : Integrable (fun ω => D * ((X ω ^ 2 : ℝ) : ℂ)) μ := by
    apply Integrable.const_mul _ _
    apply Integrable.of_bound hcs.aestronglyMeasurable (B ^ 2)
    exact hBsq.mono fun ω hω => by
      simpa [abs_of_nonneg (sq_nonneg (X ω))] using hω
  have hQI : Integrable Q μ := ((integrable_const (1 : ℂ)).add hAI).add hDI
  have hMeas : Measurable f := Complex.continuous_exp.measurable.comp
    ((measurable_const.mul hcu).mul measurable_const)
  have hfI : Integrable f μ := Integrable.of_bound hMeas.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by simp [f, Complex.norm_exp, Complex.mul_re])
  have hIntQ : (∫ ω, Q ω ∂μ) = 1 + (d : ℂ) := by
    have hOne : Integrable (fun _ : Ω => (1 : ℂ)) μ := integrable_const _
    have hS : Integrable (fun ω => (1 : ℂ) + A * (X ω : ℂ)) μ := hOne.add hAI
    change (∫ ω, (1 + A * (X ω : ℂ)) + D * ((X ω ^ 2 : ℝ) : ℂ) ∂μ) = _
    have h₁ : (∫ a, (X a : ℂ) ∂μ) = Complex.ofReal (∫ a, X a ∂μ) :=
      integral_ofReal (𝕜 := ℂ) (f := X) (μ := μ)
    have h₂ : (∫ a, ((X a ^ 2 : ℝ) : ℂ) ∂μ) = (v : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (f := fun a => X a ^ 2) (μ := μ)
    rw [integral_add hS hDI, integral_add hOne hAI,
      integral_const_mul, integral_const_mul, h₁, h₂, hCenter]
    simp only [integral_const, probReal_univ, one_smul, Complex.ofReal_zero, mul_zero, add_zero,
      d, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    change 1 + (-(c : ℂ)^2 / 2) * (v : ℂ) = _
    ring
  have hACT : ‖scalarCharacteristic μ X c - (1 + (d : ℂ))‖ ≤ Real.exp 1 * (|c| * B) ^ 3 := by
    rw [← hIntQ]
    change ‖(∫ ω, f ω ∂μ) - (∫ ω, Q ω ∂μ)‖ ≤ _
    rw [← integral_sub hfI hQI]
    have hPoint : ∀ᵐ ω ∂μ, ‖f ω - Q ω‖ ≤ Real.exp 1 * (|c| * B) ^ 3 := by
      filter_upwards [hBound] with ω hω
      have hu := mul_le_mul_of_nonneg_left hω (abs_nonneg c)
      have H := norm_imaginaryChar_sub_quadratic c (X ω) (hu.trans hc)
      have H' : ‖f ω - Q ω‖ ≤ Real.exp 1 * (|c| * |X ω|) ^ 3 := by
        simpa only [f, Q, A, D, neg_div, neg_mul, sub_eq_add_neg] using H
      apply H'.trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 3) (Real.exp_nonneg _)
    simpa using norm_integral_le_of_norm_le_const (μ := μ) hPoint
  have hd : ‖(d : ℂ)‖ ≤ c ^ 2 * B ^ 2 / 2 := by
    change ‖((-(c ^ 2 * v / 2) : ℝ) : ℂ)‖ ≤ _
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (show 0 ≤ c ^ 2 * v / 2 by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvB (sq_nonneg c)) (by norm_num)
  have hd₁ : ‖(d : ℂ)‖ ≤ 1 := by
    apply hd.trans
    have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg c) hB) hc 2
    rw [mul_pow, sq_abs, one_pow] at hsq
    linarith
  have hG : ‖(1 + (d : ℂ)) - Complex.exp (d : ℂ)‖ ≤ (c ^ 2 * B ^ 2 / 2) ^ 2 := by
    rw [norm_sub_rev, ← sub_sub]
    exact (Complex.norm_exp_sub_one_sub_id_le hd₁).trans
      (pow_le_pow_left₀ (norm_nonneg _) hd 2)
  change ‖scalarCharacteristic μ X c - Complex.exp (d : ℂ)‖ ≤ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1 + (d : ℂ)) _).trans (add_le_add hACT hG)


/-- Quantitative scalar normal comparison for a whole normalized,
independent row of the triangular array, without assuming equal component
laws or a limit for the variance. The actual variance is retained. -/
theorem norm_scalarCharacteristic_normalized_row_sub_gaussian_le
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {μ : Measure Ω} (L : ℕ+) (θ : Fin L → Ω → Θ) (hθ : ∀ i, Measurable (θ i))
    (hInd : ProbabilityTheory.iIndepFun θ μ) (f : Fin L → Θ → ℝ) (hf : ∀ i, Measurable (f i))
    (hCenter : ∀ i, (∫ ω, f i (θ i ω) ∂μ) = 0)
    (u B : ℝ) (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ ω ∂μ, |f i (θ i ω)| ≤ B)
    (hu : |u / Real.sqrt (L.val : ℝ)| * B ≤ 1) :
    let c := u / Real.sqrt (L.val : ℝ)
    ‖scalarCharacteristic μ (fun ω => ∑ i, f i (θ i ω)) c -
      Complex.exp ((-(c ^ 2 * (∑ i, ∫ ω, (f i (θ i ω)) ^ 2 ∂μ) / 2) : ℝ) : ℂ)‖ ≤
      (L.val : ℝ) * (Real.exp 1 * (|c| * B)^3 + (c^2 * B^2 / 2)^2) := by
  dsimp only
  letI : IsProbabilityMeasure μ := hInd.isProbabilityMeasure
  let c := u / Real.sqrt (L.val : ℝ)
  let v (i : Fin L) := ∫ ω, (f i (θ i ω)) ^ 2 ∂μ
  let e := Real.exp 1 * (|c| * B)^3 + (c^2 * B^2 / 2)^2
  have hCompare := norm_scalarCharacteristic_sum_sub_gaussian_le θ hθ hInd f hf c v (fun _ => e)
    (fun i => integral_nonneg (fun ω => sq_nonneg (f i (θ i ω)))) (fun i =>
      norm_scalarCharacteristic_sub_gaussian_le ((hf i).comp (hθ i)) (hCenter i)
        c B hB (hBound i) hu)
  simpa [v, c, e, mul_add] using hCompare

end CompositionalNetwork
