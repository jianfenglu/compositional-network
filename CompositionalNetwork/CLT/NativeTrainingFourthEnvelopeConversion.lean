import CompositionalNetwork.CLT.NativeTrainingRemainderTail
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Converting the exact C.9 extended fourth moments to the squared data
norms actually charged by the C.12 Taylor rows. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal

theorem native_lpNorm_fourth_eq_lintegral
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {ν : Measure Ω}
    {f : Ω → E} (hf : MemLp f 4 ν) :
    ENNReal.ofReal (lpNorm f 4 ν ^ 4) = ∫⁻ a, ENNReal.ofReal (‖f a‖ ^ 4) ∂ν := by
  rw [ENNReal.ofReal_pow (lpNorm_nonneg (f := f) (p := 4) (μ := ν)),ofReal_lpNorm hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.rpow_natCast]

theorem native_sq_le_sqrt_fourthEnvelope {x : ℝ} {e : ℝ≥0∞}
    (hf : e < ⊤) (he : ENNReal.ofReal (x^4) ≤ e) :
    x^2 ≤ Real.sqrt e.toReal := by
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  norm_num
  exact (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp he

theorem nativeWidthVanishes_of_fourthEnvelopes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (E : ∀ n, Ω n → ℝ≥0∞) (hEm : ∀ n, Measurable (E n))
    (R : ∀ n, Ω n → ℝ) (d : ℕ → ℝ) {C B : ℝ}
    (hd : Tendsto (fun n => (d n)^2) atTop (nhds 0))
    (hB : ∀ n, (∫⁻ a, E n a ∂μ n) ≤ ENNReal.ofReal B)
    (hR : ∀ n, ∀ᵐ a ∂μ n, R n a ≤ C*d n*(1+Real.sqrt (E n a).toReal)) :
    nativeWidthVanishes μ R := by
  intro ε hε
  have h0 : Tendsto (fun n => 2*C^2*(d n)^2) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2*C^2)).mul hd
  have h1 : Tendsto (fun n => ENNReal.ofReal (2*C^2*(d n)^2)) atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
  have h2 : Tendsto (fun n => ENNReal.ofReal (2*C^2*(d n)^2)*(1+ENNReal.ofReal B))
      atTop (nhds 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const h1
      (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩))
  have he : ENNReal.ofReal (ε^2) ≠ 0 := by simp [hε.ne']
  have h3 : Tendsto (fun n =>
      ENNReal.ofReal (2*C^2*(d n)^2)*(1+ENNReal.ofReal B)/ENNReal.ofReal (ε^2))
      atTop (nhds 0) := by
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const h2 (Or.inr he)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun _ => zero_le _) (fun n =>
      nativeRemainder_tail_of_measurable_fourthEnvelope (E n) (hEm n) (R n) hε (hB n) (hR n))

end CompositionalNetwork.CLT

