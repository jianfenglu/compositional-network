import CompositionalNetwork.CLT.HilbertSecondMoment
import CompositionalNetwork.CLT.HilbertEvenPowerTaylor

/-! Even moment recursion against a genuinely fresh centered Hilbert increment. -/
namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ProbabilityTheory

private theorem add_pow_le_two_pow_mul_sum_power (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^n ≤ (2:ℝ)^n*(a^n+b^n) := by
  rcases le_total a b with h | h
  · calc
      (a+b)^n ≤ (2*b)^n := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity)
  · calc
      (a+b)^n ≤ (2*a)^n := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb _)) (by positivity)

variable {Ω H : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Exact independent-centered first-order cancellation and a bound
for the remaining increment. This applies at every step of a Hilbert
martingale formed by summing mutually independent bounded variables. -/
theorem integral_hilbert_evenPower_add_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → H}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y μ)
    {A b : ℝ}
    (hXA : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ A) (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ b)
    (hY₀ : (∫ ω, Y ω ∂μ) = 0) (k : ℕ) :
    let C := (4*((k:ℝ)+2)*((k:ℝ)+1)+2*((k:ℝ)+2))*(4:ℝ)^(k+1)
    (∫ ω, (‖X ω + Y ω‖^2)^(k+2) ∂μ) ≤
      (∫ ω, (‖X ω‖^2)^(k+2) ∂μ) +
        C*(b^2)*((∫ ω, (‖X ω‖^2)^(k+1) ∂μ)+(b^2)^(k+1)) := by
  dsimp only
  let C₀ := 4*((k:ℝ)+2)*((k:ℝ)+1)+2*((k:ℝ)+2)
  let C := C₀*(4:ℝ)^(k+1)
  let L (ω : Ω) := (‖X ω‖^2)^(k+2)
  let M (ω : Ω) := (‖X ω‖^2)^(k+1)
  let V (u : H) := ((‖u‖^2)^(k+1)) • u
  let Q (ω : Ω) := 2*((k:ℝ)+2)*⟪V (X ω), Y ω⟫_ℝ
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hVM : Measurable V := ((continuous_norm.pow 2).pow (k+1)).measurable.smul measurable_id
  have hU : Measurable (fun ω => V (X ω)) := hVM.comp hX
  have hBoundPow (w : Ω) (hw : ‖X w‖ ≤ A) (m : ℕ) : (‖X w‖^2)^m ≤ (A^2)^m :=
    pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hw 2) _
  have hXI (m : ℕ) : Integrable (fun ω => (‖X ω‖^2)^m) μ := by
    apply Integrable.of_bound ((hX.norm.pow_const 2).pow_const m).aestronglyMeasurable ((A^2)^m)
    filter_upwards [hXA] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
    exact hBoundPow ω hω m
  have hVI : Integrable (fun ω => V (X ω)) μ := by
    apply Integrable.of_bound hU.aestronglyMeasurable ((A^2)^(k+1)*A)
    filter_upwards [hXA] with ω hω
    rw [show ‖V (X ω)‖ = (‖X ω‖^2)^(k+1)*‖X ω‖ by
      dsimp only [V]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg ‖X ω‖) (k+1))]]
    exact mul_le_mul (hBoundPow ω hω _) hω (norm_nonneg _) (pow_nonneg (sq_nonneg _) _)
  have hYI := Integrable.of_bound hY.aestronglyMeasurable b hYb
  have hVY : IndepFun (fun ω => V (X ω)) Y μ := hi.comp hVM measurable_id
  have hQ₀ : (∫ ω, Q ω ∂μ) = 0 := by
    dsimp only [Q]
    rw [integral_const_mul, integral_hilbert_inner_eq_zero_of_indepFun hU hY hVY hVI hYI hY₀, mul_zero]
  have hQInt : Integrable Q μ := by
    have hNorm : Integrable (fun ω => ‖V (X ω)‖ * ‖Y ω‖) μ :=
      ((hVY.comp measurable_norm measurable_norm).integrable_mul hVI.norm hYI.norm)
    exact (hNorm.mono' (hU.aestronglyMeasurable.inner hY.aestronglyMeasurable)
      (Eventually.of_forall fun ω => norm_inner_le_norm _ _)).const_mul _
  have hL : Integrable L μ := hXI _
  have hM : Integrable M μ := hXI _
  have hRM : Integrable (fun ω => C*(b^2)*(M ω+(b^2)^(k+1))) μ :=
    (hM.add (integrable_const _)).const_mul _
  have hLQ : Integrable (fun ω => L ω + Q ω) μ := hL.add hQInt
  have hSum : Integrable (fun ω => (‖X ω+Y ω‖^2)^(k+2)) μ := by
    apply Integrable.of_bound ((((hX.add hY).norm).pow_const 2).pow_const (k+2)).aestronglyMeasurable
      (((A+b)^2)^(k+2))
    filter_upwards [hXA,hYb] with ω hxa hyb
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (add_le_add hxa hyb)) 2) _
  have hPt : ∀ᵐ ω ∂μ, (‖X ω + Y ω‖^2)^(k+2) ≤
      L ω+Q ω+C*(b^2)*(M ω+(b^2)^(k+1)) := by
    filter_upwards [hYb] with ω hω
    let s := ‖X ω‖
    let r := ‖Y ω‖
    have hPow : ((s+r)^2)^(k+1) ≤ (4:ℝ)^(k+1)*((s^2)^(k+1)+(b^2)^(k+1)) := by
      have h1 : (s+r)^2 ≤ 2*(s^2+r^2) := by nlinarith only [sq_nonneg (s-r)]
      have h2 := add_pow_le_two_pow_mul_sum_power (k+1) (sq_nonneg s) (sq_nonneg r)
      calc
        _ ≤ (2*(s^2+r^2))^(k+1) := pow_le_pow_left₀ (sq_nonneg _) h1 _
        _ = (2:ℝ)^(k+1)*(s^2+r^2)^(k+1) := mul_pow _ _ _
        _ ≤ (2:ℝ)^(k+1)*((2:ℝ)^(k+1)*((s^2)^(k+1)+(r^2)^(k+1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (4:ℝ)^(k+1)*((s^2)^(k+1)+(r^2)^(k+1)) := by
          rw [← mul_assoc, ← mul_pow]
          norm_num
        _ ≤ _ := by gcongr
    have hRR : C₀*r^2*((s+r)^2)^(k+1) ≤ C*(b^2)*(M ω+(b^2)^(k+1)) := by
      have hrB : r^2 ≤ b^2 := pow_le_pow_left₀ (norm_nonneg _) hω 2
      apply (mul_le_mul (mul_le_mul_of_nonneg_left hrB hC₀) hPow (pow_nonneg (sq_nonneg _) _) (by positivity)).trans_eq
      dsimp only [C, M, s]
      ring
    have H := hilbert_norm_evenPower_add_taylor_le k (X ω) (Y ω)
    apply H.trans
    have hq : Q ω = ((k:ℝ)+2)*((‖X ω‖^2)^(k+1))*(2*⟪X ω,Y ω⟫_ℝ) := by
      dsimp [Q,V]
      rw [real_inner_smul_left]
      ring
    rw [hq]
    exact add_le_add le_rfl hRR
  apply (integral_mono_ae hSum (hLQ.add hRM) hPt).trans_eq
  change (∫ ω, L ω+Q ω+C*(b^2)*(M ω+(b^2)^(k+1)) ∂μ) = _
  rw [integral_add hLQ hRM, integral_add hL hQInt, hQ₀, add_zero, integral_const_mul,
    integral_add hM (integrable_const ((b^2)^(k+1)))]
  simp only [integral_const,probReal_univ,one_smul,C,C₀,L,M]

end CompositionalNetwork
