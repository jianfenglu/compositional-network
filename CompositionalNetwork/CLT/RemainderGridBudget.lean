module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Group.Basic

/-! (287): the accumulated cubic forward/adjoint errors and the normalized
quadratic parameter error obey the same L^{-1/2} clock. -/

public section
namespace CompositionalNetwork.CLT

open MeasureTheory
open scoped ENNReal BigOperators

/-- The physical fluctuation scale, common to all three finite equations. -/
noncomputable def finiteFluctuationScale (L : ℕ) : ℝ := (Real.sqrt L)⁻¹

theorem finiteFluctuationScale_pos {L : ℕ} (hL : 0 < L) : 0 < finiteFluctuationScale L :=
  inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hL))

theorem finiteFluctuationScale_sq {L : ℕ} (hL : 0 < L) :
    (L : ℝ) * finiteFluctuationScale L ^ 2 = 1 := by
  unfold finiteFluctuationScale
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  rw [inv_pow, Real.sq_sqrt hl.le, mul_inv_cancel₀ hl.ne']

/-- Any prefix or suffix costs at most L times its cubic row budget. -/
theorem norm_layerRemainder_sum_le {L : ℕ} (hL : 0 < L)
    {E : Type*} [NormedAddCommGroup E] (R : Fin L → E) (s : Finset (Fin L))
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, ‖R j‖ ≤ finiteFluctuationScale L ^ 3 * B) :
    ‖∑ j ∈ s, R j‖ ≤ finiteFluctuationScale L * B := by
  let δ := finiteFluctuationScale L
  have hd := finiteFluctuationScale_pos hL
  change ‖∑ j ∈ s, R j‖ ≤ δ * B
  calc
    _ ≤ ∑ j ∈ s, ‖R j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ s, δ ^ 3 * B := Finset.sum_le_sum (fun j _ => h j)
    _ = (s.card : ℝ) * (δ ^ 3 * B) := by simp
    _ ≤ (L : ℝ) * (δ ^ 3 * B) :=
      mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin L)) (by positivity)
    _ = ((L : ℝ) * δ ^ 2) * (δ * B) := by ring
    _ = _ := by rw [finiteFluctuationScale_sq hL, one_mul]

/-- The manuscript's normalized parameter RMS contributes no factor of L. -/
theorem layerRemainder_rms_le {L : ℕ} (hL : 0 < L)
    {E : Type*} [NormedAddCommGroup E] (R : Fin L → E)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, ‖R j‖ ≤ finiteFluctuationScale L * B) :
    Real.sqrt ((∑ j : Fin L, ‖R j‖ ^ 2) / L) ≤ finiteFluctuationScale L * B := by
  let δ := finiteFluctuationScale L
  have hd := finiteFluctuationScale_pos hL
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hE : 0 ≤ δ * B := mul_nonneg hd.le hB
  apply (Real.sqrt_le_left hE).2
  apply (div_le_iff₀ hl).2
  have hs : (∑ j : Fin L, ‖R j‖ ^ 2) ≤ ∑ _j : Fin L, (δ * B) ^ 2 :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  simpa [mul_comm] using hs

/-- A genuine probability bound from the fourth-moment budget in (286).
It applies without bounding the random maximum almost surely. -/
theorem remainder_tail_from_fourthMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R M : Ω → ℝ} (hM : AEMeasurable M μ) {B : ℝ≥0∞}
    (hmom : ∫⁻ x, ENNReal.ofReal (M x ^ 4) ∂μ ≤ B)
    {C δ ε : ℝ} (hε : 0 < ε)
    (hR : ∀ x, R x ≤ C * δ * (1 + M x ^ 2)) :
    μ {x | ε ≤ R x} ≤ (ENNReal.ofReal (2 * C ^ 2 * δ ^ 2) * (1 + B)) / ENNReal.ofReal (ε ^ 2) := by
  let b : ℝ≥0∞ := ENNReal.ofReal (2 * C ^ 2 * δ ^ 2)
  let m (x : Ω) : ℝ≥0∞ := ENNReal.ofReal (M x ^ 4)
  let f (x : Ω) := b * (1 + m x)
  have hm : AEMeasurable m μ :=
    ((ENNReal.continuous_ofReal).comp (continuous_pow 4)).measurable.comp_aemeasurable hM
  have h1 : AEMeasurable (fun x => 1 + m x) μ := aemeasurable_const.add hm
  have hf : AEMeasurable f μ := aemeasurable_const.mul h1
  have hevent : {x | ε ≤ R x} ⊆ {x | ENNReal.ofReal (ε ^ 2) ≤ f x} := by
    intro x hx
    change ε ≤ R x at hx
    have hl : ε ≤ C * δ * (1 + M x ^ 2) := hx.trans (hR x)
    have hs := pow_le_pow_left₀ hε.le hl 2
    have hp : (1 + M x ^ 2) ^ 2 ≤ 2 * (1 + M x ^ 4) := by nlinarith [sq_nonneg (M x ^ 2 - 1)]
    have he : ε ^ 2 ≤ (2 * C ^ 2 * δ ^ 2) * (1 + M x ^ 4) := by
      calc
        _ ≤ (C * δ * (1 + M x ^ 2)) ^ 2 := hs
        _ = (C ^ 2 * δ ^ 2) * (1 + M x ^ 2) ^ 2 := by ring
        _ ≤ (C ^ 2 * δ ^ 2) * (2 * (1 + M x ^ 4)) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = _ := by ring
    change ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (2 * C ^ 2 * δ ^ 2) * (1 + ENNReal.ofReal (M x ^ 4))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal he
  have he0 : ENNReal.ofReal (ε ^ 2) ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
  refine (measure_mono hevent).trans ((meas_ge_le_lintegral_div hf he0 ENNReal.ofReal_ne_top).trans ?_)
  apply ENNReal.div_le_div_right
  change (∫⁻ x, b * (1 + m x) ∂μ) ≤ b * (1+B)
  rw [lintegral_const_mul'' b h1, lintegral_add_left measurable_const, lintegral_const]
  simpa only [measure_univ, mul_one] using mul_le_mul_right (add_le_add le_rfl hmom) b

end CompositionalNetwork.CLT
