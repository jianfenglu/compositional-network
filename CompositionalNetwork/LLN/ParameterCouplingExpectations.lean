module

public import CompositionalNetwork.LLN.ParameterCouplingFiniteTransfer
public import CompositionalNetwork.LLN.ParameterCouplingGronwall
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two expectations in Appendix B.4
These results transport the finite pointwise stability estimates through
the initialization law and swap data and initialization expectations only
for a genuinely integrable product. They also keep the one-step adjoint
index shift a separate deterministic error.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators

namespace CompositionalNetwork

section Expectations

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]

/-- A bound uniform in initialization labels and almost sure in the
data marginal gives actual product integrability. -/
theorem parameterCoupling_product_integrable_of_data_bound
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] (ρ : Measure D) [IsProbabilityMeasure ρ]
    {F : Ω × D → ℝ} (hm : AEStronglyMeasurable F (ξ.prod ρ))
    (B : ℝ) (hB : ∀ᵐ d ∂ρ, ∀ ω : Ω, ‖F (ω, d)‖ ≤ B) :
    Integrable F (ξ.prod ρ) := by
  apply Integrable.of_bound hm B
  have h := (Measure.quasiMeasurePreserving_snd (μ := ξ) (ν := ρ)).ae hB
  exact h.mono (fun x hx => hx x.1)

/-- Fubini for the actual data and initialization measures. The
bound per data point is on the inner initialization expectation, not
an expectation of its supremum. -/
theorem parameterCoupling_outer_expectation_le
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] (ρ : Measure D) [IsProbabilityMeasure ρ]
    {F : Ω → D → ℝ} (hI : Integrable (Function.uncurry F) (ξ.prod ρ))
    {C : ℝ} (hData : ∀ᵐ d ∂ρ, (∫ ω, F ω d ∂ξ) ≤ C) :
    (∫ ω, (∫ d, F ω d ∂ρ) ∂ξ) ≤ C := by
  rw [integral_integral_swap hI]
  exact (integral_mono_ae hI.swap.integral_prod_left (integrable_const C) hData).trans_eq (by simp)

/-- Squaring the difference of two actual discrepancies and
integrating gives the elementary split used in (159) and (161). -/
theorem parameterCoupling_sq_error_integral_split
    {E : Type*} [NormedAddCommGroup E] (ξ : Measure Ω)
    (f g h : Ω → E)
    (hfh : Integrable (fun ω => ‖f ω - h ω‖ ^ 2) ξ)
    (hfg : Integrable (fun ω => ‖f ω - g ω‖ ^ 2) ξ)
    (hgh : Integrable (fun ω => ‖g ω - h ω‖ ^ 2) ξ) :
    (∫ ω, ‖f ω - h ω‖ ^ 2 ∂ξ) ≤
      2 * ((∫ ω, ‖f ω - g ω‖ ^ 2 ∂ξ) + (∫ ω, ‖g ω - h ω‖ ^ 2 ∂ξ)) := by
  have hpt (ω : Ω) :
      ‖f ω - h ω‖ ^ 2 ≤ 2 * (‖f ω - g ω‖ ^ 2 + ‖g ω - h ω‖ ^ 2) := by
    have hN : ‖f ω - h ω‖ ≤ ‖f ω - g ω‖ + ‖g ω - h ω‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (f ω - g ω) (g ω - h ω)
    exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans (by
      nlinarith only [sq_nonneg (‖f ω - g ω‖ - ‖g ω - h ω‖)])
  have hSum := integral_add hfg hgh
  change (∫ ω, ‖f ω - g ω‖ ^ 2 + ‖g ω - h ω‖ ^ 2 ∂ξ) =
    (∫ ω, ‖f ω - g ω‖ ^ 2 ∂ξ) + (∫ ω, ‖g ω - h ω‖ ^ 2 ∂ξ) at hSum
  calc
    _ ≤ ∫ ω, 2 * (‖f ω - g ω‖ ^ 2 + ‖g ω - h ω‖ ^ 2) ∂ξ :=
      integral_mono hfh ((hfg.add hgh).const_mul 2) hpt
    _ = _ := by rw [integral_const_mul, hSum]

/-- The outgoing finite adjoint may be compared to the continuum
adjoint at the adjacent depth. A deterministic step error of size d/L
pays only d²/L², which is absorbed into the 1/L error. -/
theorem parameterCoupling_adjoint_indexShift
    {E : Type*} [NormedAddCommGroup E] (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    {L : ℕ} (hL : 0 < L) {C d A : ℝ} (hA : 0 ≤ A)
    (f : Ω → E) (p₀ p₁ : E)
    (h₀ : Integrable (fun ω => ‖f ω - p₀‖ ^ 2) ξ)
    (h₁ : Integrable (fun ω => ‖f ω - p₁‖ ^ 2) ξ)
    (hAdjacent : ‖p₁ - p₀‖ ≤ d / (L : ℝ))
    (hAligned : (∫ ω, ‖f ω - p₁‖ ^ 2 ∂ξ) ≤ C * (A + 1 / (L : ℝ))) :
    (∫ ω, ‖f ω - p₀‖ ^ 2 ∂ξ) ≤
      (2 * (C + d ^ 2)) * (A + 1 / (L : ℝ)) := by
  have hLr : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLin : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hInv : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.mpr hLr.le
  have hInv1 : (L : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hLr).mpr hLin
  have hSquare : ‖p₁ - p₀‖ ^ 2 ≤ d ^ 2 / (L : ℝ) := by
    calc
      _ ≤ (d / (L : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAdjacent 2
      _ = d ^ 2 * ((L : ℝ)⁻¹ ^ 2) := by rw [div_eq_mul_inv, mul_pow]
      _ ≤ d ^ 2 * (L : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hInv (sub_nonneg.mpr hInv1)]) (sq_nonneg _)
      _ = _ := (div_eq_mul_inv _ _).symm
  have hSplit := parameterCoupling_sq_error_integral_split ξ f (fun _ => p₁) (fun _ => p₀)
    h₀ h₁ (integrable_const (‖p₁ - p₀‖ ^ 2))
  have hConst : (∫ _ : Ω, ‖p₁ - p₀‖ ^ 2 ∂ξ) = ‖p₁ - p₀‖ ^ 2 := by simp
  rw [hConst] at hSplit
  calc
    _ ≤ _ := hSplit
    _ ≤ 2 * (C * (A + 1 / (L : ℝ)) + d ^ 2 / (L : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hAligned hSquare) (by positivity)
    _ ≤ _ := by
      rw [show d ^ 2 / (L : ℝ) = d ^ 2 * (1 / (L : ℝ)) by ring]
      nlinarith only [mul_nonneg (sq_nonneg d) hA]

end Expectations

section FiniteAverage
variable {Ω Θ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

omit [InnerProductSpace ℝ Θ] in
/-- The expectation of the pointwise parameter mean square is the exact
statistical quantity A_L(t) of (157). -/
theorem integral_parameterCouplingSampleMeanSquare
    (ξ : Measure Ω) (L : ℕ+) (θ₁ θ₂ : ℝ → Ω → Fin L → Θ)
    (t : ℝ) (hI : ∀ j, Integrable (fun ω => ‖θ₁ t ω j - θ₂ t ω j‖ ^ 2) ξ) :
    (∫ ω, parameterCouplingSampleMeanSquare L (θ₁ t ω) (θ₂ t ω) ∂ξ) =
      parameterCouplingError ξ L.val (fun t j ω => θ₁ t ω j - θ₂ t ω j) t := by
  unfold parameterCouplingSampleMeanSquare parameterCouplingError
  rw [integral_const_mul, integral_finset_sum _ (fun j _ => hI j), div_eq_mul_inv, mul_comm]
  
end FiniteAverage

end CompositionalNetwork
