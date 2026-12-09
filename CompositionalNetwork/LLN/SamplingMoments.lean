module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Centered Hilbert second moment

This is the variance calculation in (124), Appendix B.1 (printed p. 32).
It also applies to the joint forward-adjoint sampling profile (38).
-/

namespace CompositionalNetwork

open MeasureTheory
open scoped InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
variable [InnerProductSpace ℝ E] [CompleteSpace E]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The exact Hilbert variance ledger for mean subtraction. -/
theorem integral_norm_sub_mean_sq
    {X : Ω → E} (hX : Integrable X μ) (hXsq : Integrable (fun ω => ‖X ω‖ ^ 2) μ) :
    Integrable (fun ω => ‖X ω - ∫ w, X w ∂μ‖ ^ 2) μ ∧
      (∫ ω, ‖X ω - ∫ w, X w ∂μ‖ ^ 2 ∂μ) =
        (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖∫ ω, X ω ∂μ‖ ^ 2 := by
  let m : E := ∫ ω, X ω ∂μ
  let f : Ω → ℝ := fun ω => ‖X ω‖ ^ 2
  let g : Ω → ℝ := fun ω => 2 * ⟪m, X ω⟫_ℝ
  let h : Ω → ℝ := fun _ => ‖m‖ ^ 2
  have hf : Integrable f μ := hXsq
  have hg : Integrable g μ := (hX.const_inner m).const_mul 2
  have hh : Integrable h μ := integrable_const _
  have hid : (fun ω => ‖X ω - ∫ w, X w ∂μ‖ ^ 2) = f - g + h := by
    funext ω
    simp [f, g, h, m, norm_sub_sq_real, real_inner_comm]
  rw [hid]
  refine ⟨(hf.sub hg).add hh, ?_⟩
  have hi : integral μ (f - g + h) = integral μ (f - g) + integral μ h :=
    integral_add (hf.sub hg) hh
  have hs : integral μ (f - g) = integral μ f - integral μ g := integral_sub hf hg
  rw [hi, hs]
  dsimp [f, g, h]
  rw [integral_const_mul, integral_inner hX m, show (∫ ω, X ω ∂μ) = m by rfl,
    real_inner_self_eq_norm_sq, integral_const]
  simp
  ring

/-- Centering and scaling creates no more second moment than the
factor consisting of the square of the scalar step times the raw moment. -/
theorem integral_norm_scaled_sub_mean_sq_le
    {X : Ω → E} (hX : Integrable X μ) (hXsq : Integrable (fun ω => ‖X ω‖ ^ 2) μ)
    (t : ℝ) :
    Integrable (fun ω => ‖t • (X ω - ∫ w, X w ∂μ)‖ ^ 2) μ ∧
      (∫ ω, ‖t • (X ω - ∫ w, X w ∂μ)‖ ^ 2 ∂μ) ≤
        t ^ 2 * (∫ ω, ‖X ω‖ ^ 2 ∂μ) := by
  have h := integral_norm_sub_mean_sq hX hXsq
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [integral_const_mul, h.2]
  gcongr
  exact sub_le_self _ (sq_nonneg _)

end CompositionalNetwork
