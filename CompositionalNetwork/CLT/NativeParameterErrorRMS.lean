import CompositionalNetwork.CLT.NativeLayerErrorBounds

/-! Training-time RMS inequality (281) from exact per-layer (279). This
includes the outgoing adjoint displacement in the common error budget. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Feed genuine finite-layer integrated errors and residuals to the same
RMS bound that the deterministic triangular comparison expects. -/
theorem nativeParameterError_rmsTimeBound
    (L : ℕ+) {T C ε : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (q v r : ℝ → PiLp 2 (fun _ : Fin L => E))
    (G H : ℝ → ℝ)
    (hq : Continuous q) (hv : Continuous v) (hG : Continuous G) (hH : Continuous H)
    (hG₀ : ∀ t ∈ Icc 0 T, 0 ≤ G t) (hH₀ : ∀ t ∈ Icc 0 T, 0 ≤ H t)
    (hR : ∀ t ∈ Icc 0 T, layerRMS L (r t) ≤ ε)
    (hQ : ∀ t ∈ Icc 0 T, ∀ j : Fin L, q t j = ∫ u in 0..t, v u j)
    (hrow : ∀ t ∈ Icc 0 T, ∀ j : Fin L,
      ‖v t j‖ ≤ C*‖q t j‖ + C*(G t+H t) + ‖r t j‖) :
    ∀ t ∈ Icc 0 T, layerRMS L (q t) ≤
      C*∫ u in 0..t, layerRMS L (q u)+G u+H u+ε := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  intro t ht
  refine (layerRMS_timeIntegral_le L v hv (q t) ht.1 (hQ t ht)).trans ?_
  let b (u : ℝ) := layerRMS L (q u) + G u + H u + ε
  have hrms {g : ℝ → PiLp 2 (fun _ : Fin L => E)} (h : Continuous g) :
      Continuous (fun u => layerRMS L (g u)) :=
    continuous_const.mul h.norm
  have hb : Continuous b := (((hrms hq).add hG).add hH).add continuous_const
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on ht.1 ((hrms hv).intervalIntegrable _ _)
    ((continuous_const.mul hb).intervalIntegrable _ _)
  intro u hu
  have huT : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
  refine (layerRMS_of_componentwise_bound L (v u) (q u) (r u) hC₀
    (mul_nonneg hC₀ (add_nonneg (hG₀ u huT) (hH₀ u huT))) (hrow u huT)).trans ?_
  change _ ≤ C*(layerRMS L (q u)+G u+H u+ε)
  have hε' := hR u huT
  nlinarith only [hε', mul_nonneg (sub_nonneg.mpr hC) hε]

end CompositionalNetwork.CLT
