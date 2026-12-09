module

public import CompositionalNetwork.CLT.DepthBackward
public import CompositionalNetwork.CLT.L2Kernel

/-! Genuine multiplier families, with the full depth supremum controlled before composing
the Volterra equation. Each data representative is used only almost everywhere. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quantitative bounds for an operator family, stated at the level of its
two actual Hilbert spaces. -/
structure HilbertDepthBounds {T : ℝ} {ρ : Measure Ω}
    (A : ResponsePath T (DepthResponse (Lp E 2 ρ →L[ℝ] Lp F 2 ρ))) (M : ℝ) (D : ℝ≥0) : Prop where
  uniform : ∀ t, ‖A t‖ ≤ M
  lipschitz : LipschitzWith D A

set_option maxHeartbeats 700000 in
theorem exists_hilbertDepthKernel {T : ℝ} (ρ : Measure Ω)
    (K : Icc (0 : ℝ) T → ResponseDepth → Ω → E →L[ℝ] F)
    (hK : ∀ t s, AEStronglyMeasurable (K t s) ρ)
    {M : ℝ} (hM : 0 ≤ M) (hMb : ∀ t s, ∀ᵐ x ∂ρ, ‖K t s x‖ ≤ M)
    (Ds Dt : ℝ≥0)
    (hs : ∀ t r s, ∀ᵐ x ∂ρ, ‖K t r x - K t s x‖ ≤ (Ds : ℝ) * |(r : ℝ) - s|)
    (ht : ∀ t u s, ∀ᵐ x ∂ρ, ‖K t s x - K u s x‖ ≤ (Dt : ℝ) * |(t : ℝ) - u|) :
    ∃ A : ResponsePath T (DepthResponse (Lp E 2 ρ →L[ℝ] Lp F 2 ρ)),
      (∀ t s (u : Lp E 2 ρ), A t s u =ᵐ[ρ] fun x => K t s x (u x)) ∧
      (∀ t, ‖A t‖ ≤ M) ∧ LipschitzWith Dt A := by
  let A₀ (t : Icc (0 : ℝ) T) (s : ResponseDepth) : Lp E 2 ρ →L[ℝ] Lp F 2 ρ :=
    l2Kernel (K t s) (hK t s) hM (hMb t s)
  have hAs (t : Icc (0 : ℝ) T) : LipschitzWith Ds (A₀ t) := by
    apply LipschitzWith.of_dist_le_mul (f := A₀ t)
    intro r s
    rw [dist_eq_norm (A₀ t r)]
    change _ ≤ (Ds : ℝ) * dist (r : ℝ) (s : ℝ)
    rw [Real.dist_eq]
    exact norm_l2Kernel_sub_le _ _ (hK t r) (hK t s) hM hM
      (mul_nonneg Ds.coe_nonneg (abs_nonneg _)) (hMb t r) (hMb t s) (hs t r s)
  let A₁ (t : Icc (0 : ℝ) T) : DepthResponse (Lp E 2 ρ →L[ℝ] Lp F 2 ρ) :=
    ⟨A₀ t, (hAs t).continuous⟩
  have hAt : LipschitzWith Dt A₁ := by
    apply LipschitzWith.of_dist_le_mul (f := A₁)
    intro t u
    rw [dist_eq_norm (A₁ t)]
    change ‖A₁ t - A₁ u‖ ≤ (Dt : ℝ) * dist (t : ℝ) (u : ℝ)
    rw [Real.dist_eq]
    apply (ContinuousMap.norm_le _ (mul_nonneg Dt.coe_nonneg (abs_nonneg _))).mpr
    intro s
    change ‖A₀ t s - A₀ u s‖ ≤ _
    exact norm_l2Kernel_sub_le _ _ (hK t s) (hK u s) hM hM
      (mul_nonneg Dt.coe_nonneg (abs_nonneg _)) (hMb t s) (hMb u s) (ht t u s)
  refine ⟨⟨A₁, hAt.continuous⟩, ?_, ?_, hAt⟩
  · intro t s u
    exact l2Kernel_ae_apply _ (hK t s) hM (hMb t s) u
  · intro t
    apply (ContinuousMap.norm_le (A₁ t) hM).mpr
    intro s
    exact norm_l2Kernel_le _ (hK t s) hM (hMb t s)

end CompositionalNetwork.CLT
