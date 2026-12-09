module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniformly bounded pointwise kernels on L²

The domain is the full Hilbert quotient. No boundedness is assumed of its
chosen representatives and no point evaluation on L² is used.
-/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure X}

/-- Applying an a.e. bounded operator field to an arbitrary L² equivalence class is L². -/
theorem memLp_apply_kernel
    (K : X → E →L[ℝ] F) (hK : AEStronglyMeasurable K μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖K x‖ ≤ B) (u : Lp E 2 μ) :
    MemLp (fun x => K x (u x)) 2 μ := by
  refine MemLp.of_le_mul (c := B) (Lp.memLp u)
    ((ContinuousLinearMap.apply ℝ F).flip.aestronglyMeasurable_comp₂ hK
      (Lp.memLp u).aestronglyMeasurable) ?_
  filter_upwards [hB] with x hx
  exact ((K x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Multiplication by the genuine pointwise coefficient as a bounded map on the full L². -/
noncomputable def l2Kernel
    (K : X → E →L[ℝ] F) (hK : AEStronglyMeasurable K μ) {B : ℝ} (_hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖K x‖ ≤ B) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  let raw := fun u : Lp E 2 μ => (memLp_apply_kernel K hK hB u).toLp (fun x => K x (u x))
  let hraw (u : Lp E 2 μ) : raw u =ᵐ[μ] fun x => K x (u x) :=
    (memLp_apply_kernel K hK hB u).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := raw
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [hraw (u + v), hraw u, hraw v, Lp.coeFn_add u v,
            Lp.coeFn_add (raw u) (raw v)] with x h₁ h₂ h₃ h₄ h₅
        change raw (u + v) x = (raw u + raw v) x
        rw [h₁, h₅]
        simp only [Pi.add_apply, h₄, h₂, h₃, map_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [hraw (c • u), hraw u, Lp.coeFn_smul c u,
            Lp.coeFn_smul c (raw u)] with x h₁ h₂ h₃ h₄
        change raw (c • u) x = (c • raw u) x
        rw [h₁, h₄]
        simp only [Pi.smul_apply, h₃, h₂, map_smul] }
  L.mkContinuous B (by
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hraw u, hB] with x hu hx
    change ‖raw u x‖ ≤ B * ‖u x‖
    rw [hu]
    exact ((K x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

theorem l2Kernel_ae_apply
    (K : X → E →L[ℝ] F) (hK : AEStronglyMeasurable K μ) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖K x‖ ≤ B) (u : Lp E 2 μ) :
    l2Kernel K hK hB₀ hB u =ᵐ[μ] fun x => K x (u x) := by
  unfold l2Kernel
  exact (memLp_apply_kernel K hK hB u).coeFn_toLp

theorem norm_l2Kernel_sub_le
    (K L : X → E →L[ℝ] F) (hK : AEStronglyMeasurable K μ) (hL : AEStronglyMeasurable L μ)
    {BK BL D : ℝ} (hBK₀ : 0 ≤ BK) (hBL₀ : 0 ≤ BL) (hD₀ : 0 ≤ D)
    (hBK : ∀ᵐ x ∂μ, ‖K x‖ ≤ BK) (hBL : ∀ᵐ x ∂μ, ‖L x‖ ≤ BL)
    (hD : ∀ᵐ x ∂μ, ‖K x - L x‖ ≤ D) :
    ‖l2Kernel K hK hBK₀ hBK - l2Kernel L hL hBL₀ hBL‖ ≤ D := by
  apply ContinuousLinearMap.opNorm_le_bound _ hD₀
  intro u
  rw [ContinuousLinearMap.sub_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (l2Kernel K hK hBK₀ hBK u) (l2Kernel L hL hBL₀ hBL u),
      l2Kernel_ae_apply K hK hBK₀ hBK u, l2Kernel_ae_apply L hL hBL₀ hBL u, hD]
    with x hsub hk hl hdx
  change ‖(l2Kernel K hK hBK₀ hBK u - l2Kernel L hL hBL₀ hBL u) x‖ ≤ D * ‖u x‖
  rw [hsub]
  simp only [Pi.sub_apply, hk, hl]
  exact ((K x - L x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right hdx (norm_nonneg _))

theorem norm_l2Kernel_le
    (K : X → E →L[ℝ] F) (hK : AEStronglyMeasurable K μ) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖K x‖ ≤ B) : ‖l2Kernel K hK hB₀ hB‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB₀
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [l2Kernel_ae_apply K hK hB₀ hB u, hB] with x h hx
  rw [h]
  exact ((K x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end CompositionalNetwork.CLT
