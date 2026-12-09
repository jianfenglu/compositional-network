module

public import CompositionalNetwork.CLT.L2Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The unmarked, actual data-L² lift of a coefficient with one finite-dimensional input. -/

public section

namespace CompositionalNetwork.CLT

open MeasureTheory Filter Set
open scoped ENNReal NNReal

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- The L² class of the same deterministic input at every data value. -/
noncomputable def constantDataL2 : E →L[ℝ] Lp E 2 μ :=
  let raw := fun u : E => (memLp_const (μ := μ) (p := 2) u).toLp (fun _ => u)
  let L : E →ₗ[ℝ] Lp E 2 μ :=
    { toFun := raw
      map_add' := fun u v => by
        change raw (u + v) = raw u + raw v
        exact MemLp.toLp_add (memLp_const (μ := μ) (p := 2) u) (memLp_const (μ := μ) (p := 2) v)
      map_smul' := fun c u => by
        change raw (c • u) = c • raw u
        exact MemLp.toLp_const_smul c (memLp_const (μ := μ) (p := 2) u) }
  L.mkContinuous 1 (by
    intro u
    rw [one_mul]
    change ‖raw u‖ ≤ ‖u‖
    rw [Lp.norm_toLp, eLpNorm_const' u (by norm_num) (by simp), measure_univ]
    simp)

theorem constantDataL2_ae_apply (u : E) : constantDataL2 μ u =ᵐ[μ] fun _ => u := by
  unfold constantDataL2
  exact (memLp_const (μ := μ) (p := 2) u).coeFn_toLp

theorem norm_constantDataL2 (u : E) : ‖constantDataL2 μ u‖ = ‖u‖ := by
  unfold constantDataL2
  change ‖(memLp_const (μ := μ) (p := 2) u).toLp (fun _ => u)‖ = ‖u‖
  rw [Lp.norm_toLp, eLpNorm_const' u (by norm_num) (by simp), measure_univ]
  simp

theorem norm_constantDataL2_le : ‖(constantDataL2 μ : E →L[ℝ] Lp E 2 μ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [norm_constantDataL2, one_mul]

/-- A data-varying matrix becomes the correct bounded operator from one
parameter perturbation into the Hilbert data section. -/
noncomputable def dataKernelL2 (K : X → E →L[ℝ] F) (hK : AEStronglyMeasurable K μ)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᵐ x ∂μ, ‖K x‖ ≤ B) : E →L[ℝ] Lp F 2 μ :=
  (l2Kernel K hK hB₀ hB).comp (constantDataL2 μ)

theorem dataKernelL2_ae_apply (K : X → E →L[ℝ] F) (hK : AEStronglyMeasurable K μ)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᵐ x ∂μ, ‖K x‖ ≤ B) (u : E) :
    dataKernelL2 μ K hK hB₀ hB u =ᵐ[μ] fun x => K x u := by
  unfold dataKernelL2
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [l2Kernel_ae_apply K hK hB₀ hB (constantDataL2 μ u),
      constantDataL2_ae_apply μ u] with x hx hu
  rw [hx, hu]

theorem norm_dataKernelL2_le (K : X → E →L[ℝ] F) (hK : AEStronglyMeasurable K μ)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᵐ x ∂μ, ‖K x‖ ≤ B) : ‖dataKernelL2 μ K hK hB₀ hB‖ ≤ B := by
  unfold dataKernelL2
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ B * 1 := mul_le_mul (norm_l2Kernel_le _ _ _ _) (norm_constantDataL2_le μ)
      (norm_nonneg _) hB₀
    _ = B := mul_one B

theorem norm_dataKernelL2_sub_le (K L : X → E →L[ℝ] F)
    (hK : AEStronglyMeasurable K μ) (hL : AEStronglyMeasurable L μ) {B D : ℝ}
    (hB₀ : 0 ≤ B) (hD₀ : 0 ≤ D)
    (hK₁ : ∀ᵐ x ∂μ, ‖K x‖ ≤ B) (hL₁ : ∀ᵐ x ∂μ, ‖L x‖ ≤ B)
    (hD : ∀ᵐ x ∂μ, ‖K x - L x‖ ≤ D) :
    ‖dataKernelL2 μ K hK hB₀ hK₁ - dataKernelL2 μ L hL hB₀ hL₁‖ ≤ D := by
  unfold dataKernelL2
  rw [← ContinuousLinearMap.sub_comp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ D * 1 := mul_le_mul (norm_l2Kernel_sub_le _ _ _ _ _ _ hD₀ _ _ hD)
      (norm_constantDataL2_le μ) (norm_nonneg _) hD₀
    _ = D := mul_one D

end CompositionalNetwork.CLT
