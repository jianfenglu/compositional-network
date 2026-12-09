module

public import CompositionalNetwork.CLT.ActualDepthKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The identical integrated coefficient on the literal suffix of depth. -/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]

private noncomputable def suffixOfPrefix : DepthResponse E →L[ℝ] DepthResponse E :=
  (ContinuousLinearMap.const ℝ ResponseDepth).comp
    (ContinuousMap.evalCLM (R := ℝ) responseDepthOne) - ContinuousLinearMap.id ℝ _

private theorem suffixOfPrefix_apply (u : DepthResponse E) (s : ResponseDepth) :
    suffixOfPrefix u s = u responseDepthOne - u s := by
  unfold suffixOfPrefix
  rfl

/-- The bounded Hilbert-to-depth operator of (47b), with no adjoint terminal
term hidden inside the integrated D coefficient. -/
noncomputable def initialSuffixKernel (K : ResponseDepth × Θ → Θ →L[ℝ] E)
    (hK : AEStronglyMeasurable K (initialDepthLabelLaw μ₀)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x‖ ≤ B) :
    InitialParameterHilbert μ₀ →L[ℝ] DepthResponse E :=
  suffixOfPrefix.comp (initialPrefixKernel μ₀ K hK hB₀ hB)

theorem initialSuffixKernel_apply (K : ResponseDepth × Θ → Θ →L[ℝ] E)
    (hK : AEStronglyMeasurable K (initialDepthLabelLaw μ₀)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x‖ ≤ B)
    (u : InitialParameterHilbert μ₀) (s : ResponseDepth) :
    initialSuffixKernel μ₀ K hK hB₀ hB u s =
      ∫ x in (fun p : ResponseDepth × Θ => (p.1 : ℝ)) ⁻¹' Ioc (s : ℝ) 1,
        K x (u x) ∂initialDepthLabelLaw μ₀ := by
  unfold initialSuffixKernel
  simp only [ContinuousLinearMap.comp_apply, suffixOfPrefix_apply, initialPrefixKernel_apply]
  let d := fun p : ResponseDepth × Θ => (p.1 : ℝ)
  let U := d ⁻¹' Ioc 0 (s : ℝ)
  let V := d ⁻¹' Ioc 0 (1 : ℝ)
  have hU : MeasurableSet U := measurableSet_Ioc.preimage (measurable_subtype_coe.comp measurable_fst)
  have hUV : U ⊆ V := fun x hx => ⟨hx.1, hx.2.trans s.property.2⟩
  have hVU : V \ U = d ⁻¹' Ioc (s : ℝ) 1 := by
    ext x
    simp only [V, U, mem_diff, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨lt_of_not_ge fun hx => hn ⟨h₁, hx⟩, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨s.property.1.trans_lt h₁, h₂⟩, fun hh => (not_le_of_gt h₁) hh.2⟩
  have hu := (memLp_apply_kernel K hK hB u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  change (∫ x in V, K x (u x) ∂initialDepthLabelLaw μ₀) -
        (∫ x in U, K x (u x) ∂initialDepthLabelLaw μ₀) = _
  rw [← integral_diff hU hu.integrableOn hUV, hVU]

private theorem norm_suffixOfPrefix_le : ‖(suffixOfPrefix : DepthResponse E →L[ℝ] DepthResponse E)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  rw [suffixOfPrefix_apply]
  refine (norm_sub_le ..).trans ?_
  exact (add_le_add (ContinuousMap.norm_coe_le_norm u _) (ContinuousMap.norm_coe_le_norm u _)).trans_eq
    (by ring)

theorem norm_initialSuffixKernel_sub_le (K L : ResponseDepth × Θ → Θ →L[ℝ] E)
    (hK : AEStronglyMeasurable K (initialDepthLabelLaw μ₀))
    (hL : AEStronglyMeasurable L (initialDepthLabelLaw μ₀)) {BK BL D : ℝ}
    (hBK₀ : 0 ≤ BK) (hBL₀ : 0 ≤ BL) (hD₀ : 0 ≤ D)
    (hBK : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x‖ ≤ BK)
    (hBL : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖L x‖ ≤ BL)
    (hD : ∀ᵐ x ∂initialDepthLabelLaw μ₀, ‖K x - L x‖ ≤ D) :
    ‖initialSuffixKernel μ₀ K hK hBK₀ hBK - initialSuffixKernel μ₀ L hL hBL₀ hBL‖ ≤ 2 * D := by
  unfold initialSuffixKernel
  rw [← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul norm_suffixOfPrefix_le
    (norm_initialPrefixKernel_sub_le μ₀ K L hK hL hBK₀ hBL₀ hD₀ hBK hBL hD)
      (norm_nonneg _) (by norm_num)

end CompositionalNetwork.CLT
