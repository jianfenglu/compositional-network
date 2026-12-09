import CompositionalNetwork.CLT.ActualRawSamplingMaximalMoment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The two separate centerings (231) and (232) for any true bounded linear
response. The readout may depend on the first label, and its pointwise
continuity does not require operator-norm continuity in that label. -/
namespace CompositionalNetwork
open MeasureTheory Filter

variable {A B E H : Type*} [MeasurableSpace A]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Bochner-average a uniformly bounded strongly measurable family of
linear operators by applying to deterministic arguments first. -/
noncomputable def averagedWeightedReadout [CompleteSpace H]
    (μ : Measure A) [IsProbabilityMeasure μ] (R : A → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ w, AEStronglyMeasurable (fun a => R a w) μ)
    (hM : ∀ a, ‖R a‖ ≤ M) : E →L[ℝ] H := by
  let hI (w : E) : Integrable (fun a => R a w) μ :=
    Integrable.of_bound (hR w) (M*‖w‖)
      (Eventually.of_forall fun a => ((R a).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)))
  let A₀ : E →ₗ[ℝ] H :=
    { toFun := fun w => ∫ a, R a w ∂μ
      map_add' := fun w v => by
        simp only [map_add,integral_add (hI w) (hI v)]
      map_smul' := fun c w => by
        simp only [map_smul,integral_smul,RingHom.id_apply] }
  refine A₀.mkContinuous M (fun w => ?_)
  change ‖∫ a, R a w ∂μ‖ ≤ M*‖w‖
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ)
    (Eventually.of_forall fun a => ((R a).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)))

@[simp] theorem averagedWeightedReadout_apply [CompleteSpace H]
    (μ : Measure A) [IsProbabilityMeasure μ] (R : A → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ w, AEStronglyMeasurable (fun a => R a w) μ)
    (hM : ∀ a, ‖R a‖ ≤ M) (w : E) :
    averagedWeightedReadout μ R M hR hM w = ∫ a, R a w ∂μ := rfl

/-- The first readout label is centered against its own initial depth marginal. -/
noncomputable def twoCenteredWeightedKernel [CompleteSpace H]
    (μ : Measure A) [IsProbabilityMeasure μ] (R : A → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ w, AEStronglyMeasurable (fun a => R a w) μ)
    (hM : ∀ a, ‖R a‖ ≤ M) (w : B → E) (a : A) (b : B) : H :=
  (R a - averagedWeightedReadout μ R M hR hM) (w b)

theorem twoCenteredWeightedKernel_integral_left [CompleteSpace H]
    (μ : Measure A) [IsProbabilityMeasure μ] (R : A → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ w, AEStronglyMeasurable (fun a => R a w) μ)
    (hM : ∀ a, ‖R a‖ ≤ M) (w : B → E) (b : B) :
    (∫ a, twoCenteredWeightedKernel μ R M hR hM w a b ∂μ) = 0 := by
  have hI : Integrable (fun a => R a (w b)) μ :=
    Integrable.of_bound (hR _) (M*‖w b‖) (Eventually.of_forall fun a =>
      ((R a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)))
  let u := averagedWeightedReadout μ R M hR hM (w b)
  have hconstant : Integrable (fun _ : A => u) μ := integrable_const _
  simp only [twoCenteredWeightedKernel,ContinuousLinearMap.sub_apply]
  change (∫ a, R a (w b)-u ∂μ) = 0
  rw [integral_sub hI hconstant,integral_const,probReal_univ,one_smul]
  rw [show u = ∫ a, R a (w b) ∂μ from averagedWeightedReadout_apply _ _ _ _ _ _]
  exact sub_self _


theorem twoCenteredWeightedKernel_integral_right [MeasurableSpace B] [CompleteSpace E] [CompleteSpace H]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B)
    (R : A → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ w, AEStronglyMeasurable (fun a => R a w) μ)
    (hM : ∀ a, ‖R a‖ ≤ M) (w : B → E) (a : A)
    (hw : Integrable w ν) (h₀ : (∫ b, w b ∂ν) = 0) :
    (∫ b, twoCenteredWeightedKernel μ R M hR hM w a b ∂ν) = 0 := by
  rw [show (fun b => twoCenteredWeightedKernel μ R M hR hM w a b) =
    fun b => (R a - averagedWeightedReadout μ R M hR hM) (w b) from rfl]
  rw [ContinuousLinearMap.integral_comp_comm _ hw,h₀,map_zero]

theorem norm_twoCenteredWeightedKernel_le [CompleteSpace H]
    (μ : Measure A) [IsProbabilityMeasure μ] (R : A → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ w, AEStronglyMeasurable (fun a => R a w) μ)
    (hM : ∀ a, ‖R a‖ ≤ M) (w : B → E) (a : A) (b : B) :
    ‖twoCenteredWeightedKernel μ R M hR hM w a b‖ ≤ 2*M*‖w b‖ := by
  have hA : ‖averagedWeightedReadout μ R M hR hM (w b)‖ ≤ M*‖w b‖ := by
    rw [averagedWeightedReadout_apply]
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ:=μ)
      (Eventually.of_forall fun a =>
      ((R a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)))
  rw [twoCenteredWeightedKernel,ContinuousLinearMap.sub_apply]
  refine ((norm_sub_le _ _).trans (add_le_add
    (((R a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _))) hA)).trans_eq ?_
  ring

end CompositionalNetwork
