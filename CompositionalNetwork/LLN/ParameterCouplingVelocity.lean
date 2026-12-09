module

public import CompositionalNetwork.ProfileStability
public import CompositionalNetwork.ContinuumRegularity
public import CompositionalNetwork.TrainingVelocity
import CompositionalNetwork.FiniteLoss
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Data RMS velocity comparison in Appendix B.4
The outer initialization expectation is not taken here. At each fixed
label and time, (163) uses the square roots of expectations over the
data law only.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal

namespace CompositionalNetwork

/-- Jensen in scalar L² on a probability space, by nonnegative variance. -/
theorem parameterCoupling_integral_le_rms
    {D : Type*} [MeasurableSpace D] (ρ : Measure D) [IsProbabilityMeasure ρ]
    {f : D → ℝ} (hF : Integrable f ρ) (hF2 : Integrable (fun d => f d ^ 2) ρ)
    (hF0 : ∀ᵐ d ∂ρ, 0 ≤ f d) :
    (∫ d, f d ∂ρ) ≤ Real.sqrt (∫ d, f d ^ 2 ∂ρ) := by
  let m := ∫ d, f d ∂ρ
  have hm : 0 ≤ m := integral_nonneg_of_ae hF0
  have h2 : 0 ≤ ∫ d, f d ^ 2 ∂ρ := integral_nonneg (fun _ => sq_nonneg _)
  apply (Real.le_sqrt hm h2).mpr
  have hV : 0 ≤ ∫ d, (f d - m) ^ 2 ∂ρ := integral_nonneg (fun _ => sq_nonneg _)
  have hLin : Integrable (fun d => (2 * m) * f d) ρ := hF.const_mul _
  have hS : (∫ d, f d ^ 2 - (2 * m) * f d + m ^ 2 ∂ρ) =
      (∫ d, f d ^ 2 ∂ρ) - (2 * m) * (∫ d, f d ∂ρ) + m ^ 2 := by
    have hAdd := integral_add (hF2.sub hLin) (integrable_const (μ := ρ) (m ^ 2))
    change (∫ d, f d ^ 2 - (2 * m) * f d + m ^ 2 ∂ρ) =
      (∫ d, f d ^ 2 - (2 * m) * f d ∂ρ) + (∫ _ : D, m ^ 2 ∂ρ) at hAdd
    have hSub := integral_sub hF2 hLin
    change (∫ d, f d ^ 2 - (2 * m) * f d ∂ρ) =
      (∫ d, f d ^ 2 ∂ρ) - (∫ d, (2 * m) * f d ∂ρ) at hSub
    rw [hAdd, hSub, integral_const_mul]
    simp
  have hRewrite : (fun d => (f d - m) ^ 2) = fun d => f d ^ 2 - (2 * m) * f d + m ^ 2 := by
    funext d
    ring
  rw [hRewrite, hS] at hV
  change 0 ≤ (∫ d, f d ^ 2 ∂ρ) - 2 * m * m + m ^ 2 at hV
  nlinarith only [hV]

variable {D Z Θ : Type*} [MeasurableSpace D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- The actual data-integrated difference of the parameter-gradient
expressions in (162) is bounded by parametric displacement and the
two data-RMS errors as in (163). There is no stochastic independence
assumption on the four profiles or the two parameters. -/
theorem parameterCoupling_velocityRMS
    (ρ : Measure D) [IsProbabilityMeasure ρ]
    {φ : Z → Θ → Z} {K : ℝ≥0} (h : ContinuumResidualRegularity φ K)
    (z₁ z₂ p₁ p₂ : D → Z) (θ₁ θ₂ : Θ) {M : ℝ}
    (hp₂ : ∀ᵐ d ∂ρ, ‖p₂ d‖ ≤ M)
    (hZ : Integrable (fun d => ‖z₁ d - z₂ d‖) ρ)
    (hZ2 : Integrable (fun d => ‖z₁ d - z₂ d‖ ^ 2) ρ)
    (hP : Integrable (fun d => ‖p₁ d - p₂ d‖) ρ)
    (hP2 : Integrable (fun d => ‖p₁ d - p₂ d‖ ^ 2) ρ)
    (hI₁ : Integrable (fun d => (continuumParameterPartial φ (z₁ d) θ₁).adjoint (p₁ d)) ρ)
    (hI₂ : Integrable (fun d => (continuumParameterPartial φ (z₂ d) θ₂).adjoint (p₂ d)) ρ) :
    let F₁ d := (continuumParameterPartial φ (z₁ d) θ₁).adjoint (p₁ d)
    let F₂ d := (continuumParameterPartial φ (z₂ d) θ₂).adjoint (p₂ d)
    let C := max ((K : ℝ) * M) (K : ℝ)
    ‖-(∫ d, F₁ d ∂ρ) - -(∫ d, F₂ d ∂ρ)‖ ≤
      C * (‖θ₁ - θ₂‖ + Real.sqrt (∫ d, ‖z₁ d - z₂ d‖ ^ 2 ∂ρ) +
        Real.sqrt (∫ d, ‖p₁ d - p₂ d‖ ^ 2 ∂ρ)) := by
  intro F₁ F₂ C
  have hC₁ : (K : ℝ) * M ≤ C := le_max_left _ _
  have hC₂ : (K : ℝ) ≤ C := le_max_right _ _
  have hC : 0 ≤ C := K.coe_nonneg.trans hC₂
  have hPt : ∀ᵐ d ∂ρ, ‖F₁ d - F₂ d‖ ≤
      C * (‖θ₁ - θ₂‖ + ‖z₁ d - z₂ d‖ + ‖p₁ d - p₂ d‖) := by
    filter_upwards [hp₂] with d hd
    let A := continuumParameterPartial φ (z₁ d) θ₁
    let B := continuumParameterPartial φ (z₂ d) θ₂
    have hAB : ‖A - B‖ ≤ (K : ℝ) * (‖z₁ d - z₂ d‖ + ‖θ₁ - θ₂‖) :=
      h.norm_parameterPartial_sub_le _ _ _ _
    calc
      ‖F₁ d - F₂ d‖ ≤ ‖A‖ * ‖p₁ d - p₂ d‖ + ‖A - B‖ * ‖p₂ d‖ :=
        norm_adjoint_apply_sub_le A B _ _
      _ ≤ (K : ℝ) * ‖p₁ d - p₂ d‖ + ((K : ℝ) * (‖z₁ d - z₂ d‖ + ‖θ₁ - θ₂‖)) * M :=
        add_le_add (mul_le_mul_of_nonneg_right (h.parameter_bound _ _) (norm_nonneg _))
          (mul_le_mul hAB hd (norm_nonneg _) (by positivity))
      _ = (K : ℝ) * ‖p₁ d - p₂ d‖ + ((K : ℝ) * M) * ‖z₁ d - z₂ d‖ +
          ((K : ℝ) * M) * ‖θ₁ - θ₂‖ := by ring
      _ ≤ C * ‖p₁ d - p₂ d‖ + C * ‖z₁ d - z₂ d‖ + C * ‖θ₁ - θ₂‖ :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₂ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _))
      _ = _ := by ring
  have hIJ : Integrable (fun d => ‖θ₁ - θ₂‖ + ‖z₁ d - z₂ d‖) ρ :=
    (integrable_const _).add hZ
  have hDom : Integrable (fun d => C * (‖θ₁ - θ₂‖ + ‖z₁ d - z₂ d‖ + ‖p₁ d - p₂ d‖)) ρ :=
    (hIJ.add hP).const_mul _
  have hI : (∫ d, C * (‖θ₁ - θ₂‖ + ‖z₁ d - z₂ d‖ + ‖p₁ d - p₂ d‖) ∂ρ) =
      C * (‖θ₁ - θ₂‖ + (∫ d, ‖z₁ d - z₂ d‖ ∂ρ) + (∫ d, ‖p₁ d - p₂ d‖ ∂ρ)) := by
    rw [integral_const_mul]
    have hM₂ := integral_add hIJ hP
    change (∫ d, ‖θ₁ - θ₂‖ + ‖z₁ d - z₂ d‖ + ‖p₁ d - p₂ d‖ ∂ρ) =
      (∫ d, ‖θ₁ - θ₂‖ + ‖z₁ d - z₂ d‖ ∂ρ) + (∫ d, ‖p₁ d - p₂ d‖ ∂ρ) at hM₂
    have hM₁ := integral_add (integrable_const (μ := ρ) ‖θ₁ - θ₂‖) hZ
    change (∫ d, ‖θ₁ - θ₂‖ + ‖z₁ d - z₂ d‖ ∂ρ) =
      (∫ _ : D, ‖θ₁ - θ₂‖ ∂ρ) + (∫ d, ‖z₁ d - z₂ d‖ ∂ρ) at hM₁
    rw [hM₂, hM₁]
    simp
  have hS := norm_integral_le_of_norm_le hDom hPt
  rw [integral_sub hI₁ hI₂, hI] at hS
  rw [show -(∫ d, F₁ d ∂ρ) - -(∫ d, F₂ d ∂ρ) =
    -((∫ d, F₁ d ∂ρ) - (∫ d, F₂ d ∂ρ)) by abel, norm_neg]
  refine hS.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) hC)
  · exact parameterCoupling_integral_le_rms ρ hZ hZ2
      (Eventually.of_forall (fun _ => norm_nonneg _))
  · exact parameterCoupling_integral_le_rms ρ hP hP2
      (Eventually.of_forall (fun _ => norm_nonneg _))


private theorem integrable_continuous_compact_data
    {S F : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Measure S) [IsFiniteMeasure ρ] (hc : IsCompact ρ.support)
    {f : S → F} (hf : Continuous f) : Integrable f ρ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := ρ) hc
  change Integrable _ (ρ.restrict ρ.support) at hi
  rwa [Measure.restrict_eq_self_of_ae_mem (s := ρ.support) ρ.support_mem_ae] at hi

section LiteralLayer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [ProperSpace Θ]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [ProperSpace Θ] [CompleteSpace Θ] in
/-- The literal finite backpropagated adjoint depends continuously on the
data, with a fixed layer parameter vector. -/
theorem continuous_networkAdjoint_input_label
    (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (h : ContinuumResidualRegularity φ K)
    (θ : Fin L → Θ) (V : X →L[ℝ] Z) (i : Fin (L.val + 1)) :
    let hd := fun a => ((h.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a))))
    Continuous (fun xy : X × Z => networkAdjoint L φ hd θ (V xy.1) xy.2 i) := by
  intro hd
  have hz (j : Fin (L.val + 1)) :
      Continuous (fun xy : X × Z => forwardState L φ θ (V xy.1) j) :=
    (continuous_forwardState L (fun a => (h.state_lipschitz a).continuous) θ j).comp
      (V.continuous.comp continuous_fst)
  induction i using Fin.reverseInduction with
  | last => simpa only [networkAdjoint_last, networkOutput] using (hz (Fin.last L)).sub continuous_snd
  | cast j ih =>
    simp only [networkAdjoint_castSucc]
    exact (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Z) (F := Z)).continuous).comp
      (continuous_const.add (continuous_const.smul
        (((h.statePartial_state_lipschitz (θ j)).continuous).comp (hz j.castSucc))))).clm_apply ih

/-- Literal (163) comparing equation (5) at the actual finite layer and
the continuum coordinate velocity at its auxiliary parameter. The
outgoing finite adjoint is at j.succ, while the continuum adjoint is
evaluated at the incoming depth. -/
theorem layerVelocity_continuumVelocity_le_dataRMS
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hc : IsCompact ρ.support)
    (L : ℕ+) (V : X →L[ℝ] Z) {φ : Z → Θ → Z} {K : ℝ≥0}
    (h : ContinuumResidualRegularity φ K)
    (θ : Fin L → Θ) (j : Fin L) (θaux : Θ)
    (z : ℝ → X → Z) (p : ℝ → X → Z → Z) (s : Depth)
    (hz : Continuous (fun x : X => z s x))
    (hp : Continuous (fun xy : X × Z => p s xy.1 xy.2))
    {M : ℝ} (hM : ∀ᵐ xy : X × Z ∂ρ, ‖p s xy.1 xy.2‖ ≤ M) :
    let hφ := h.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    let hd := fun a => hφ.differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))
    let Zf (xy : X × Z) := forwardState L φ θ (V xy.1) j.castSucc
    let Pf (xy : X × Z) := networkAdjoint L φ hd θ (V xy.1) xy.2 j.succ
    let C := max ((K : ℝ) * M) (K : ℝ)
    ‖layerVelocity ρ hc L V φ hφ θ j - continuumCoordinateVelocity ρ φ z p s θaux‖ ≤
      C * (‖θ j - θaux‖ + Real.sqrt (∫ xy, ‖Zf xy - z s xy.1‖ ^ 2 ∂ρ) +
        Real.sqrt (∫ xy, ‖Pf xy - p s xy.1 xy.2‖ ^ 2 ∂ρ)) := by
  intro hφ hd Zf Pf C
  have hZf : Continuous Zf :=
    (continuous_forwardState L (fun a => (h.state_lipschitz a).continuous) θ j.castSucc).comp
      (V.continuous.comp continuous_fst)
  have hPf : Continuous Pf := continuous_networkAdjoint_input_label L h θ V j.succ
  have hZd : Continuous (fun xy : X × Z => Zf xy - z s xy.1) := hZf.sub (hz.comp continuous_fst)
  have hPd : Continuous (fun xy : X × Z => Pf xy - p s xy.1 xy.2) := hPf.sub hp
  have hGrad {a : Θ} {u v : X × Z → Z} (hu : Continuous u) (hv : Continuous v) :
      Continuous (fun xy => (continuumParameterPartial φ (u xy) a).adjoint (v xy)) :=
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Θ) (F := Z)).continuous).comp
      ((h.parameterPartial_state_lipschitz a).continuous.comp hu)).clm_apply hv
  have h := parameterCoupling_velocityRMS ρ h Zf (fun xy => z s xy.1)
    Pf (fun xy => p s xy.1 xy.2) (θ j) θaux hM
    (integrable_continuous_compact_data ρ hc hZd.norm)
    (integrable_continuous_compact_data ρ hc (hZd.norm.pow 2))
    (integrable_continuous_compact_data ρ hc hPd.norm)
    (integrable_continuous_compact_data ρ hc (hPd.norm.pow 2))
    (integrable_continuous_compact_data ρ hc (hGrad hZf hPf))
    (integrable_continuous_compact_data ρ hc (hGrad (hz.comp continuous_fst) hp))
  simpa only [layerVelocity_eq_neg_integral, continuumCoordinateVelocity,
    continuumParameterPartial, Zf, Pf, hd, hφ, C] using h

end LiteralLayer

end CompositionalNetwork
