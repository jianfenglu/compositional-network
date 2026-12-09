module

public import CompositionalNetwork.ContinuumTimeEstimates
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Uniform second moments of the actual depth laws
The fixed-time statements use nonnegative square integrals. At time zero
the increment assumption propagates the second moment of the depth-zero
coordinate. The actual time coupling then propagates the bound.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace CompositionalNetwork

variable {Θ : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [SecondCountableTopology Θ]

omit [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
private theorem ofReal_norm_sq_le_two_of_sub (x y : Θ) :
    ENNReal.ofReal (‖x‖ ^ 2) ≤
      2 * (ENNReal.ofReal (‖x - y‖ ^ 2) + ENNReal.ofReal (‖y‖ ^ 2)) := by
  have h : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have h' : ‖x‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖y‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
      nlinarith only [sq_nonneg (‖x - y‖ - ‖y‖)])
  have h'' := ENNReal.ofReal_le_ofReal h'
  rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat] at h''

omit [SecondCountableTopology Θ] in
/-- The depth-zero second moment and (11) give one bound for all initial
depth marginals. -/
theorem initial_depthMarginal_secondMoment_uniform
    (μ₀ : Measure (ParameterPath Θ)) (hInitial : InitialPathMoment μ₀) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s : Depth,
      (∫⁻ a, ENNReal.ofReal (‖a‖ ^ 2) ∂depthMarginal μ₀ s) ≤ C := by
  obtain ⟨D, hD, hInc⟩ := hInitial.increments
  let E := ∫⁻ γ, ENNReal.ofReal (‖γ (0 : Depth)‖ ^ 2) ∂μ₀
  refine ⟨2 * (ENNReal.ofReal D + E), ENNReal.mul_lt_top (by simp) ?_, ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hInitial.secondMomentAtZero⟩
  · intro s
    let A (γ : ParameterPath Θ) := ENNReal.ofReal (‖γ s - γ (0 : Depth)‖ ^ 2)
    let F (γ : ParameterPath Θ) := ENNReal.ofReal (‖γ (0 : Depth)‖ ^ 2)
    have hA : Measurable A :=
      (((continuous_eval_const s).sub (continuous_eval_const (0 : Depth))).norm.pow 2).measurable.ennreal_ofReal
    have hF : Measurable F := ((continuous_eval_const (0 : Depth)).norm.pow 2).measurable.ennreal_ofReal
    have hs : |(s : ℝ) - ((0 : Depth) : ℝ)| ≤ 1 := by
      change |(s : ℝ) - 0| ≤ 1
      simpa only [sub_zero, abs_of_nonneg s.property.1] using s.property.2
    have hAsum : (∫⁻ γ, A γ ∂μ₀) ≤ ENNReal.ofReal D :=
      (hInc s 0).trans (ENNReal.ofReal_le_ofReal (by
        have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
        simpa only [one_pow, mul_one] using mul_le_mul_of_nonneg_left hs' hD))
    unfold depthMarginal
    rw [lintegral_map ((continuous_norm.pow 2).measurable.ennreal_ofReal) (measurable_depthEval s)]
    calc
      _ ≤ ∫⁻ γ, 2 * (A γ + F γ) ∂μ₀ :=
        lintegral_mono (fun γ => ofReal_norm_sq_le_two_of_sub (γ s) (γ (0 : Depth)))
      _ = 2 * ((∫⁻ γ, A γ ∂μ₀) + (∫⁻ γ, F γ ∂μ₀)) := by
        rw [lintegral_const_mul 2 (hA.add hF), lintegral_add_right (f := A) hF]
      _ ≤ _ := by gcongr

/-- A product coupling transfers a second-moment bound to its first
marginal using the second moment of the other marginal and its literal
squared displacement cost. -/
theorem depthMarginal_secondMoment_le_of_coupling
    {μ ν : Measure Θ} (π : DepthLawCoupling μ ν) :
    (∫⁻ a, ENNReal.ofReal (‖a‖ ^ 2) ∂μ) ≤ 2 *
      ((∫⁻ xy : Θ × Θ, ENNReal.ofReal (‖xy.1 - xy.2‖ ^ 2) ∂π.val) +
        (∫⁻ b, ENNReal.ofReal (‖b‖ ^ 2) ∂ν)) := by
  obtain ⟨P, h₁, h₂⟩ := π
  change (∫⁻ a, ENNReal.ofReal (‖a‖ ^ 2) ∂μ) ≤ 2 *
    ((∫⁻ xy : Θ × Θ, ENNReal.ofReal (‖xy.1 - xy.2‖ ^ 2) ∂P) +
      (∫⁻ b, ENNReal.ofReal (‖b‖ ^ 2) ∂ν))
  rw [← h₁, ← h₂,
    lintegral_map ((continuous_norm.pow 2).measurable.ennreal_ofReal) measurable_fst,
    lintegral_map ((continuous_norm.pow 2).measurable.ennreal_ofReal) measurable_snd]
  let A (xy : Θ × Θ) := ENNReal.ofReal (‖xy.1 - xy.2‖ ^ 2)
  let F (xy : Θ × Θ) := ENNReal.ofReal (‖xy.2‖ ^ 2)
  have hA : Measurable A := ((continuous_fst.sub continuous_snd).norm.pow 2).measurable.ennreal_ofReal
  have hF : Measurable F := (continuous_snd.norm.pow 2).measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ xy, 2 * (A xy + F xy) ∂P :=
      lintegral_mono (fun xy => ofReal_norm_sq_le_two_of_sub xy.1 xy.2)
    _ = _ := by rw [lintegral_const_mul 2 (hA.add hF), lintegral_add_right (f := A) hF]

/-- A finite uniform bound on the true squared time transport costs
implies the uniform second moment on every depth marginal in (13).
An optimal transport plan is not assumed. -/
theorem depthMarginal_secondMoment_uniform_of_timeCost
    (μ₀ : Measure (ParameterPath Θ)) (hInitial : InitialPathMoment μ₀)
    (μ : ℝ → Measure (ParameterPath Θ))
    {T B : ℝ} (hB : 0 ≤ B)
    (hCost : ∀ t ∈ Icc 0 T, ∀ s : Depth,
      depthTransportCostSquared (depthMarginal (μ t) s) (depthMarginal μ₀ s) ≤ ENNReal.ofReal B) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ s : Depth,
      (∫⁻ a, ENNReal.ofReal (‖a‖ ^ 2) ∂depthMarginal (μ t) s) ≤ C := by
  obtain ⟨A, hA, h₀⟩ := initial_depthMarginal_secondMoment_uniform μ₀ hInitial
  let D := ENNReal.ofReal (B + 1)
  refine ⟨2 * (D + A), ENNReal.mul_lt_top (by simp)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hA⟩), ?_⟩
  intro t ht s
  have hD : ENNReal.ofReal B < D := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have h := (hCost t ht s).trans_lt hD
  unfold depthTransportCostSquared at h
  obtain ⟨π, hπ⟩ := iInf_lt_iff.mp h
  apply (depthMarginal_secondMoment_le_of_coupling π).trans
  exact mul_le_mul_right (add_le_add hπ.le (h₀ s)) 2

end CompositionalNetwork
