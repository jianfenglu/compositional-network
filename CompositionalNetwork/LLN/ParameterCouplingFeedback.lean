module

public import CompositionalNetwork.LLN.ParameterCouplingFiniteExpectations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The residual feedback driving the parameter coupling
This combines the squared finite/auxiliary errors, the genuine auxiliary
estimates and the outgoing-index shift before taking the two expectations.
A separate theorem derives the necessary difference envelopes from the
two coupled characteristic equations.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace

namespace CompositionalNetwork

section Feedback

variable {Ω D Z : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [NormedAddCommGroup Z]

/-- At one time and layer, the residuals sent to (163) are square errors
against the continuum fields at the incoming depth. Their outer expected
total is bounded using the actual alignments at both adjacent depths.
The data expectation is inside the initialization expectation. -/
theorem parameterCoupling_dataResidual_feedback
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] (ρ : Measure D) [IsProbabilityMeasure ρ]
    {L : ℕ} (hL : 0 < L) {A C₁ C₂ C₃ C₄ δ : ℝ}
    (hA : 0 ≤ A) (hc1 : 0 ≤ C₁) (hc2 : 0 ≤ C₂) (hc3 : 0 ≤ C₃) (hc4 : 0 ≤ C₄)
    (zf za pf pa : Ω → D → Z) (z p₀ p₁ : D → Z)
    (hJz : Integrable (fun od : Ω × D => ‖zf od.1 od.2 - z od.2‖ ^ 2) (ξ.prod ρ))
    (hJp : Integrable (fun od : Ω × D => ‖pf od.1 od.2 - p₀ od.2‖ ^ 2) (ξ.prod ρ))
    (hData : ∀ᵐ d ∂ρ,
      Integrable (fun ω => ‖zf ω d - za ω d‖ ^ 2) ξ ∧
      Integrable (fun ω => ‖za ω d - z d‖ ^ 2) ξ ∧
      Integrable (fun ω => ‖zf ω d - z d‖ ^ 2) ξ ∧
      Integrable (fun ω => ‖pf ω d - pa ω d‖ ^ 2) ξ ∧
      Integrable (fun ω => ‖pa ω d - p₁ d‖ ^ 2) ξ ∧
      Integrable (fun ω => ‖pf ω d - p₁ d‖ ^ 2) ξ ∧
      Integrable (fun ω => ‖pf ω d - p₀ d‖ ^ 2) ξ ∧
      (∫ ω, ‖zf ω d - za ω d‖ ^ 2 ∂ξ) ≤ C₁ * A ∧
      (∫ ω, ‖za ω d - z d‖ ^ 2 ∂ξ) ≤ C₂ / (L : ℝ) ∧
      (∫ ω, ‖pf ω d - pa ω d‖ ^ 2 ∂ξ) ≤ C₃ * A ∧
      (∫ ω, ‖pa ω d - p₁ d‖ ^ 2 ∂ξ) ≤ C₄ / (L : ℝ) ∧
      ‖p₁ d - p₀ d‖ ≤ δ / (L : ℝ)) :
    let D₀ := 2 * (C₁ + C₂) + 4 * (C₃ + C₄) + 2 * δ ^ 2
    (∫ ω, (∫ d, ‖zf ω d - z d‖ ^ 2 ∂ρ) ∂ξ) +
      (∫ ω, (∫ d, ‖pf ω d - p₀ d‖ ^ 2 ∂ρ) ∂ξ) ≤ D₀ * (A + 1 / (L : ℝ)) := by
  intro D₀
  have hLr : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hε : 0 ≤ 1 / (L : ℝ) := div_nonneg zero_le_one hLr.le
  have hRelax (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
      2 * (C * A + D / (L : ℝ)) ≤ (2 * (C + D)) * (A + 1 / (L : ℝ)) := by
    rw [show D / (L : ℝ) = D * (1 / (L : ℝ)) by ring]
    nlinarith only [mul_nonneg hC hε, mul_nonneg hD hA]
  have hZ (d : D)
      (h₁ : Integrable (fun ω => ‖zf ω d - za ω d‖ ^ 2) ξ)
      (h₂ : Integrable (fun ω => ‖za ω d - z d‖ ^ 2) ξ)
      (h₃ : Integrable (fun ω => ‖zf ω d - z d‖ ^ 2) ξ)
      (h₄ : (∫ ω, ‖zf ω d - za ω d‖ ^ 2 ∂ξ) ≤ C₁ * A)
      (h₅ : (∫ ω, ‖za ω d - z d‖ ^ 2 ∂ξ) ≤ C₂ / (L : ℝ)) :
      (∫ ω, ‖zf ω d - z d‖ ^ 2 ∂ξ) ≤ (2 * (C₁ + C₂)) * (A + 1 / (L : ℝ)) :=
    (parameterCoupling_sq_error_integral_split ξ (fun ω => zf ω d) (fun ω => za ω d) (fun _ => z d)
      h₃ h₁ h₂).trans ((mul_le_mul_of_nonneg_left (add_le_add h₄ h₅) (by positivity)).trans
        (hRelax C₁ C₂ hc1 hc2))
  have hP (d : D)
      (h₁ : Integrable (fun ω => ‖pf ω d - pa ω d‖ ^ 2) ξ)
      (h₂ : Integrable (fun ω => ‖pa ω d - p₁ d‖ ^ 2) ξ)
      (h₃ : Integrable (fun ω => ‖pf ω d - p₁ d‖ ^ 2) ξ)
      (h₄ : Integrable (fun ω => ‖pf ω d - p₀ d‖ ^ 2) ξ)
      (h₅ : (∫ ω, ‖pf ω d - pa ω d‖ ^ 2 ∂ξ) ≤ C₃ * A)
      (h₆ : (∫ ω, ‖pa ω d - p₁ d‖ ^ 2 ∂ξ) ≤ C₄ / (L : ℝ))
      (h₇ : ‖p₁ d - p₀ d‖ ≤ δ / (L : ℝ)) :
      (∫ ω, ‖pf ω d - p₀ d‖ ^ 2 ∂ξ) ≤ (2 * (2 * (C₃ + C₄) + δ ^ 2)) * (A + 1 / (L : ℝ)) := by
    have hP' :=
      (parameterCoupling_sq_error_integral_split ξ (fun ω => pf ω d) (fun ω => pa ω d)
        (fun _ => p₁ d) h₃ h₁ h₂).trans
        ((mul_le_mul_of_nonneg_left (add_le_add h₅ h₆) (by positivity)).trans
          (hRelax C₃ C₄ hc3 hc4))
    exact parameterCoupling_adjoint_indexShift ξ hL hA (fun ω => pf ω d) (p₀ d) (p₁ d)
      h₄ h₃ h₇ hP'
  have hZa : ∀ᵐ d ∂ρ,
      (∫ ω, ‖zf ω d - z d‖ ^ 2 ∂ξ) ≤ (2 * (C₁ + C₂)) * (A + 1 / (L : ℝ)) := by
    filter_upwards [hData] with d ⟨a,b,c,_,_,_,_,e,f,_,_,_⟩
    exact hZ d a b c e f
  have hPa : ∀ᵐ d ∂ρ,
      (∫ ω, ‖pf ω d - p₀ d‖ ^ 2 ∂ξ) ≤ (2 * (2 * (C₃ + C₄) + δ ^ 2)) * (A + 1 / (L : ℝ)) := by
    filter_upwards [hData] with d ⟨_,_,_,a,b,c,d',_,_,e,f,i⟩
    exact hP d a b c d' e f i
  have hIZ := parameterCoupling_outer_expectation_le ξ ρ (F := fun ω d => ‖zf ω d - z d‖ ^ 2) hJz hZa
  have hIP := parameterCoupling_outer_expectation_le ξ ρ (F := fun ω d => ‖pf ω d - p₀ d‖ ^ 2) hJp hPa
  exact (add_le_add hIZ hIP).trans_eq (by unfold D₀; ring)

end Feedback

section PathEnvelope

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two actual parameter flows started at the same labels. A uniform
velocity cap yields the needed uniform difference bound and the
B.4 Grönwall theorem applies to the original layer difference. -/
theorem parameterCoupling_of_bounded_training_trajectories
    (ξ : Measure Ω) [IsProbabilityMeasure ξ] (L : ℕ) (hL : 0 < L)
    {T C D B : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (θf θa vf va : ℝ → Fin L → Ω → E) (Rz Rp : ℝ → Fin L → Ω → ℝ)
    (hθf : ∀ t ∈ Icc 0 T, ∀ j, AEStronglyMeasurable (θf t j) ξ)
    (hθa : ∀ t ∈ Icc 0 T, ∀ j, AEStronglyMeasurable (θa t j) ξ)
    (hvf : ∀ t ∈ Icc 0 T, ∀ j, AEStronglyMeasurable (vf t j) ξ)
    (hva : ∀ t ∈ Icc 0 T, ∀ j, AEStronglyMeasurable (va t j) ξ)
    (hPath : ∀ᵐ ω ∂ξ, ∀ j,
      θf 0 j ω = θa 0 j ω ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun u => θf u j ω) (vf t j ω) (Icc 0 T) t ∧
        HasDerivWithinAt (fun u => θa u j ω) (va t j ω) (Icc 0 T) t ∧
        ‖vf t j ω‖ ≤ B ∧ ‖va t j ω‖ ≤ B)
    (hRI : ∀ t ∈ Ioo 0 T, ∀ j, Integrable (Rz t j) ξ ∧ Integrable (Rp t j) ξ)
    (hVel : ∀ t ∈ Ioo 0 T, ∀ j, ∀ᵐ ω ∂ξ,
      0 ≤ Rz t j ω ∧ 0 ≤ Rp t j ω ∧
      ‖vf t j ω - va t j ω‖ ≤ C *
        (‖θf t j ω - θa t j ω‖ + Real.sqrt (Rz t j ω) + Real.sqrt (Rp t j ω)))
    (hResid : ∀ t ∈ Ioo 0 T, ∀ j,
      (∫ ω, Rz t j ω ∂ξ) + (∫ ω, Rp t j ω ∂ξ) ≤ D *
        (parameterCouplingError ξ L (fun t j ω => θf t j ω - θa t j ω) t + 1 / (L : ℝ)))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    parameterCouplingError ξ L (fun t j ω => θf t j ω - θa t j ω) t ≤
      (Real.exp ((C * (4 + D)) * T) - 1) / (L : ℝ) := by
  have hPath' : ∀ᵐ ω ∂ξ, ∀ (j : Fin L) t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun u => θf u j ω - θa u j ω) (vf t j ω - va t j ω) (Icc 0 T) t ∧
      ‖θf t j ω - θa t j ω‖ ≤ (B + B) * T ∧ ‖vf t j ω - va t j ω‖ ≤ B + B := by
    filter_upwards [hPath] with ω hw
    intro j t ht
    have hD (u : ℝ) (hu : u ∈ Icc 0 T) :=
      ((hw j).2 u hu).1.sub ((hw j).2 u hu).2.1
    have hV (u : ℝ) (hu : u ∈ Icc 0 T) :
        ‖vf u j ω - va u j ω‖ ≤ B + B :=
      (norm_sub_le _ _).trans (add_le_add ((hw j).2 u hu).2.2.1 ((hw j).2 u hu).2.2.2)
    have hM :=
      (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hD hV ⟨le_rfl, hT⟩ ht
    change ‖(θf t j ω - θa t j ω) - (θf 0 j ω - θa 0 j ω)‖ ≤ (B + B) * ‖t - 0‖ at hM
    simp only [(hw j).1, sub_self, sub_zero, Real.norm_of_nonneg ht.1] at hM
    exact ⟨hD t ht, hM.trans (mul_le_mul_of_nonneg_left ht.2 (add_nonneg hB hB)), hV t ht⟩
  exact parameterCouplingError_le_inv_depth ξ L hL hT hC hD
    (mul_nonneg (add_nonneg hB hB) hT) (fun t j ω => θf t j ω - θa t j ω)
    (fun t j ω => vf t j ω - va t j ω) Rz Rp
    (fun t ht j => (hθf t ht j).sub (hθa t ht j))
    (fun t ht j => (hvf t ht j).sub (hva t ht j))
    (hPath.mono (fun _ hω j => sub_eq_zero.mpr (hω j).1)) hPath' hRI hVel hResid t ht

end PathEnvelope

end CompositionalNetwork
