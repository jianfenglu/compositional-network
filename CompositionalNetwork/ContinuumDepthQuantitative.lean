module

public import CompositionalNetwork.ContinuumLawUnique
public import CompositionalNetwork.ContinuumMoment

@[expose] public section

/-! # Actual depth regularity for the finite-horizon continuum law -/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal ENNReal

private theorem depth_lipschitz_of_within_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) {B : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc 0 1) s)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖f' s‖ ≤ B) (r s : Depth) :
    ‖f r - f s‖ ≤ B * |(r : ℝ) - (s : ℝ)| := by
  have hOrd (a b : Depth) (hab : a ≤ b) : ‖f b - f a‖ ≤ B * ((b : ℝ) - a) := by
    have hsub : Icc (a : ℝ) (b : ℝ) ⊆ Icc (0 : ℝ) 1 :=
      fun x hx => ⟨a.property.1.trans hx.1, hx.2.trans b.property.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hd x (hsub hx)).mono hsub)
      (fun x hx => hB x (hsub (Ico_subset_Icc_self hx))) b ⟨hab, le_rfl⟩
  rcases le_total r s with hrs | hsr
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr (show (r : ℝ) ≤ (s : ℝ) from hrs)), neg_sub]
    exact hOrd r s hrs
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (r : ℝ) from hsr))]
    exact hOrd s r hsr

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Uniform depth and velocity regularity of an exact finite continuum
solution under the manuscript block/data assumptions. This estimates
solutions of the original depth equations, not an interpolation. -/
theorem FiniteContinuumPathLawSolution.depthVelocity_Lipschitz
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ r s : Depth, ∀ a b : Θ,
      ‖continuumCoordinateVelocity ρ φ (z t) (p t) r a -
        continuumCoordinateVelocity ρ φ (z t) (p t) s b‖ ≤
        C * ‖a - b‖ + C * |(r : ℝ) - (s : ℝ)| := by
  obtain ⟨R, S, hR, _, hData⟩ := ae_dataBounds_of_compact_support V hρ
  obtain ⟨ME, hEnvelope⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let M : ℝ := ME
  let Kz := (K : ℝ) * (R * Real.exp (K : ℝ))
  let Kp := (K : ℝ) * M
  let C := M * K + (M * K * Kz + K * Kp)
  have hM : 0 ≤ M := ME.coe_nonneg
  have hKz : 0 ≤ Kz := by dsimp [Kz]; positivity
  have hKp : 0 ≤ Kp := mul_nonneg K.coe_nonneg hM
  have hCdepth : 0 ≤ M * K * Kz + K * Kp :=
    add_nonneg (mul_nonneg (mul_nonneg hM K.coe_nonneg) hKz) (mul_nonneg K.coe_nonneg hKp)
  refine ⟨C, add_nonneg (mul_nonneg hM K.coe_nonneg) hCdepth, ?_⟩
  intro t ht r s a b
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
  obtain ⟨hzB, hpB⟩ := finiteSolution_profile_bounds h K hReg t ht
  have hEnv : ∀ᵐ xy : X × Z ∂ρ, ∀ u : Depth, ‖p t u xy.1 xy.2‖ ≤ M :=
    hEnvelope _ _ hzB hpB
  have hP (u : Depth) : ∀ᵐ xy : X × Z ∂ρ, ‖p t u xy.1 xy.2‖ ≤ M :=
    hEnv.mono fun _ hxy => hxy u
  have hF (u : Depth) (x : Z) : ‖averagedResidual φ (μ t) u x‖ ≤ (K : ℝ) * ‖x‖ := by
    unfold averagedResidual
    have H : ∀ᵐ γ : ParameterPath Θ ∂(μ t), ‖φ x (γ u)‖ ≤ (K : ℝ) * ‖x‖ :=
      Eventually.of_forall fun γ => by
        simpa only [hReg.zero (γ u), sub_zero] using (hReg.state_lipschitz (γ u)).norm_sub_le x 0
    simpa using norm_integral_le_of_norm_le_const (μ := μ t) H
  have hJ (u : Depth) (x : Z) :
      ‖averagedStateJacobian φ (μ t) u x‖ ≤ (K : ℝ) := continuumJacobian_norm_le φ (μ t) hReg.state_bound u x
  have hZLip : ∀ᵐ xy : X × Z ∂ρ,
      ‖z t r xy.1 - z t s xy.1‖ ≤ Kz * |(r : ℝ) - (s : ℝ)| := by
    filter_upwards [hData] with xy hxy
    let d (v : ℝ) :=
      if hv : v ∈ Icc (0 : ℝ) 1 then averagedResidual φ (μ t) ⟨v, hv⟩ (z t v xy.1) else 0
    apply depth_lipschitz_of_within_derivative (fun v => z t v xy.1) d ?_ ?_ r s
    · intro v hv
      rw [show d v = _ from dif_pos hv]
      exact (h.forward t ht).2 ⟨v, hv⟩ xy.1
    · intro v hv
      rw [show d v = _ from dif_pos hv]
      exact (hF ⟨v, hv⟩ _).trans (mul_le_mul_of_nonneg_left
        ((hzB ⟨v, hv⟩ xy.1).trans (mul_le_mul hxy.1
          (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hv.2 K.coe_nonneg).trans_eq (mul_one _)))
          (Real.exp_nonneg _) hR)) K.coe_nonneg)
  have hPLip : ∀ᵐ xy : X × Z ∂ρ,
      ‖p t r xy.1 xy.2 - p t s xy.1 xy.2‖ ≤ Kp * |(r : ℝ) - (s : ℝ)| := by
    filter_upwards [hEnv] with xy hxy
    let d (v : ℝ) :=
      if hv : v ∈ Icc (0 : ℝ) 1 then
        -(averagedStateJacobian φ (μ t) ⟨v, hv⟩ (z t v xy.1)).adjoint (p t v xy.1 xy.2)
      else 0
    apply depth_lipschitz_of_within_derivative (fun v => p t v xy.1 xy.2) d ?_ ?_ r s
    · intro v hv
      rw [show d v = _ from dif_pos hv]
      exact (h.adjoint t ht).2 ⟨v, hv⟩ xy.1 xy.2
    · intro v hv
      rw [show d v = _ from dif_pos hv, norm_neg]
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (hJ ⟨v, hv⟩ _) (hxy ⟨v, hv⟩) (norm_nonneg _) K.coe_nonneg
  obtain ⟨hMeas, _, _, _⟩ := continuumVelocity_profile_controls (ρ := ρ) (μ t) φ K
    hReg.state_lipschitz hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
    hReg.statePartial_parameter_lipschitz hReg.state_bound hReg.parameterPartial_continuous
    hReg.parameter_bound hReg.norm_parameterPartial_sub_le (h.forward t ht)
    (h.adjoint t ht) hpB hEnv
  exact (norm_continuumCoordinateVelocity_sub_le (ρ := ρ) φ (z t) (p t)
    K.coe_nonneg K.coe_nonneg hReg.parameter_bound hReg.norm_parameterPartial_sub_le
    hMeas hP r s hZLip hPLip a b).trans
    (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCdepth) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hM K.coe_nonneg)) (abs_nonneg _)))

end CompositionalNetwork
