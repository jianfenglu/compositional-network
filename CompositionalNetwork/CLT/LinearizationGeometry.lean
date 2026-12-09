module

public import CompositionalNetwork.ContinuumActualCharacteristic
import CompositionalNetwork.ContinuumTimeEstimatesAssembly
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform geometric estimates for both original profiles needed in C.3–C.5.
All bounds are on the actual data law and actual characteristic. -/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped NNReal ENNReal

private theorem depth_difference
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
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

omit [BorelSpace Z] in
/-- Depth variation of the actual forward (on the true forward data marginal)
and adjoint (on the original data law), with one common uniform constant. -/
theorem actual_profile_depth_difference
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ t : Icc (0 : ℝ) T,
      (∀ᵐ xy : X × Z ∂ρ, ∀ r : Depth, ‖p t r xy.1 xy.2‖ ≤ M) ∧
      (∀ r s : Depth, ∀ᵐ x ∂ρ.map Prod.fst,
        ‖z t r x - z t s x‖ ≤ C * |(r : ℝ) - (s : ℝ)|) ∧
      (∀ r s : Depth, ∀ᵐ xy : X × Z ∂ρ,
        ‖p t r xy.1 xy.2 - p t s xy.1 xy.2‖ ≤ C * |(r : ℝ) - (s : ℝ)|) := by
  obtain ⟨R, S, hR, _, hData⟩ := ae_dataBounds_of_compact_support V hρ
  obtain ⟨ME, hEnvelope⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let M : ℝ := ME
  let Cz : ℝ := (K : ℝ) * (R * Real.exp (K : ℝ))
  let Cp : ℝ := (K : ℝ) * M
  have hM : 0 ≤ M := ME.coe_nonneg
  have hCz : 0 ≤ Cz := by dsimp [Cz]; positivity
  have hCp : 0 ≤ Cp := mul_nonneg K.coe_nonneg hM
  have hX : ∀ᵐ x ∂ρ.map Prod.fst, ‖V x‖ ≤ R :=
    (ae_map_iff measurable_fst.aemeasurable
      (isClosed_le V.continuous.norm continuous_const).measurableSet).mpr
        (hData.mono fun _ hg => hg.1)
  refine ⟨Cz + Cp, M, add_nonneg hCz hCp, hM, ?_⟩
  intro t
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
  obtain ⟨hzB, hpB⟩ := finiteSolution_profile_bounds h K hReg t t.property
  have hEnv : ∀ᵐ xy : X × Z ∂ρ, ∀ u : Depth, ‖p t u xy.1 xy.2‖ ≤ M :=
    hEnvelope _ _ hzB hpB
  refine ⟨hEnv, ?_, ?_⟩
  · intro r s
    filter_upwards [hX] with x hx
    let d (v : ℝ) :=
      if hv : v ∈ Icc (0 : ℝ) 1 then averagedResidual φ (μ t) ⟨v, hv⟩ (z t v x) else 0
    have hd : ∀ v ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => z t r x) (d v) (Icc 0 1) v := by
      intro v hv
      rw [show d v = _ from dif_pos hv]
      exact (h.forward t t.property).2 ⟨v, hv⟩ x
    have hB : ∀ v ∈ Icc (0 : ℝ) 1, ‖d v‖ ≤ Cz := by
      intro v hv
      rw [show d v = _ from dif_pos hv]
      unfold averagedResidual
      have hJ : ∀ᵐ γ : ParameterPath Θ ∂μ t,
          ‖φ (z t v x) (γ ⟨v, hv⟩)‖ ≤ (K : ℝ) * ‖z t v x‖ :=
        Eventually.of_forall fun γ => by
          simpa only [hReg.zero (γ ⟨v, hv⟩), sub_zero] using
            (hReg.state_lipschitz (γ ⟨v, hv⟩)).norm_sub_le (z t v x) 0
      have hC : ‖∫ γ : ParameterPath Θ, φ (z t v x) (γ ⟨v, hv⟩) ∂μ t‖ ≤ (K : ℝ) * ‖z t v x‖ :=
        by simpa using norm_integral_le_of_norm_le_const (μ := μ t) hJ
      refine hC.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      refine (hzB ⟨v, hv⟩ x).trans ?_
      have hKv : (K : ℝ) * v ≤ (K : ℝ) :=
        (mul_le_mul_of_nonneg_left hv.2 K.coe_nonneg).trans_eq (mul_one _)
      exact mul_le_mul hx (Real.exp_le_exp.mpr hKv) (Real.exp_nonneg _) hR
    exact (depth_difference (fun r => z t r x) d hd hB r s).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp) (abs_nonneg _))
  · intro r s
    filter_upwards [hEnv] with xy hxy
    let d (v : ℝ) :=
      if hv : v ∈ Icc (0 : ℝ) 1 then
        -(averagedStateJacobian φ (μ t) ⟨v, hv⟩ (z t v xy.1)).adjoint (p t v xy.1 xy.2)
      else 0
    have hd : ∀ v ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun v => p t v xy.1 xy.2) (d v) (Icc 0 1) v := by
      intro v hv
      rw [show d v = _ from dif_pos hv]
      exact (h.adjoint t t.property).2 ⟨v, hv⟩ xy.1 xy.2
    have hB : ∀ v ∈ Icc (0 : ℝ) 1, ‖d v‖ ≤ Cp := by
      intro v hv
      rw [show d v = _ from dif_pos hv, norm_neg]
      apply (ContinuousLinearMap.le_opNorm _ _).trans
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (continuumJacobian_norm_le φ (μ t) hReg.state_bound _ _)
        (hxy ⟨v, hv⟩) (norm_nonneg _) K.coe_nonneg
    exact (depth_difference (fun r => p t r xy.1 xy.2) d hd hB r s).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCz) (abs_nonneg _))

end CompositionalNetwork.CLT
