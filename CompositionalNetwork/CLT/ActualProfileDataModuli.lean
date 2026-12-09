import CompositionalNetwork.ContinuumActualCharacteristic
import CompositionalNetwork.LLN.DepthODEBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform actual continuum state and data-adjoint moduli used in C.1. -/
namespace CompositionalNetwork
open MeasureTheory Filter Set
open scoped NNReal

private theorem norm_sub_le_of_bounded_depth_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f d : ℝ → E) {B : ℝ}
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (d u) (Icc 0 1) u)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, ‖d u‖ ≤ B) (r s : Depth) :
    ‖f r - f s‖ ≤ B * |(r : ℝ) - (s : ℝ)| := by
  have hOrd (a b : Depth) (hab : a ≤ b) : ‖f b - f a‖ ≤ B * ((b : ℝ) - a) := by
    have hsub : Icc (a : ℝ) (b : ℝ) ⊆ Icc (0 : ℝ) 1 :=
      fun x hx => ⟨a.property.1.trans hx.1, hx.2.trans b.property.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x hx => (hf x (hsub hx)).mono hsub)
      (fun x hx => hB x (hsub (Ico_subset_Icc_self hx))) b ⟨hab, le_rfl⟩
  rcases le_total r s with hrs | hsr
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr (show (r : ℝ) ≤ (s : ℝ) from hrs)), neg_sub]
    exact hOrd r s hrs
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (r : ℝ) from hsr))]
    exact hOrd s r hsr

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

omit [BorelSpace Z] in
/-- A single deterministic bound for the actual (6) and (7) profiles
over all times and depths, in the correct underlying data laws. -/
theorem FiniteContinuumPathLawSolution.data_profiles_depth_time_moduli
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ CZ CP M : ℝ, 0 ≤ CZ ∧ 0 ≤ CP ∧ 0 ≤ M ∧
      ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ s r : Depth,
        (∀ᵐ x ∂ρ.map Prod.fst, ‖z t s x - z t' r x‖ ≤ CZ*(|t-t'|+|(s:ℝ)-(r:ℝ)|)) ∧
        (∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2 - p t' r xy.1 xy.2‖ ≤ CP*(|t-t'|+|(s:ℝ)-(r:ℝ)|)
          ∧ ‖p t s xy.1 xy.2‖ ≤ M) := by
  obtain ⟨R, _, hR, _, hData⟩ := ae_dataBounds_of_compact_support V hρ
  obtain ⟨M, hM⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  obtain ⟨_, CtZ, CtP, _, hCtZ, hCtP, hTime⟩ := h.time_estimates hρ hReg
  have hV : ∀ᵐ x ∂ρ.map Prod.fst, ‖V x‖ ≤ R :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_le V.continuous.norm.measurable measurable_const)).2
      (hData.mono fun _ hx => hx.1)
  let CsZ := (K : ℝ) * (Real.exp K * R)
  let CsP := (K : ℝ) * (M : ℝ)
  have hCsZ : 0 ≤ CsZ := by dsimp [CsZ]; positivity
  have hCsP : 0 ≤ CsP := by dsimp [CsP]; positivity
  let DZ := max CsZ CtZ
  let DP := max CsP CtP
  refine ⟨DZ, DP, M, hCsZ.trans (le_max_left _ _), hCsP.trans (le_max_left _ _), M.coe_nonneg, ?_⟩
  intro t ht t' ht' s r
  let δt := |t-t'|
  let δs := |(s:ℝ)-(r:ℝ)|
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
  obtain ⟨hzB, hpB⟩ := finiteSolution_profile_bounds h K hReg t ht
  have hQ (u : Depth) (x : Z) : ‖averagedResidual φ (μ t) u x‖ ≤ (K : ℝ) * ‖x‖ := by
    unfold averagedResidual
    have hx : ∀ᵐ γ : ParameterPath Θ ∂μ t, ‖φ x (γ u)‖ ≤ (K : ℝ) * ‖x‖ :=
      Eventually.of_forall fun γ => by
        simpa only [hReg.zero (γ u), sub_zero] using (hReg.state_lipschitz (γ u)).norm_sub_le x 0
    simpa using norm_integral_le_of_norm_le_const hx
  constructor
  · filter_upwards [hV] with x hx
    let d (v : ℝ) :=
      if hv : v ∈ Icc (0 : ℝ) 1 then averagedResidual φ (μ t) ⟨v, hv⟩ (z t v x) else 0
    have hZs : ‖z t s x - z t r x‖ ≤ CsZ * δs := by
      apply norm_sub_le_of_bounded_depth_derivative (fun v => z t v x) d ?_ ?_ s r
      · intro v hv
        rw [show d v = _ from dif_pos hv]
        exact (h.forward t ht).2 ⟨v,hv⟩ x
      · intro v hv
        rw [show d v = _ from dif_pos hv]
        apply (hQ ⟨v,hv⟩ _).trans
        apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
        have hExp : Real.exp (K*v) ≤ Real.exp K :=
          Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hv.2 K.coe_nonneg).trans_eq (mul_one _))
        exact ((hzB ⟨v,hv⟩ x).trans (mul_le_mul hx hExp (Real.exp_nonneg _) hR)).trans_eq (mul_comm _ _)
    have hZt : ‖z t r x - z t' r x‖ ≤ CtZ * δt := (hTime t ht t' ht').2.1 r x
    apply (norm_sub_le_norm_sub_add_norm_sub _ (z t r x) _).trans
    apply (add_le_add (hZs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      (hZt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))).trans_eq
    change DZ * δs + DZ * δt = DZ * (δt + δs)
    ring
  · filter_upwards [hM (z t) (p t) hzB hpB, ρ.support_mem_ae] with xy hx hxy
    refine ⟨?_, hx s⟩
    let d (v : ℝ) := if hv : v ∈ Icc (0 : ℝ) 1 then
      -(averagedStateJacobian φ (μ t) ⟨v, hv⟩ (z t v xy.1)).adjoint (p t v xy.1 xy.2) else 0
    have hPs : ‖p t s xy.1 xy.2 - p t r xy.1 xy.2‖ ≤ CsP * δs := by
      apply norm_sub_le_of_bounded_depth_derivative (fun v => p t v xy.1 xy.2) d ?_ ?_ s r
      · intro v hv
        rw [show d v = _ from dif_pos hv]
        exact (h.adjoint t ht).2 ⟨v,hv⟩ xy.1 xy.2
      · intro v hv
        rw [show d v = _ from dif_pos hv, norm_neg]
        apply (ContinuousLinearMap.le_opNorm _ _).trans
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul (continuumJacobian_norm_le φ (μ t) hReg.state_bound ⟨v,hv⟩ _)
          (hx ⟨v,hv⟩) (norm_nonneg _) K.coe_nonneg
    have hPt : ‖p t r xy.1 xy.2 - p t' r xy.1 xy.2‖ ≤ CtP * δt :=
      (hTime t ht t' ht').2.2 r xy hxy
    apply (norm_sub_le_norm_sub_add_norm_sub _ (p t r xy.1 xy.2) _).trans
    apply (add_le_add (hPs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      (hPt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))).trans_eq
    change DP * δs + DP * δt = DP * (δt + δs)
    ring

end CompositionalNetwork
