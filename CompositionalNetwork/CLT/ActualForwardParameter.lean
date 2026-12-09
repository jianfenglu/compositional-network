module

public import CompositionalNetwork.CLT.LinearizationGeometry
public import CompositionalNetwork.CLT.ActualDepthKernel
import CompositionalNetwork.CLT.DataOperatorMeasurability

/-! The literal forward (C) coefficient under the paper's original
regularity, with uniform bounds on the entire parameter Hilbert space. -/

public section

namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- The actual limiting (44) forward parameter coefficient, already
integrated in depth as required to act on arbitrary L² classes. -/
theorem exists_actual_forwardParameterCoefficient
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K) :
    ∃ (G : ℝ → Depth → Θ → Θ)
      (B : ℝ≥0)
      (C : ResponsePath T (InitialParameterHilbert μ₀ →L[ℝ] DepthResponse (Lp Z 2 (ρ.map Prod.fst))))
      (J : Icc (0 : ℝ) T → Depth × Θ → Θ →L[ℝ] Lp Z 2 (ρ.map Prod.fst)),
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ s, depthMarginal (μ t) s = Measure.map (G t s) (depthMarginal μ₀ s)) ∧
      (∃ Bg Cg : ℝ≥0,
        (∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
          ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ)) ∧
        (∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
          ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|)) ∧
      (∀ t s a v, J t (s,a) v =ᵐ[ρ.map Prod.fst] fun x =>
        continuumParameterPartial φ (z t s x) (G t s a) v) ∧
      (∀ t, Continuous (J t)) ∧
      (∀ t, ‖C t‖ ≤ (K : ℝ)) ∧ LipschitzWith B C ∧
      (∀ (t : Icc (0 : ℝ) T) (u : InitialParameterHilbert μ₀) (s : Depth),
        C t u s = ∫ x in (fun q : Depth × Θ => (q.1 : ℝ)) ⁻¹' Ioc 0 (s : ℝ),
          J t x (u x) ∂initialDepthLabelLaw μ₀) := by
  obtain ⟨Bg, Cg, G, hBg, _, hG0, hGD, hGS, hGT, _, hGLaw⟩ :=
    h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨Dz, M, hDz, _, hDepth⟩ := actual_profile_depth_difference hρ h K hReg
  obtain ⟨_, Tz, _, _, hTz, _, hTime⟩ := h.time_estimates hρ hReg
  let ρx := ρ.map Prod.fst
  letI : IsProbabilityMeasure ρx := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  let J₀ (t : Icc (0 : ℝ) T) (q : Depth × Θ) (x : X) :=
    continuumParameterPartial φ (z t q.1 x) (G t q.1 q.2)
  have hJ₀ (t : Icc (0 : ℝ) T) (q : Depth × Θ) : AEStronglyMeasurable (J₀ t q) ρx := by
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
    apply Continuous.aestronglyMeasurable
    exact hReg.parameterPartial_continuous.comp
      ((continuumForward_continuous_data (μ t) K hReg.state_lipschitz
        hReg.parameter_lipschitz hReg.zero (h.forward t t.property) q.1).prodMk continuous_const)
  have hB₀ (t : Icc (0 : ℝ) T) (q : Depth × Θ) : ∀ᵐ x ∂ρx, ‖J₀ t q x‖ ≤ (K : ℝ) :=
    Eventually.of_forall fun x => hReg.parameter_bound _ _
  let J (t : Icc (0 : ℝ) T) (q : Depth × Θ) : Θ →L[ℝ] Lp Z 2 ρx :=
    dataKernelL2 ρx (J₀ t q) (hJ₀ t q) K.coe_nonneg (hB₀ t q)
  have hBound (t : Icc (0 : ℝ) T) (q : Depth × Θ) : ‖J t q‖ ≤ (K : ℝ) :=
    norm_dataKernelL2_le ρx _ _ _ _
  let L := Real.exp (Cg * T)
  let Lspace : ℝ≥0 := ⟨(K : ℝ) * (Dz + 2 * L), by dsimp [L]; positivity⟩
  have hJC (t : Icc (0 : ℝ) T) : Continuous (J t) := by
    apply (show LipschitzWith Lspace (J t) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul (f := J t)
    intro q v
    rw [dist_eq_norm (J t q)]
    apply norm_dataKernelL2_sub_le ρx _ _ _ _ K.coe_nonneg (by positivity) _ _
    filter_upwards [(hDepth t).2.1 q.1 v.1] with x hx
    have h₁ : |(q.1 : ℝ) - v.1| ≤ dist q v :=
      (le_max_left (dist q.1 v.1) (dist q.2 v.2))
    have h₂ : ‖q.2 - v.2‖ ≤ dist q v := by
      rw [← dist_eq_norm q.2]
      exact le_max_right _ _
    have hG := hGS t t.property q.1 v.1 q.2 v.2
    have hG' : ‖G t q.1 q.2 - G t v.1 v.2‖ ≤ (2 * L) * dist q v := by
      calc
        _ ≤ (‖q.2 - v.2‖ + |(q.1 : ℝ) - v.1|) * L := hG
        _ ≤ (dist q v + dist q v) * L := mul_le_mul_of_nonneg_right (add_le_add h₂ h₁) (Real.exp_nonneg _)
        _ = _ := by ring
    refine (hReg.norm_parameterPartial_sub_le _ _ _ _).trans ?_
    change (K : ℝ) * (‖z t q.1 x - z t v.1 x‖ + ‖G t q.1 q.2 - G t v.1 v.2‖) ≤ _
    rw [show (Lspace : ℝ) = (K : ℝ) * (Dz + 2 * L) from rfl, mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hx.trans (mul_le_mul_of_nonneg_left h₁ hDz)) hG') K.coe_nonneg
  let hJ (t : Icc (0 : ℝ) T) : AEStronglyMeasurable (J t) (initialDepthLabelLaw μ₀) :=
    continuous_l2DataOperator_aestronglyMeasurable (ρ := ρx) (hJC t)
  let B : ℝ≥0 := ⟨(K : ℝ) * (Tz + Bg), by positivity⟩
  have hJtime (t u : Icc (0 : ℝ) T) (q : Depth × Θ) :
      ‖J t q - J u q‖ ≤ (B : ℝ) * |(t : ℝ) - u| := by
    apply norm_dataKernelL2_sub_le ρx _ _ _ _ K.coe_nonneg (by positivity) _ _
    apply Eventually.of_forall
    intro x
    refine (hReg.norm_parameterPartial_sub_le _ _ _ _).trans ?_
    change (K : ℝ) * (‖z t q.1 x - z u q.1 x‖ + ‖G t q.1 q.2 - G u q.1 q.2‖) ≤ _
    rw [show (B : ℝ) = (K : ℝ) * (Tz + Bg) from rfl, mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((hTime t t.property u u.property).2.1 q.1 x) (hGT t t.property u u.property q.1 q.2)) K.coe_nonneg
  let hB (t : Icc (0 : ℝ) T) : ∀ᵐ q ∂initialDepthLabelLaw μ₀, ‖J t q‖ ≤ (K : ℝ) :=
    Eventually.of_forall (hBound t)
  let C₀ t := initialPrefixKernel μ₀ (J t) (hJ t) K.coe_nonneg (hB t)
  have hCL : LipschitzWith B C₀ :=
    lipschitz_initialPrefixKernel μ₀ J hJ K.coe_nonneg hB B
      (fun t u => Eventually.of_forall (hJtime t u))
  refine ⟨G, B, ⟨C₀, hCL.continuous⟩, J, hG0, hGD, fun t => hGLaw t t.property, ?_, ?_,
    hJC, ?_, hCL, ?_⟩
  · exact ⟨⟨Bg, hBg⟩, ⟨L, Real.exp_nonneg _⟩, fun t => hGS t t.property,
      fun t u => hGT t t.property u u.property⟩
  · intro t s a u
    exact dataKernelL2_ae_apply ρx _ _ _ _ _
  · intro t
    exact norm_initialPrefixKernel_le μ₀ _ _ _ _
  · intro t u s
    exact initialPrefixKernel_apply μ₀ _ _ _ _ _ _

end CompositionalNetwork.CLT
