module

public import CompositionalNetwork.CLT.PhysicalDataReadout

/-! The integrated (D_Θ\phi^\top h)-term in the genuine F readout. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

set_option maxHeartbeats 1300000 in
theorem exists_actual_firstParameterReadout
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|) :
    ∃ (FP : Icc (0 : ℝ) T → Depth × Θ → Lp Z 2 ρ →L[ℝ] Θ) (B Ds Dt : ℝ≥0),
      (∀ (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) (v : Lp Z 2 ρ),
        FP t (s, a) v = ∫ xy,
          (continuumParameterPartial φ (z t s xy.1) (G t s a)).adjoint (v xy) ∂ρ) ∧
      (∀ t q, ‖FP t q‖ ≤ (B : ℝ)) ∧
      (∀ t, LipschitzWith Ds (FP t)) ∧
      (∀ t u q, ‖FP t q - FP u q‖ ≤ (Dt : ℝ) * |(t : ℝ) - u|) := by
  obtain ⟨Dz, _, hDz, _, hDepth⟩ := actual_profile_depth_difference hρ h K hReg
  obtain ⟨_, Tz, _, _, hTz, _, hTime⟩ := h.time_estimates hρ hReg
  let J₀ (t : Icc (0 : ℝ) T) (q : Depth × Θ) (xy : X × Z) :=
    continuumParameterPartial φ (z t q.1 xy.1) (G t q.1 q.2)
  let R (t : Icc (0 : ℝ) T) (q : Depth × Θ) (xy : X × Z) := (J₀ t q xy).adjoint
  let Ds : ℝ≥0 := ⟨(K : ℝ) * (Dz + 2 * Cg), by positivity⟩
  let Dt : ℝ≥0 := ⟨(K : ℝ) * (Tz + Bg), by positivity⟩
  have hR : ParameterReadoutGeometry ρ R K Ds Dt := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t q
      letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
      have hz := continuumForward_continuous_data (μ t) K hReg.state_lipschitz
        hReg.parameter_lipschitz hReg.zero (h.forward t t.property) q.1
      have hJ : Continuous (J₀ t q) := hReg.parameterPartial_continuous.comp
        ((hz.comp continuous_fst).prodMk continuous_const)
      exact (ContinuousLinearMap.adjoint.continuous.comp hJ).aestronglyMeasurable
    · intro t q
      apply Eventually.of_forall
      intro xy
      change ‖(J₀ t q xy).adjoint‖ ≤ (K : ℝ)
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact hReg.parameter_bound _ _
    · intro t q r
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ((hDepth t).2.1 q.1 r.1)] with xy hz
      have h₁ : |(q.1 : ℝ) - r.1| ≤ dist q r := le_max_left (dist q.1 r.1) (dist q.2 r.2)
      have h₂ : ‖q.2 - r.2‖ ≤ dist q r := by rw [← dist_eq_norm q.2]; exact le_max_right _ _
      have hG : ‖G t q.1 q.2 - G t r.1 r.2‖ ≤ (2 * (Cg : ℝ)) * dist q r := by
        refine (hGS t q.1 r.1 q.2 r.2).trans ?_
        calc
          _ ≤ (dist q r + dist q r) * (Cg : ℝ) :=
            mul_le_mul_of_nonneg_right (add_le_add h₂ h₁) Cg.coe_nonneg
          _ = _ := by ring
      change ‖(J₀ t q xy).adjoint - (J₀ t r xy).adjoint‖ ≤ _
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      refine (hReg.norm_parameterPartial_sub_le _ _ _ _).trans ?_
      calc
        _ ≤ (K : ℝ) * (Dz * dist q r + (2 * Cg) * dist q r) := mul_le_mul_of_nonneg_left
          (add_le_add (hz.trans (mul_le_mul_of_nonneg_left h₁ hDz)) hG) K.coe_nonneg
        _ = (Ds : ℝ) * dist q r := by dsimp [Ds]; ring
    · intro t u q
      apply Eventually.of_forall
      intro xy
      change ‖(J₀ t q xy).adjoint - (J₀ u q xy).adjoint‖ ≤ _
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      refine (hReg.norm_parameterPartial_sub_le _ _ _ _).trans ?_
      calc
        _ ≤ (K : ℝ) * (Tz * |(t : ℝ) - u| + (Bg : ℝ) * |(t : ℝ) - u|) :=
          mul_le_mul_of_nonneg_left (add_le_add ((hTime t t.property u u.property).2.1 q.1 xy.1)
            (hGT t u q.1 q.2)) K.coe_nonneg
        _ = (Dt : ℝ) * |(t : ℝ) - u| := by dsimp [Dt]; ring
  let W : Lp Z 2 ρ →L[ℝ] Lp Z 2 ρ := ContinuousLinearMap.id ℝ _
  obtain ⟨J, hJ, hB, hS, hT'⟩ := exists_parameterReadout_of_geometry ρ R K Ds Dt hR W
  refine ⟨J, K * ‖W‖₊, Ds * ‖W‖₊, Dt * ‖W‖₊, ?_, ?_, hS, ?_⟩
  · intro t s a v
    exact hJ t (s, a) v
  · intro t q
    rw [NNReal.coe_mul, coe_nnnorm]
    exact hB t q
  · intro t u q
    rw [NNReal.coe_mul, coe_nnnorm]
    exact hT' t u q

end CompositionalNetwork.CLT
