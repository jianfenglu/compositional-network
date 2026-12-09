module

public import CompositionalNetwork.CLT.LinearizationGeometry
public import CompositionalNetwork.CLT.RectangularAdjointAction
import CompositionalNetwork.ContinuumTimeEstimatesAssembly

/-! Actual derivative kernels for the data expectation in M and the first term of F. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ U E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Joint geometry of a physical derivative kernel before expectation over data. -/
structure ParameterReadoutGeometry {T : ℝ} (ρ : Measure (X × Z))
    (R : Icc (0 : ℝ) T → Depth × Θ → X × Z → U →L[ℝ] E) (B Ds Dt : ℝ≥0) : Prop where
  meas : ∀ t q, AEStronglyMeasurable (R t q) ρ
  norm_bound : ∀ t q, ∀ᵐ xy ∂ρ, ‖R t q xy‖ ≤ (B : ℝ)
  space_bound : ∀ t q r, ∀ᵐ xy ∂ρ, ‖R t q xy - R t r xy‖ ≤ (Ds : ℝ) * dist q r
  time_bound : ∀ t u q, ∀ᵐ xy ∂ρ, ‖R t q xy - R u q xy‖ ≤ (Dt : ℝ) * |(t : ℝ) - u|

set_option maxHeartbeats 1400000 in
/-- All three uniform operator controls are obtained from the actual
continuum trajectory, including unbounded initial labels. -/
theorem actual_hessianParameterReadout_geometry
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (k : Z × Θ → U →L[ℝ] (E →L[ℝ] Z)) (L : ℝ≥0) (hL : LipschitzWith L k)
    (Kb : ℝ≥0) (hKb : ∀ q, ‖k q‖ ≤ (Kb : ℝ))
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|) :
    ∃ B Ds Dt : ℝ≥0, ParameterReadoutGeometry ρ
      (fun (t : Icc (0 : ℝ) T) q xy => transposeApplication (k (z t q.1 xy.1, G t q.1 q.2)) (p t q.1 xy.1 xy.2))
      B Ds Dt := by
  obtain ⟨Dz, M, hDz, hM, hDepth⟩ := actual_profile_depth_difference hρ h K hReg
  obtain ⟨_, Tz, Tp, _, hTz, hTp, hTime⟩ := h.time_estimates hρ hReg
  let R (t : Icc (0 : ℝ) T) (q : Depth × Θ) (xy : X × Z) :=
    transposeApplication (k (z t q.1 xy.1, G t q.1 q.2)) (p t q.1 xy.1 xy.2)
  let Bs : ℝ≥0 := ⟨((L : ℝ) * (Dz + 2 * Cg)) * M + (Kb : ℝ) * Dz, by positivity⟩
  let Bt : ℝ≥0 := ⟨((L : ℝ) * (Tz + Bg)) * M + (Kb : ℝ) * Tp, by positivity⟩
  refine ⟨⟨(Kb : ℝ) * M, by positivity⟩, Bs, Bt, ?_, ?_, ?_, ?_⟩
  · intro t q
    letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
    obtain ⟨_, hpB⟩ := finiteSolution_profile_bounds h K hReg t t.property
    have hz := continuumForward_continuous_data (μ t) K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero (h.forward t t.property) q.1
    have hp := continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz
      hReg.parameter_lipschitz hReg.zero hReg.statePartial_state_lipschitz
      hReg.statePartial_parameter_lipschitz hReg.state_bound
      (h.forward t t.property) (h.adjoint t t.property) hpB q.1
    have hJ : Continuous (fun xy : X × Z => k (z t q.1 xy.1, G t q.1 q.2)) :=
      hL.continuous.comp ((hz.comp continuous_fst).prodMk continuous_const)
    exact (continuous_transposeApplication.comp (hJ.prodMk hp)).aestronglyMeasurable
  · intro t q
    filter_upwards [(hDepth t).1] with xy hB
    exact (norm_transposeApplication_le _ _).trans
      (mul_le_mul (hKb _) (hB q.1) (norm_nonneg _) Kb.coe_nonneg)
  · intro t q r
    have hZ := ae_of_ae_map measurable_fst.aemeasurable ((hDepth t).2.1 q.1 r.1)
    filter_upwards [hZ, (hDepth t).2.2 q.1 r.1, (hDepth t).1] with xy hz hp hB
    have h₁ : |(q.1 : ℝ) - r.1| ≤ dist q r := le_max_left (dist q.1 r.1) (dist q.2 r.2)
    have h₂ : ‖q.2 - r.2‖ ≤ dist q r := by rw [← dist_eq_norm q.2]; exact le_max_right _ _
    have hG : ‖G t q.1 q.2 - G t r.1 r.2‖ ≤ (2 * (Cg : ℝ)) * dist q r := by
      refine (hGS t q.1 r.1 q.2 r.2).trans ?_
      calc
        _ ≤ (dist q r + dist q r) * (Cg : ℝ) :=
          mul_le_mul_of_nonneg_right (add_le_add h₂ h₁) Cg.coe_nonneg
        _ = _ := by ring
    let x := (z t q.1 xy.1, G t q.1 q.2)
    let y := (z t r.1 xy.1, G t r.1 r.2)
    have hH₀ : ‖k x - k y‖ ≤ (L : ℝ) * ((Dz + 2 * Cg) * dist q r) := by
      have hh := hL.dist_le_mul x y
      rw [dist_eq_norm (k x), dist_eq_norm x] at hh
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      rw [Prod.norm_def]
      apply max_le
      · exact (hz.trans (mul_le_mul_of_nonneg_left h₁ hDz)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg)
      · exact hG.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDz) dist_nonneg)
    change ‖R t q xy - R t r xy‖ ≤ _
    refine (norm_transposeApplication_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ ((L : ℝ) * ((Dz + 2 * Cg) * dist q r)) * M + (Kb : ℝ) * (Dz * dist q r) :=
        add_le_add (mul_le_mul hH₀ (hB q.1) (norm_nonneg _) (by positivity))
          (mul_le_mul (hKb _) (hp.trans (mul_le_mul_of_nonneg_left h₁ hDz))
            (norm_nonneg _) Kb.coe_nonneg)
      _ = (Bs : ℝ) * dist q r := by dsimp [Bs]; ring
  · intro t u q
    filter_upwards [ρ.support_mem_ae, (hDepth t).1] with xy hs hB
    have hz := (hTime t t.property u u.property).2.1 q.1 xy.1
    have hp := (hTime t t.property u u.property).2.2 q.1 xy hs
    have hG := hGT t u q.1 q.2
    let x := (z t q.1 xy.1, G t q.1 q.2)
    let y := (z u q.1 xy.1, G u q.1 q.2)
    have hH₀ : ‖k x - k y‖ ≤ (L : ℝ) * ((Tz + Bg) * |(t : ℝ) - u|) := by
      have hh := hL.dist_le_mul x y
      rw [dist_eq_norm (k x), dist_eq_norm x] at hh
      apply hh.trans
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      rw [Prod.norm_def]
      apply max_le
      · exact hz.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right Bg.coe_nonneg) (abs_nonneg _))
      · exact hG.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hTz) (abs_nonneg _))
    change ‖R t q xy - R u q xy‖ ≤ _
    refine (norm_transposeApplication_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ ((L : ℝ) * ((Tz + Bg) * |(t : ℝ) - u|)) * M + (Kb : ℝ) * (Tp * |(t : ℝ) - u|) :=
        add_le_add (mul_le_mul hH₀ (hB q.1) (norm_nonneg _) (by positivity))
          (mul_le_mul (hKb _) hp (norm_nonneg _) Kb.coe_nonneg)
      _ = (Bt : ℝ) * |(t : ℝ) - u| := by dsimp [Bt]; ring

end CompositionalNetwork.CLT
