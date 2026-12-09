module

public import CompositionalNetwork.CLT.PhysicalDataReadout
public import CompositionalNetwork.CLT.SecondPartialCorrespondence
import CompositionalNetwork.CLT.DataKernel

/-! The genuine pointwise matrix M of (45), before the bounded-label and
parameter-Hilbert realizations of the response. -/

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

noncomputable def parameterParameterPartial (φ : Z → Θ → Z) (q : Z × Θ) :
    Θ →L[ℝ] (Θ →L[ℝ] Z) :=
  fderiv ℝ (continuumParameterPartial φ q.1) q.2

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] in
theorem lipschitz_parameterParameterPartial (φ : Z → Θ → Z) (K₃ : ℝ≥0)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hB : JointThirdBound φ K₃) :
    ∃ B : ℝ≥0, LipschitzWith B (parameterParameterPartial φ) := by
  obtain ⟨B, hB⟩ := lipschitz_restrictSecond φ K₃ h₃ hB
    (ContinuousLinearMap.inr ℝ Z Θ) (ContinuousLinearMap.inr ℝ Z Θ)
  refine ⟨B, ?_⟩
  have he : parameterParameterPartial φ = fun x =>
    restrictSecond (ContinuousLinearMap.inr ℝ Z Θ) (ContinuousLinearMap.inr ℝ Z Θ)
      (jointSecond φ x) := by
    funext q
    exact parameterParameterSecond_eq (h₃.of_le (by decide)) q.1 q.2
  rw [he]
  exact hB

set_option maxHeartbeats 1200000 in
/-- The actual matrix in (45), uniformly continuous in depth and label and
uniformly Lipschitz in training time on the entire label space. -/
theorem exists_actual_parameterVariation
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K K₃ : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hSecond : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ))
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|) :
    ∃ (M : Icc (0 : ℝ) T → Depth × Θ → Θ →L[ℝ] Θ) (B Ds Dt : ℝ≥0),
      (∀ (t : Icc (0 : ℝ) T) (s : Depth) (a v : Θ),
        M t (s, a) v = -∫ xy, (parameterParameterPartial φ (z t s xy.1, G t s a) v).adjoint
          (p t s xy.1 xy.2) ∂ρ) ∧
      (∀ t q, ‖M t q‖ ≤ (B : ℝ)) ∧
      (∀ t, LipschitzWith Ds (M t)) ∧
      (∀ t u q, ‖M t q - M u q‖ ≤ (Dt : ℝ) * |(t : ℝ) - u|) := by
  obtain ⟨L, hL⟩ := lipschitz_parameterParameterPartial φ K₃ h₃ hK₃
  obtain ⟨B, Ds, Dt, hR⟩ := actual_hessianParameterReadout_geometry hρ h K hReg
    (parameterParameterPartial φ) L hL K hSecond G Bg Cg hGS hGT
  obtain ⟨J, hJ, hB, hS, hT'⟩ := exists_parameterReadout_of_geometry ρ _ B Ds Dt hR (constantDataL2 ρ)
  let M (t : Icc (0 : ℝ) T) (q : Depth × Θ) := -J t q
  let W : Θ →L[ℝ] Lp Θ 2 ρ := constantDataL2 ρ
  refine ⟨M, B * ‖W‖₊, Ds * ‖W‖₊, Dt * ‖W‖₊, ?_, ?_, ?_, ?_⟩
  · intro t s a v
    change -J t (s, a) v = _
    rw [hJ]
    congr 1
    apply integral_congr_ae
    filter_upwards [constantDataL2_ae_apply ρ v] with xy hx
    rw [hx, transposeApplication_apply]
  · intro t q
    change ‖-J t q‖ ≤ _
    rw [norm_neg, NNReal.coe_mul, coe_nnnorm]
    exact hB t q
  · intro t
    apply LipschitzWith.of_dist_le_mul (f := M t)
    intro q r
    have hh := (hS t).dist_le_mul q r
    change dist (-J t q) (-J t r) ≤ _
    simpa only [dist_neg_neg] using hh
  · intro t u q
    change ‖-J t q - -J u q‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev, NNReal.coe_mul, coe_nnnorm]
    exact hT' t u q

end CompositionalNetwork.CLT
