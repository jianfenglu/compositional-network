module

public import CompositionalNetwork.CLT.ActualMixedParameterReadout
public import CompositionalNetwork.CLT.ActualFirstParameterReadout

/-! The original F from (46), with independent perturbations of the two
actual Hilbert data paths and the same original characteristic. -/

public section
namespace CompositionalNetwork.CLT

open Set MeasureTheory Filter
open scoped ENNReal NNReal

section Two
variable {U V E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem coprod_norm_le (A : U →L[ℝ] E) (B : V →L[ℝ] E) :
    ‖A.coprod B‖ ≤ ‖A‖ + ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  change ‖A x.1 + B x.2‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ ‖A‖ * ‖x‖ + ‖B‖ * ‖x‖ := add_le_add
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _)))
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _)))
    _ = _ := by ring

private theorem coprod_norm_sub_le
    (A A' : U →L[ℝ] E) (B B' : V →L[ℝ] E) :
    ‖A.coprod B - A'.coprod B'‖ ≤ ‖A - A'‖ + ‖B - B'‖ := by
  have h : A.coprod B - A'.coprod B' = (A - A').coprod (B - B') := by
    apply ContinuousLinearMap.ext
    intro x
    change (A x.1 + B x.2) - (A' x.1 + B' x.2) =
      (A x.1 - A' x.1) + (B x.2 - B' x.2)
    abel
  rw [h]
  exact coprod_norm_le _ _

private theorem neg_coprod_norm_le (A : U →L[ℝ] E) (B : V →L[ℝ] E) :
    ‖-(A.coprod B)‖ ≤ ‖A‖ + ‖B‖ := by
  rw [norm_neg]
  exact coprod_norm_le _ _

private theorem neg_coprod_norm_sub_le
    (A A' : U →L[ℝ] E) (B B' : V →L[ℝ] E) :
    ‖-(A.coprod B) - -(A'.coprod B')‖ ≤ ‖A - A'‖ + ‖B - B'‖ := by
  rw [neg_sub_neg, norm_sub_rev]
  exact coprod_norm_sub_le _ _ _ _

private theorem neg_coprod_dist_le
    (A A' : U →L[ℝ] E) (B B' : V →L[ℝ] E) :
    dist (-(A.coprod B)) (-(A'.coprod B')) ≤ ‖A - A'‖ + ‖B - B'‖ := by
  rw [dist_eq_norm (-(A.coprod B))]
  exact neg_coprod_norm_sub_le _ _ _ _

end Two

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

set_option maxHeartbeats 1500000 in
theorem exists_actual_parameterForcing
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (K K₃ : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hMixed : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ))
    (G : ℝ → Depth → Θ → Θ) (Bg Cg : ℝ≥0)
    (hGS : ∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
      ‖G t r a - G t s b‖ ≤ (‖a - b‖ + |(r : ℝ) - s|) * (Cg : ℝ))
    (hGT : ∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
      ‖G t s a - G u s a‖ ≤ (Bg : ℝ) * |(t : ℝ) - u|) :
    ∃ (F : Icc (0 : ℝ) T → Depth × Θ → (Lp Z 2 (ρ.map Prod.fst) × Lp Z 2 ρ) →L[ℝ] Θ)
        (B Ds Dt : ℝ≥0),
      (∀ (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) (g : Lp Z 2 (ρ.map Prod.fst)) (v : Lp Z 2 ρ),
        F t (s, a) (g, v) = -((∫ xy,
          (stateParameterPartial φ (z t s xy.1, G t s a) (g xy.1)).adjoint
            (p t s xy.1 xy.2) ∂ρ) +
          (∫ xy, (continuumParameterPartial φ (z t s xy.1) (G t s a)).adjoint (v xy) ∂ρ))) ∧
      (∀ t q, ‖F t q‖ ≤ (B : ℝ)) ∧
      (∀ t, LipschitzWith Ds (F t)) ∧
      (∀ t u q, ‖F t q - F u q‖ ≤ (Dt : ℝ) * |(t : ℝ) - u|) := by
  obtain ⟨FZ, Bz, Sz, Tz, fz, hBz, hSz, hTz⟩ :=
    exists_actual_mixedParameterReadout hρ h K K₃ hReg h₃ hK₃ hMixed G Bg Cg hGS hGT
  obtain ⟨FP, Bp, Sp, Tp, fp, hBp, hSp, hTp⟩ :=
    exists_actual_firstParameterReadout hρ h K hReg G Bg Cg hGS hGT
  let F (t : Icc (0 : ℝ) T) (q : Depth × Θ) := -((FZ t q).coprod (FP t q))
  refine ⟨F, Bz + Bp, Sz + Sp, Tz + Tp, ?_, ?_, ?_, ?_⟩
  · intro t s a g v
    change -(FZ t (s, a) g + FP t (s, a) v) = _
    rw [fz, fp]
  · intro t q
    change ‖-((FZ t q).coprod (FP t q))‖ ≤ _
    rw [NNReal.coe_add]
    exact (neg_coprod_norm_le _ _).trans (add_le_add (hBz t q) (hBp t q))
  · intro t
    apply LipschitzWith.of_dist_le_mul (f := F t)
    intro q r
    have h1 := (hSz t).dist_le_mul q r
    have h2 := (hSp t).dist_le_mul q r
    rw [dist_eq_norm (FZ t q)] at h1
    rw [dist_eq_norm (FP t q)] at h2
    change dist (-((FZ t q).coprod (FP t q))) (-((FZ t r).coprod (FP t r))) ≤ _
    rw [NNReal.coe_add, add_mul]
    exact (neg_coprod_dist_le _ _ _ _).trans (add_le_add h1 h2)
  · intro t u q
    change ‖-((FZ t q).coprod (FP t q)) - -((FZ u q).coprod (FP u q))‖ ≤ _
    rw [NNReal.coe_add, add_mul]
    exact (neg_coprod_norm_sub_le _ _ _ _).trans (add_le_add (hTz t u q) (hTp t u q))

end CompositionalNetwork.CLT
