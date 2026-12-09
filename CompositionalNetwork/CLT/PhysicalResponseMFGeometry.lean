import CompositionalNetwork.CLT.PhysicalResponseModel
import CompositionalNetwork.ContinuumMoment
import CompositionalNetwork.ContinuumActualCharacteristic
import CompositionalNetwork.ContinuumDepthQuantitative

/-! Transfer the physical characteristic and M/F geometry to the same solved
response model used in Proposition 4.3. No new choice of the nonlinear flow
or of its initial labels is introduced. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
  (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
  (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

include hT hρ h K hReg in
/-- The characteristic from the existing response model is the unique same
coordinate ODE flow, and therefore inherits its already verified geometry. -/
theorem PhysicalResponseModel.characteristic_geometry :
    ∃ Bg Cg : ℝ≥0,
      (∀ (t : Icc (0 : ℝ) T) (r s : Depth) (a b : Θ),
        ‖m.G t r a - m.G t s b‖ ≤ (‖a-b‖+|(r : ℝ)-(s : ℝ)|)*(Cg : ℝ)) ∧
      (∀ (t u : Icc (0 : ℝ) T) (s : Depth) (a : Θ),
        ‖m.G t s a-m.G u s a‖ ≤ (Bg : ℝ)*|(t : ℝ)-(u : ℝ)|) := by
  obtain ⟨B, C, G, hB, _, hGz, hGD, hGS, hGT, _, _⟩ :=
    h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨D, hD, hv⟩ := h.depthVelocity_Lipschitz hρ K hReg
  have he (t : Icc (0 : ℝ) T) (s : Depth) (a : Θ) : m.G t s a = G t s a := by
    have hh := norm_characteristic_sub_le hD hv s s (m.characteristic_deriv s a) (hGD s a)
      t t.property
    rw [m.characteristic_zero, hGz, sub_self, norm_zero, sub_self, abs_zero, add_zero, zero_mul] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  refine ⟨⟨B,hB⟩, ⟨Real.exp (C*T), Real.exp_nonneg _⟩, ?_, ?_⟩
  · intro t r s a b
    rw [he t r a, he t s b]
    exact hGS t t.property r s a b
  · intro t u s a
    rw [he t s a, he u s a]
    exact hGT t t.property u u.property s a

include hT hρ h hReg in
/-- Quantitative (252)/(253) for the exact physical coefficient formulas of
this response model. Raw depth readouts of the two data spaces are supplied
separately, so there is no claim that depth evaluation is operator-norm
Lipschitz on arbitrary continuous paths. -/
theorem PhysicalResponseModel.exactParameterMF_geometry
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hΘΘ : ∀ q, ‖parameterParameterPartial φ q‖ ≤ (K : ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ)) :
    ∃ (BM DM BF DF : ℝ≥0)
      (F : Icc (0 : ℝ) T → Depth × Θ →
        (ForwardDataHilbert ρ × AdjointDataHilbert ρ) →L[ℝ] Θ),
      (∀ t q, ‖m.point.mt q t‖ ≤ (BM : ℝ)) ∧
      (∀ t, LipschitzWith DM (fun q => m.point.mt q t)) ∧
      (∀ t q, ‖F t q‖ ≤ (BF : ℝ)) ∧
      (∀ t, LipschitzWith DF (F t)) ∧
      (∀ t (q : Depth × Θ) (v : ResponseStates (ForwardDataHilbert ρ) (AdjointDataHilbert ρ)),
        m.point.f t v q = F t q (v.1 q.1, v.2 q.1)) := by
  obtain ⟨Bg,Cg,hGS,hGT⟩ := m.characteristic_geometry hT hρ h K hReg
  obtain ⟨M,BM,DM,_,hMf,hMn,hML,_⟩ :=
    exists_actual_parameterVariation hρ h K K₃ hReg h₃ hK₃ hΘΘ m.G Bg Cg hGS hGT
  obtain ⟨F,BF,DF,_,hFf,hFn,hFL,_⟩ :=
    exists_actual_parameterForcing hρ h K K₃ hReg h₃ hK₃ hZΘ m.G Bg Cg hGS hGT
  have he : ∀ (t : Icc (0 : ℝ) T) (q : Depth × Θ), m.point.mt q t = M t q := by
    intro t q
    apply ContinuousLinearMap.ext
    intro v
    exact (m.parameter_variation t q.1 q.2 v).trans (hMf t q.1 q.2 v).symm
  refine ⟨BM,DM,BF,DF,F,?_,?_,hFn,hFL,?_⟩
  · intro t q
    simpa only [he t q] using hMn t q
  · intro t
    simpa only [he t] using hML t
  · intro t q v
    exact (m.parameter_forcing t q.1 q.2 v).trans (hFf t q.1 q.2 (v.1 q.1) (v.2 q.1)).symm

end CompositionalNetwork.CLT
