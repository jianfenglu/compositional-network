import CompositionalNetwork.CLT.PhysicalResponseMFGeometry
import CompositionalNetwork.CLT.DataOperatorMeasurability
import CompositionalNetwork.CLT.AdjointAction

/-! Uniform depth/label geometry of the literal C and D readouts in (44),
with the actual continuum adjoint already inside the D readout. -/
namespace CompositionalNetwork.CLT
open MeasureTheory Filter Set
open scoped ENNReal NNReal

private theorem norm_Lp_le_of_ae_bound_prob
    {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {ν : Measure Y} [IsProbabilityMeasure ν] {u : Lp E 2 ν} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᵐ y ∂ν, ‖u y‖ ≤ B) : ‖u‖ ≤ B := by
  simpa [measureUnivNNReal] using (Lp.norm_le_of_ae_bound (f := u) hB hu)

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

set_option maxHeartbeats 2000000 in
include hT hρ h hReg in
/-- Exact quantitative readout geometry used in (254) and (257e). The bound is
for both true Hilbert data spaces and all possible initial labels. -/
theorem PhysicalResponseModel.exactParameterCD_geometry
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K : ℝ)) :
    ∃ (BC BD EC ED : ℝ≥0),
      (∀ t q, ‖m.forward_parameter_matrix t q‖ ≤ (BC : ℝ)) ∧
      (∀ t q, ‖m.adjoint_parameter_matrix t q‖ ≤ (BD : ℝ)) ∧
      (∀ t, LipschitzWith EC (m.forward_parameter_matrix t)) ∧
      (∀ t, LipschitzWith ED (m.adjoint_parameter_matrix t)) := by
  letI : IsProbabilityMeasure (ρ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨_,Cg,hGS,_⟩ := m.characteristic_geometry hT hρ h K hReg
  obtain ⟨Dz,M,hDz,hM,hDepth⟩ := actual_profile_depth_difference hρ h K hReg
  obtain ⟨Kd,hKd⟩ := lipschitz_parameterStatePartial φ K₃ h₃ hK₃
  let L : ℝ := Dz + 2*Cg
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hkM : 0 ≤ (K : ℝ)*M := mul_nonneg K.coe_nonneg hM
  let C₁ : ℝ≥0 := ⟨(K : ℝ)*L, by positivity⟩
  let D₁ : ℝ≥0 := ⟨(Kd : ℝ)*L*M+(K : ℝ)*Dz, by positivity⟩
  have lbl (t : Icc (0 : ℝ) T) (q r : Depth × Θ) :
      ‖m.G t q.1 q.2 - m.G t r.1 r.2‖ ≤ (2*(Cg : ℝ))*dist q r := by
    have h₁ : |(q.1 : ℝ)-(r.1 : ℝ)| ≤ dist q r := le_max_left (dist q.1 r.1) (dist q.2 r.2)
    have h₂ : ‖q.2-r.2‖ ≤ dist q r := by rw [← dist_eq_norm q.2]; exact le_max_right _ _
    exact (hGS t q.1 r.1 q.2 r.2).trans
      ((mul_le_mul_of_nonneg_right (add_le_add h₂ h₁) Cg.coe_nonneg).trans_eq (by ring))
  refine ⟨K,⟨(K : ℝ)*M,hkM⟩,C₁,D₁,?_,?_,?_,?_⟩
  · intro t q
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro v
    apply norm_Lp_le_of_ae_bound_prob (by positivity)
    filter_upwards [m.forward_parameter_apply t q.1 q.2 v] with x hx
    rw [hx]
    exact ((continuumParameterPartial φ (z t q.1 x) (m.G t q.1 q.2)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hReg.parameter_bound _ _) (norm_nonneg _))
  · intro t q
    apply ContinuousLinearMap.opNorm_le_bound _ hkM
    intro v
    apply norm_Lp_le_of_ae_bound_prob (by positivity)
    filter_upwards [m.adjoint_parameter_apply t q.1 q.2 v, (hDepth t).1] with xy hh hp
    rw [hh]
    let J := parameterStatePartial φ (z t q.1 xy.1, m.G t q.1 q.2)
    change ‖adjointAction J (p t q.1 xy.1 xy.2) v‖ ≤ _
    exact ((adjointAction J _).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((norm_adjointAction_le _ _).trans
        (mul_le_mul (hZΘ _) (hp q.1) (norm_nonneg _) K.coe_nonneg)) (norm_nonneg _))
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro q r
    rw [dist_eq_norm (m.forward_parameter_matrix t q) (m.forward_parameter_matrix t r)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.sub_apply]
    apply norm_Lp_le_of_ae_bound_prob (by positivity)
    have h₁ : |(q.1 : ℝ)-(r.1 : ℝ)| ≤ dist q r := le_max_left (dist q.1 r.1) (dist q.2 r.2)
    filter_upwards [m.forward_parameter_apply t q.1 q.2 v, m.forward_parameter_apply t r.1 r.2 v,
      Lp.coeFn_sub (m.forward_parameter_matrix t q v) (m.forward_parameter_matrix t r v),
      (hDepth t).2.1 q.1 r.1] with x hq hr he hz
    rw [he,Pi.sub_apply,hq,hr,← ContinuousLinearMap.sub_apply]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (hReg.norm_parameterPartial_sub_le _ _ _ _).trans ?_
    have hZ := hz.trans (mul_le_mul_of_nonneg_left h₁ hDz)
    change (K : ℝ)*(‖z t q.1 x-z t r.1 x‖+‖m.G t q.1 q.2-m.G t r.1 r.2‖) ≤
      (K : ℝ)*L*dist q r
    calc
      _ ≤ (K : ℝ)*(Dz*dist q r+(2*(Cg : ℝ))*dist q r) :=
        mul_le_mul_of_nonneg_left (add_le_add hZ (lbl t q r)) K.coe_nonneg
      _ = _ := by dsimp [L]; ring
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro q r
    rw [dist_eq_norm (m.adjoint_parameter_matrix t q) (m.adjoint_parameter_matrix t r)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.sub_apply]
    apply norm_Lp_le_of_ae_bound_prob (by positivity)
    have h₁ : |(q.1 : ℝ)-(r.1 : ℝ)| ≤ dist q r := le_max_left (dist q.1 r.1) (dist q.2 r.2)
    have hZ₀ := ae_of_ae_map measurable_fst.aemeasurable ((hDepth t).2.1 q.1 r.1)
    filter_upwards [m.adjoint_parameter_apply t q.1 q.2 v, m.adjoint_parameter_apply t r.1 r.2 v,
      Lp.coeFn_sub (m.adjoint_parameter_matrix t q v) (m.adjoint_parameter_matrix t r v),
      hZ₀, (hDepth t).1, (hDepth t).2.2 q.1 r.1] with xy hq hr he hz hP hPd
    rw [he,Pi.sub_apply,hq,hr]
    let u := (z t q.1 xy.1, m.G t q.1 q.2)
    let w := (z t r.1 xy.1, m.G t r.1 r.2)
    let C := adjointAction (parameterStatePartial φ u) (p t q.1 xy.1 xy.2)
    let D := adjointAction (parameterStatePartial φ w) (p t r.1 xy.1 xy.2)
    change ‖C v-D v‖ ≤ _
    rw [← ContinuousLinearMap.sub_apply]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have huw : dist u w ≤ L*dist q r := by
      rw [dist_eq_norm, Prod.norm_def]
      apply max_le
      · exact (hz.trans (mul_le_mul_of_nonneg_left h₁ hDz)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg)
      · exact (lbl t q r).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hDz) dist_nonneg)
    have hJ : ‖parameterStatePartial φ u-parameterStatePartial φ w‖ ≤
        (Kd : ℝ)*(L*dist q r) := by
      have hh := hKd.dist_le_mul u w
      rw [dist_eq_norm (parameterStatePartial φ u) (parameterStatePartial φ w)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left huw Kd.coe_nonneg)
    refine (norm_adjointAction_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ ((Kd : ℝ)*(L*dist q r))*M+(K : ℝ)*(Dz*dist q r) :=
        add_le_add (mul_le_mul hJ (hP q.1) (norm_nonneg _) (by positivity))
          (mul_le_mul (hZΘ _) (hPd.trans (mul_le_mul_of_nonneg_left h₁ hDz))
            (norm_nonneg _) K.coe_nonneg)
      _ = (D₁ : ℝ)*dist q r := by dsimp [D₁]; ring

end CompositionalNetwork.CLT
