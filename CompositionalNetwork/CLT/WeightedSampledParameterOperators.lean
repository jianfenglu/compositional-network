import CompositionalNetwork.CLT.WeightedPhysicalResponseReadout
import CompositionalNetwork.CLT.DataOperatorMeasurability

/-! The two parameter-weighted copies read the same literal sampled
coefficients of Proposition 4.3, without a representative ambiguity. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

private theorem norm_l2Readout_le_of_ae_bound
    {A E H : Type*} [MeasurableSpace A] {ρ : Measure A} [IsProbabilityMeasure ρ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : E →L[ℝ] Lp H 2 ρ) {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ v, ∀ᵐ x ∂ρ, ‖J v x‖ ≤ C*‖v‖) :
    ‖J‖ ≤ C := by
  apply J.opNorm_le_bound hC
  intro v
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (mul_nonneg hC (norm_nonneg _)) (hJ v)

private theorem continuous_of_controlled_label_error
    {A E H : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedAddCommGroup H]
    (f : A → E) (g : A → H) (hf : Continuous f) {C : ℝ}
    (h : ∀ a b, ‖g a-g b‖ ≤ C*‖f a-f b‖) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun a => C*dist (f a) (f b)) (𝓝 b) (𝓝 0) := by
    have hcc : Continuous (fun a => C*dist (f a) (f b)) :=
      (continuous_const (y:=C)).mul (hf.dist (continuous_const (y:=f b)))
    have hw := hcc.continuousAt (x:=b)
    simpa only [ContinuousAt,dist_self,mul_zero] using hw
  exact squeeze_zero (fun _ => dist_nonneg) (fun a => by simpa only [dist_eq_norm] using h a b) hlim

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

namespace PhysicalResponseModel
variable (m : PhysicalResponseModel T ρ φ μ₀ μ z p)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
/-- The sampled (G,C) coefficient already stored by the deterministic
physical response has the exact global bound and continuous label readout. -/
theorem weightedForwardParameterMatrix_geometry {K : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K) (t : Icc (0:ℝ) T) (s : Depth)
    (hG : Continuous (m.G t s)) :
    Continuous (fun a => m.forward_parameter_matrix t (s,a)) ∧
      ∀ a, ‖m.forward_parameter_matrix t (s,a)‖ ≤ (K:ℝ) := by
  let ρX := ρ.map Prod.fst
  letI : IsProbabilityMeasure ρX := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  let J (a : Θ) := m.forward_parameter_matrix t (s,a)
  have hB (a : Θ) : ‖J a‖ ≤ (K:ℝ) := by
    apply norm_l2Readout_le_of_ae_bound _ K.coe_nonneg
    intro v
    filter_upwards [m.forward_parameter_apply t s a v] with x hx
    rw [hx]
    exact ((continuumParameterPartial φ (z t s x) (m.G t s a)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hReg.parameter_bound _ _) (norm_nonneg _))
  have hSec (a b : Θ) : ‖J a-J b‖ ≤ (K:ℝ)*‖m.G t s a-m.G t s b‖ := by
    apply norm_l2Readout_le_of_ae_bound _ (by positivity)
    intro v
    filter_upwards [m.forward_parameter_apply t s a v,m.forward_parameter_apply t s b v,
      Lp.coeFn_sub ((J a) v) ((J b) v)] with x hxa hxb hx
    unfold J at hx
    simp only [J,ContinuousLinearMap.sub_apply,hx,Pi.sub_apply,hxa,hxb]
    rw [← ContinuousLinearMap.sub_apply]
    exact ((continuumParameterPartial φ (z t s x) (m.G t s a) -
      continuumParameterPartial φ (z t s x) (m.G t s b)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hReg.parameterPartial_parameter_lipschitz (z t s x)).norm_sub_le _ _)
        (norm_nonneg _))
  exact ⟨continuous_of_controlled_label_error (m.G t s) J hG hSec,hB⟩

set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] in
/-- The sampled (H,D) coefficient has the same true population factor
involving only the already checked uniform adjoint envelope. -/
theorem weightedAdjointParameterMatrix_geometry (K K₃ : ℝ≥0)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (h₂ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K:ℝ))
    (t : Icc (0:ℝ) T) (s : Depth) (hG : Continuous (m.G t s))
    {M : ℝ} (hM : 0 ≤ M) (hpB : ∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2‖ ≤ M) :
    Continuous (fun a => m.adjoint_parameter_matrix t (s,a)) ∧
      ∀ a, ‖m.adjoint_parameter_matrix t (s,a)‖ ≤ (K:ℝ)*M := by
  obtain ⟨C,hC⟩ := lipschitz_parameterStatePartial φ K₃ h₃ hK₃
  let J (a : Θ) := m.adjoint_parameter_matrix t (s,a)
  have hB (a : Θ) : ‖J a‖ ≤ (K:ℝ)*M := by
    apply norm_l2Readout_le_of_ae_bound _ (by positivity)
    intro v
    filter_upwards [hpB,m.adjoint_parameter_apply t s a v] with xy hb hx
    let A := parameterStatePartial φ (z t s xy.1,m.G t s a)
    let w := p t s xy.1 xy.2
    simp only [J,hx]
    change ‖adjointAction A w v‖ ≤ (K:ℝ)*M*‖v‖
    exact ((adjointAction A w).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        ((norm_adjointAction_le _ _).trans (mul_le_mul (h₂ _) hb (norm_nonneg _) K.coe_nonneg))
        (norm_nonneg _))
  have hSec (a b : Θ) : ‖J a-J b‖ ≤ ((C:ℝ)*M)*‖m.G t s a-m.G t s b‖ := by
    apply norm_l2Readout_le_of_ae_bound _ (by positivity)
    intro v
    filter_upwards [hpB,m.adjoint_parameter_apply t s a v,m.adjoint_parameter_apply t s b v,
      Lp.coeFn_sub ((J a) v) ((J b) v)] with xy hb hxa hxb hx
    let A := parameterStatePartial φ (z t s xy.1,m.G t s a)
    let B := parameterStatePartial φ (z t s xy.1,m.G t s b)
    let w := p t s xy.1 xy.2
    unfold J at hx
    simp only [J,ContinuousLinearMap.sub_apply,hx,Pi.sub_apply,hxa,hxb]
    change ‖adjointAction A w v-adjointAction B w v‖ ≤ _
    rw [← ContinuousLinearMap.sub_apply]
    apply ((adjointAction A w-adjointAction B w).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h1 : ‖A-B‖ ≤ (C:ℝ)*‖m.G t s a-m.G t s b‖ := by
      simpa only [A,B,Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using
        hC.norm_sub_le (z t s xy.1,m.G t s a) (z t s xy.1,m.G t s b)
    have h2 := norm_adjointAction_sub_le A B w w
    simp only [sub_self,norm_zero,mul_zero,add_zero] at h2
    exact (h2.trans (mul_le_mul h1 hb (norm_nonneg _) (by positivity))).trans_eq (by ring)
  exact ⟨continuous_of_controlled_label_error (m.G t s) J hG hSec,hB⟩

set_option maxHeartbeats 1000000 in
set_option maxSynthPendingDepth 3 in
omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
  [BorelSpace Z] [SecondCountableTopology Z] [IsProbabilityMeasure ρ] in
/-- A fixed forcing is tested at the literal canonical label; joint
pointwise continuity suffices for the first-label Bochner average. -/
theorem weightedParameterReadout_stronglyContinuous
    (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s : Depth)
    (hF : Continuous (fun a => m.forward_parameter_matrix t (s,a)))
    (hP : Continuous (fun a => m.adjoint_parameter_matrix t (s,a)))
    (w : PhysicalForcing T ρ) :
    Continuous (fun a => m.weightedForwardParameterReadout hT t s a w) ∧
      Continuous (fun a => m.weightedAdjointParameterReadout hT t s a w) := by
  have hc : Continuous (fun a => m.responseRepresentative hT w t (s,a)) :=
    ((m.responseRepresentative hT w) t).continuous.comp (continuous_const.prodMk continuous_id)
  constructor
  · simp only [weightedForwardParameterReadout,ContinuousLinearMap.comp_apply,
      weightedParameterResponseEval_apply]
    exact hF.clm_apply hc
  · simp only [weightedAdjointParameterReadout,ContinuousLinearMap.comp_apply,
      weightedParameterResponseEval_apply]
    exact hP.clm_apply hc

end PhysicalResponseModel
end CompositionalNetwork.CLT
