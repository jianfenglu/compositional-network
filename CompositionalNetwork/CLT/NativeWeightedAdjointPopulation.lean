import CompositionalNetwork.CLT.NativeWeightedForwardPopulation

/-! The two state-weighted adjoint population centers are the literal
averaged A transpose and B cross operator of the physical model. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

private noncomputable def realTransposeEval (v : Z) : (Z →L[ℝ] Z) →L[ℝ] Z := by
  let J : (Z →L[ℝ] Z) →L[ℝ] (Z →L[ℝ] Z) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := fun c A => by simp
      cont := ContinuousLinearMap.adjoint.continuous }
  exact (ContinuousLinearMap.apply ℝ Z v).comp J

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
theorem nativeWeightedAdjointA_average_eq
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s r : Depth)
    (hz : Continuous (fun x : X => z t s x)) (hG : Continuous (m.G t s))
    [SecondCountableTopology (Z →L[ℝ] Z)]
    {B : ℝ} (S : m.NativeWeightedStateReadouts hT t s r B)
    (w : PhysicalForcing T ρ) :
    (∫ a, S.adjointA a w ∂depthMarginal μ₀ s) =
      m.coeff.Aadj t s (m.weightedAdjointResponseEval hT t r w) := by
  let ν := depthMarginal μ₀ s
  let g := m.weightedAdjointResponseEval hT t r w
  let A (a : Θ) (xy : X×Z) := continuumStatePartial φ (z t s xy.1) (m.G t s a)
  let R (a : Θ) (xy : X×Z) := (A a xy).adjoint (g xy)
  have hSub : ContDiff ℝ 2 (Function.uncurry (fun (za : Z×Θ) (v : Z) => φ v za.2)) :=
    hReg.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hJ : Continuous (Function.uncurry (continuumStatePartial φ)) :=
    (hSub.fderiv (n:=0) (g:=Prod.fst) contDiff_fst (by decide)).continuous
  have hc : Continuous (Function.uncurry A) :=
    hJ.comp ((hz.comp (continuous_fst.comp continuous_snd)).prodMk (hG.comp continuous_fst))
  have hi : Integrable (fun a => S.adjointA a w) ν :=
    Integrable.of_bound (S.continuous_adjointA.clm_apply continuous_const).aestronglyMeasurable
      (B*‖w‖) (Eventually.of_forall (fun a => ((S.adjointA a).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (S.uniform a).2.1 (norm_nonneg _))))
  have hRow : AEStronglyMeasurable (Function.uncurry R) (ν.prod ρ) := by
    have hPair := (ContinuousLinearMap.adjoint.continuous.comp hc).aestronglyMeasurable.prodMk
      ((Lp.aestronglyMeasurable g).comp_snd (μ:=ν))
    exact ((continuous_fst.clm_apply continuous_snd : Continuous
      (fun f : (Z →L[ℝ] Z) × Z => f.1 f.2))).comp_aestronglyMeasurable hPair
  have hB : ∀ᵐ ax ∂ν.prod ρ, ‖R ax.1 ax.2‖ ≤ (K:ℝ)*‖g ax.2‖ :=
    Eventually.of_forall (fun ax => (((A ax.1 ax.2).adjoint).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hReg.state_bound _ _)
        (norm_nonneg _)))
  refine integral_weightedLp_eq_of_pointwise_bound _ _ _ g hi (fun a => S.adjoint_ae a w) ?_ hRow hB
  filter_upwards [m.adjoint_matrix t s g] with xy hx
  rw [hx]
  have hh : Continuous (fun a => continuumStatePartial φ (z t s xy.1) a) := hJ.comp (continuous_const.prodMk continuous_id)
  have hI : Integrable (fun a => A a xy) ν := Integrable.of_bound (hh.comp hG).aestronglyMeasurable
    K (Eventually.of_forall (fun _ => hReg.state_bound _ _))
  rw [averagedStateJacobian_eq_marginal φ (μ t) s (z t s xy.1) hh,m.characteristic_law t s]
  have hm : (∫ a, continuumStatePartial φ (z t s xy.1) a ∂ν.map (m.G t s)) =
      ∫ a, A a xy ∂ν := integral_map hG.measurable.aemeasurable hh.aestronglyMeasurable
  change (∫ a, continuumStatePartial φ (z t s xy.1) a ∂ν.map (m.G t s)).adjoint (g xy) =
    ∫ a, (A a xy).adjoint (g xy) ∂ν
  rw [hm]
  change realTransposeEval (g xy) (∫ a, A a xy ∂ν) =
    ∫ a, realTransposeEval (g xy) (A a xy) ∂ν
  exact ((realTransposeEval (g xy)).integral_comp_comm hI).symm

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
theorem nativeWeightedAdjointB_average_eq
    (K K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (h₂ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s r : Depth)
    (hz : Continuous (fun x : X => z t s x)) (hG : Continuous (m.G t s))
    (hp : Continuous (fun xy : X×Z => p t s xy.1 xy.2))
    {M : ℝ} (hpB : ∀ᵐ xy ∂ρ, ‖p t s xy.1 xy.2‖ ≤ M)
    [SecondCountableTopology (Z →L[ℝ] Z)]
    {B : ℝ} (S : m.NativeWeightedStateReadouts hT t s r B)
    (w : PhysicalForcing T ρ) :
    (∫ a, S.adjointB a w ∂depthMarginal μ₀ s) =
      m.cross_matrix t s (m.weightedForwardResponseEval hT t s w) := by
  obtain ⟨L,hL⟩ := lipschitz_stateStatePartial φ K₃ h₃ hK₃
  let ν := depthMarginal μ₀ s
  let g := m.weightedForwardResponseEval hT t s w
  let G := terminalDataLift ρ g
  let A (a : Θ) (xy : X×Z) := stateStatePartial φ (z t s xy.1,m.G t s a)
  let R (a : Θ) (xy : X×Z) := adjointAction (A a xy) (p t s xy.1 xy.2) (G xy)
  have hJ : Continuous (Function.uncurry A) :=
    hL.continuous.comp ((hz.comp (continuous_fst.comp continuous_snd)).prodMk (hG.comp continuous_fst))
  have hi : Integrable (fun a => S.adjointB a w) ν :=
    Integrable.of_bound (S.continuous_adjointB.clm_apply continuous_const).aestronglyMeasurable
      (B*‖w‖) (Eventually.of_forall (fun a => ((S.adjointB a).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (S.uniform a).2.2 (norm_nonneg _))))
  have hRow : AEStronglyMeasurable (Function.uncurry R) (ν.prod ρ) := by
    have hcb := continuous_adjointAction.comp (hJ.prodMk (hp.comp continuous_snd))
    have hPair := hcb.aestronglyMeasurable.prodMk ((Lp.aestronglyMeasurable G).comp_snd (μ:=ν))
    exact ((continuous_fst.clm_apply continuous_snd : Continuous
      (fun f : (Z →L[ℝ] Z) × Z => f.1 f.2))).comp_aestronglyMeasurable hPair
  have hB : ∀ᵐ ax ∂ν.prod ρ, ‖R ax.1 ax.2‖ ≤ ((K:ℝ)*M)*‖G ax.2‖ := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=ρ)).ae hpB] with ax hx
    apply ((adjointAction (A ax.1 ax.2) (p t s ax.2.1 ax.2.2)).le_opNorm _).trans
    exact mul_le_mul_of_nonneg_right ((norm_adjointAction_le _ _).trans
      (mul_le_mul (h₂ _) hx (norm_nonneg _) K.coe_nonneg)) (norm_nonneg _)
  have hPoint (a : Θ) : S.adjointB a w =ᵐ[ρ] R a := by
    filter_upwards [S.cross_ae a w,terminalDataLift_ae_apply ρ g] with xy hx hg
    exact hx.trans (by dsimp only [R,G]; rw [hg,adjointAction_apply])
  refine integral_weightedLp_eq_of_pointwise_bound _ _ _ G hi hPoint ?_ hRow hB
  filter_upwards [m.cross_matrix_apply t s g,terminalDataLift_ae_apply ρ g] with xy hx hg
  rw [hx]
  have hh : Continuous (fun a => stateStatePartial φ (z t s xy.1,a)) :=
    hL.continuous.comp (continuous_const.prodMk continuous_id)
  have hI : Integrable (fun a => A a xy) ν := Integrable.of_bound (hh.comp hG).aestronglyMeasurable
    K (Eventually.of_forall (fun _ => h₂ _))
  rw [depthAverageMatrix_eq_marginal _ hL.continuous,m.characteristic_law t s]
  have hm : (∫ a, stateStatePartial φ (z t s xy.1,a) ∂ν.map (m.G t s)) =
      ∫ a, A a xy ∂ν := integral_map hG.measurable.aemeasurable hh.aestronglyMeasurable
  rw [hm]
  have hEq : (∫ a, R a xy ∂ν) = ∫ a, ((A a xy) (g xy.1)).adjoint (p t s xy.1 xy.2) ∂ν := by
    simp only [R,G,hg,adjointAction_apply]
  rw [hEq]
  let E := (realTransposeEval (p t s xy.1 xy.2)).comp
    (ContinuousLinearMap.apply ℝ (Z →L[ℝ] Z) (g xy.1))
  change E (∫ a, A a xy ∂ν) = ∫ a, E (A a xy) ∂ν
  exact (E.integral_comp_comm hI).symm

end CompositionalNetwork.CLT
