import CompositionalNetwork.CLT.NativeSamplingResponseForcing
import CompositionalNetwork.CLT.PredictionGaussianDifference

/-! The exact §4.3 deterministic physical response as bounded linear
pushforwards on the physical rectangles and the terminal path. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal

section ScalarGaussianLaw
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The dual characteristic formulation is exactly the usual centered
Gaussian characteristic on every real projection, with variance allowed
to be zero. It is not merely a finite point-evaluation condition. -/
theorem centeredGaussianDual_iff_real_projection_characteristic (ν : Measure E) :
    CenteredGaussianDualCharacteristic ν ↔
      ∀ l : StrongDual ℝ E, ∃ v : ℝ, 0 ≤ v ∧
        ∀ u : ℝ, charFun (ν.map l) u = Complex.exp ((-(u^2*v/2):ℝ):ℂ) := by
  constructor
  · rintro ⟨v,hv0,hv,hChar⟩ l
    refine ⟨v l,hv0 l,fun u => ?_⟩
    rw [charFun_map_eq_charFunDual_smul,hChar,hv,neg_div]
  · intro h
    choose v hv0 hv using h
    have hChar (l : StrongDual ℝ E) (u : ℝ) :
        charFunDual ν (u • l) = Complex.exp ((-(u^2*v l/2):ℝ):ℂ) := by
      rw [← charFun_map_eq_charFunDual_smul,hv]
    refine ⟨v,hv0,?_,?_⟩
    · intro l c
      have hEq := (hChar (c • l) 1).symm.trans (by simpa only [one_smul] using hChar l c)
      have hN := congrArg norm hEq
      simp only [Complex.norm_exp_ofReal,one_pow,one_mul] at hN
      linarith only [Real.exp_injective hN]
    · intro l
      simpa only [one_smul,one_pow,one_mul,neg_div] using hChar l 1

end ScalarGaussianLaw

variable {X Z : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [MeasurableSpace Z]
variable {T : ℝ} {ρ : Measure (X × Z)}

omit [InnerProductSpace ℝ Z] in
/-- The genuine C.11 currying and joint Hilbert projections preserve the
supremum norm bound; the target uses the maximum of the two components. -/
theorem norm_physicalForcingOfSamplingPath_le (w : C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)) :
    ‖physicalForcingOfSamplingPath w‖ ≤ ‖w‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg w)).2
  intro t
  change max ‖(physicalForcingOfSamplingPath w t).1‖
    ‖(physicalForcingOfSamplingPath w t).2‖ ≤ ‖w‖
  apply max_le
  · apply (ContinuousMap.norm_le _ (norm_nonneg w)).2
    intro s
    change ‖(WithLp.ofLp (w (t,s))).1‖ ≤ ‖w‖
    exact (WithLp.norm_fst_le _ (w (t,s))).trans (ContinuousMap.norm_coe_le_norm w (t,s))
  · apply (ContinuousMap.norm_le _ (norm_nonneg w)).2
    intro s
    change ‖(WithLp.ofLp (w (t,s))).2‖ ≤ ‖w‖
    exact (WithLp.norm_snd_le _ (w (t,s))).trans (ContinuousMap.norm_coe_le_norm w (t,s))

/-- Operator-valued wrapper of exactly the existing C.11 same-label
physical forcing. No change to the prelimit process or its norm. -/
noncomputable def physicalForcingOfSamplingPathCLM (T : ℝ) (ρ : Measure (X × Z)) :
    C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ) →L[ℝ]
      PhysicalResponseModel.PhysicalForcing T ρ := by
  let A := C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)
  let f : A →ₗ[ℝ] PhysicalResponseModel.PhysicalForcing T ρ :=
    { toFun := physicalForcingOfSamplingPath
      map_add' := by
        intro a b
        apply ContinuousMap.ext
        intro t
        apply Prod.ext <;> apply ContinuousMap.ext <;> intro s
        · change (WithLp.ofLp ((a+b) (t,s))).1 =
            (WithLp.ofLp (a (t,s))).1 + (WithLp.ofLp (b (t,s))).1
          rfl
        · change (WithLp.ofLp ((a+b) (t,s))).2 =
            (WithLp.ofLp (a (t,s))).2 + (WithLp.ofLp (b (t,s))).2
          rfl
      map_smul' := by
        intro c a
        apply ContinuousMap.ext
        intro t
        apply Prod.ext <;> apply ContinuousMap.ext <;> intro s
        · change (WithLp.ofLp ((c • a) (t,s))).1 = c • (WithLp.ofLp (a (t,s))).1
          rfl
        · change (WithLp.ofLp ((c • a) (t,s))).2 = c • (WithLp.ofLp (a (t,s))).2
          rfl }
  let I := Icc (0:ℝ) T
  have hEval : Continuous (fun x : (A × I) × Depth => x.1.1 (x.1.2,x.2)) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hG : Continuous (fun wt : A × I =>
      (physicalForcingOfSamplingPath (ρ := ρ) wt.1 wt.2).1) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.comp (WithLp.prod_continuous_ofLp ..)).comp hEval
  have hH : Continuous (fun wt : A × I =>
      (physicalForcingOfSamplingPath (ρ := ρ) wt.1 wt.2).2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_snd.comp (WithLp.prod_continuous_ofLp ..)).comp hEval
  refine { toLinearMap := f, cont := ?_ }
  exact ContinuousMap.continuous_of_continuous_uncurry _ (hG.prodMk hH)

@[simp] theorem physicalForcingOfSamplingPathCLM_apply
    (w : C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)) :
    physicalForcingOfSamplingPathCLM T ρ w = physicalForcingOfSamplingPath w := rfl

section PathProjection
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Turn a chosen depth-coordinate state of a time path into its
literal continuous time/depth rectangle. -/
noncomputable def responsePathToRectangleCLM (A : D →L[ℝ] DepthResponse E) :
    ResponsePath T D →L[ℝ] C((Icc (0:ℝ) T) × Depth,E) := by
  let g (f : ResponsePath T D) : C((Icc (0:ℝ) T) × Depth,E) :=
    ⟨fun x => A (f x.1) x.2,
      continuous_eval.comp
        ((A.continuous.comp (f.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  let L : ResponsePath T D →ₗ[ℝ] C((Icc (0:ℝ) T) × Depth,E) :=
    { toFun := g
      map_add' := by
        intro f h
        apply ContinuousMap.ext
        intro x
        change A (f x.1+h x.1) x.2 = A (f x.1) x.2 + A (h x.1) x.2
        rw [map_add,ContinuousMap.add_apply]
      map_smul' := by
        intro c f
        apply ContinuousMap.ext
        intro x
        change A (c • f x.1) x.2 = c • A (f x.1) x.2
        rw [map_smul,ContinuousMap.smul_apply] }
  exact L.mkContinuous ‖A‖ (fun f => (ContinuousMap.norm_le _ (by positivity)).2 fun x =>
    (ContinuousMap.norm_coe_le_norm (A (f x.1)) x.2).trans <|
      (A.le_opNorm (f x.1)).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f x.1) (norm_nonneg A)))

@[simp] theorem responsePathToRectangleCLM_apply (A : D →L[ℝ] DepthResponse E)
    (f : ResponsePath T D) (t : Icc (0:ℝ) T) (s : Depth) :
    responsePathToRectangleCLM A f (t,s) = A (f t) s := rfl

end PathProjection

namespace PhysicalResponseModel
set_option maxSynthPendingDepth 3
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [MeasurableSpace Θ]
  [CompleteSpace Z] [CompleteSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  {φ : Z → Θ → Z} {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxHeartbeats 1600000 in
/-- The exact response solver after the native joint Hilbert currying. -/
noncomputable def solveSamplingRectangleCLM
    (model : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T) :
    C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ) →L[ℝ] PhysicalResponse T ρ μ₀ :=
  (model.coeff.solve hT).comp (physicalForcingOfSamplingPathCLM T ρ)

set_option maxHeartbeats 1600000 in
@[simp] theorem solveSamplingRectangleCLM_apply
    (model : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T)
    (w : C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)) :
    model.solveSamplingRectangleCLM hT w = model.coeff.solve hT (physicalForcingOfSamplingPath w) := rfl

/-- The precise joint state readout in Eq. (51), as two continuous rectangles. -/
noncomputable def physicalStateRectanglesCLM (T : ℝ) (ρ : Measure (X × Z)) :
    PhysicalForcing T ρ →L[ℝ]
      C((Icc (0:ℝ) T) × Depth,ForwardDataHilbert ρ) ×
        C((Icc (0:ℝ) T) × Depth,AdjointDataHilbert ρ) :=
  (responsePathToRectangleCLM (ContinuousLinearMap.fst ℝ
    (DepthResponse (ForwardDataHilbert ρ)) (DepthResponse (AdjointDataHilbert ρ)))).prod
    (responsePathToRectangleCLM (ContinuousLinearMap.snd ℝ
      (DepthResponse (ForwardDataHilbert ρ)) (DepthResponse (AdjointDataHilbert ρ))))

/-- The precise terminal forward coordinate in Eq. (52). -/
noncomputable def physicalTerminalForwardCLM (T : ℝ) (ρ : Measure (X × Z)) :
    PhysicalForcing T ρ →L[ℝ] ResponsePath T (ForwardDataHilbert ρ) :=
  pathOperator (ContinuousMap.const _ ((ContinuousMap.evalCLM ℝ responseDepthOne).comp
    (ContinuousLinearMap.fst ℝ (DepthResponse (ForwardDataHilbert ρ))
      (DepthResponse (AdjointDataHilbert ρ)))))

omit [CompleteSpace Z] in
@[simp] theorem physicalStateRectanglesCLM_apply
    (g : PhysicalForcing T ρ) (t : Icc (0:ℝ) T) (s : Depth) :
    ((physicalStateRectanglesCLM T ρ g).1 (t,s) = (g t).1 s) ∧
      ((physicalStateRectanglesCLM T ρ g).2 (t,s) = (g t).2 s) := ⟨rfl,rfl⟩

omit [CompleteSpace Z] in
@[simp] theorem physicalTerminalForwardCLM_apply (g : PhysicalForcing T ρ) (t : Icc (0:ℝ) T) :
    physicalTerminalForwardCLM T ρ g t = (g t).1 responseDepthOne := rfl

/-- The paper's joint (G,H,Q) range with both state variables
uncurried to the physical rectangle. -/
abbrev PhysicalJointRectangularResponse (T : ℝ) (ρ : Measure (X × Z))
    (μ₀ : Measure (ParameterPath Θ)) :=
  (C((Icc (0:ℝ) T) × Depth,ForwardDataHilbert ρ) ×
    C((Icc (0:ℝ) T) × Depth,AdjointDataHilbert ρ)) ×
      ResponsePath T (InitialParameterHilbert μ₀)

noncomputable def physicalJointRectangularResponseCLM (T : ℝ) (ρ : Measure (X × Z))
    (μ₀ : Measure (ParameterPath Θ)) :
    PhysicalResponse T ρ μ₀ →L[ℝ] PhysicalJointRectangularResponse T ρ μ₀ :=
  ((physicalStateRectanglesCLM T ρ).comp (ContinuousLinearMap.fst ℝ
    (PhysicalForcing T ρ) (ResponsePath T (InitialParameterHilbert μ₀)))).prod
      (ContinuousLinearMap.snd ℝ (PhysicalForcing T ρ) (ResponsePath T (InitialParameterHilbert μ₀)))

/-- Read both literal rectangles from the exact physical linear comparison. -/
noncomputable def stateRectanglesOfSamplingCLM
    (model : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T) :
    C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ) →L[ℝ]
      C((Icc (0:ℝ) T) × Depth,ForwardDataHilbert ρ) ×
        C((Icc (0:ℝ) T) × Depth,AdjointDataHilbert ρ) :=
  (physicalStateRectanglesCLM T ρ).comp ((ContinuousLinearMap.fst ℝ (PhysicalForcing T ρ)
    (ResponsePath T (InitialParameterHilbert μ₀))).comp (model.solveSamplingRectangleCLM hT))

/-- Read the terminal trajectory from that same physical response. -/
noncomputable def terminalForwardOfSamplingCLM
    (model : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T) :
    C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ) →L[ℝ]
      ResponsePath T (ForwardDataHilbert ρ) :=
  (physicalTerminalForwardCLM T ρ).comp ((ContinuousLinearMap.fst ℝ (PhysicalForcing T ρ)
    (ResponsePath T (InitialParameterHilbert μ₀))).comp (model.solveSamplingRectangleCLM hT))

set_option maxHeartbeats 1600000 in
/-- Joint (G,H,Q) and forward terminal Gaussianity for the same actual
forcing law. The lemma uses the exact deterministic solution and allows
degenerate variances in all its continuous linear readouts. -/
theorem gaussianPhysicalResponse_and_terminalForward
    (model : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T)
    [MeasurableSpace C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)]
    [BorelSpace C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ)]
    [MeasurableSpace (PhysicalResponse T ρ μ₀)] [BorelSpace (PhysicalResponse T ρ μ₀)]
    [MeasurableSpace (PhysicalJointRectangularResponse T ρ μ₀)]
    [BorelSpace (PhysicalJointRectangularResponse T ρ μ₀)]
    [MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ))]
    [BorelSpace (ResponsePath T (ForwardDataHilbert ρ))]
    (ν : Measure C((Icc (0:ℝ) T) × Depth,SamplingProfileSpace ρ))
    (hν : CenteredGaussianDualCharacteristic ν) :
    CenteredGaussianDualCharacteristic (ν.map (model.solveSamplingRectangleCLM hT)) ∧
    CenteredGaussianDualCharacteristic (ν.map ((physicalJointRectangularResponseCLM T ρ μ₀).comp
      (model.solveSamplingRectangleCLM hT))) ∧
    CenteredGaussianDualCharacteristic (ν.map (model.terminalForwardOfSamplingCLM hT)) :=
  ⟨hν.map _,hν.map _,hν.map _⟩

end PhysicalResponseModel
end CompositionalNetwork.CLT
