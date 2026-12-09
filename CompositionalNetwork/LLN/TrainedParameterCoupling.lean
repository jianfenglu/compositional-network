module

public import CompositionalNetwork.LLN.ParameterCouplingActual
public import CompositionalNetwork.LLN.ActualContinuumAdjoint
public import CompositionalNetwork.LLN.ActualContinuumForward
public import CompositionalNetwork.ContinuumDepthQuantitative

@[expose] public section

/-! # The original trained parameter coupling (32)
Both auxiliary estimates are on the same characteristic labels. Their
separate witnesses agree with the canonical continuous characteristic
by coordinate ODE uniqueness, so there is no independent resampling.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace CompositionalNetwork

variable {X Θ d : Type*} [Fintype d]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [SecondCountableTopology (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]

local notation "Z" => EuclideanSpace ℝ d

set_option maxHeartbeats 2200000 in
/-- Equation (32) of Proposition 3.3 for the actual original finite
training and the exact characteristic auxiliary law of the paper.
One constant works for every layer count and every time in [0,T]. -/
theorem trainedParameterCoupling_on_data_support
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMoment : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) (a₀ : Θ) :
    let hφ := hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    ∃ (C : ℝ) (G : ℝ → Depth → Θ → Θ) (F : (L : ℕ+) → ℝ → (Fin L → Θ) → (Fin L → Θ)),
      0 ≤ C ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      Continuous (fun pt : Icc (0 : ℝ) T × Depth × Θ => G pt.1 pt.2.1 pt.2.2) ∧
      (∀ L a, F L 0 a = a) ∧
      (∀ L a t, t ∈ Icc 0 T → HasDerivWithinAt (fun t => F L t a)
        (layerVelocity ρ hρ L V φ hφ (F L t a)) (Icc 0 T) t) ∧
      (∀ (L : ℕ+), Continuous (fun ta : Icc (0 : ℝ) T × (Fin L → Θ) => F L ta.1 ta.2)) ∧
      ∀ (L : ℕ+) t, t ∈ Icc (0 : ℝ) T →
        parameterCouplingError (independentInitializationLaw L μ₀) L.val
          (fun t j a => F L t a j - auxiliaryTrainingParameters L G t a j) t ≤ C / (L.val : ℝ) := by
  intro hφ
  classical
  obtain ⟨_, _, G, _, _, hG0, hGD, _, _, hGC, _⟩ := h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨Gf, Cf, hCf, hGf₀, hGfD, hGf⟩ := auxiliaryForward_LLN_on_data_support hT hρ K hReg hMoment h a₀
  obtain ⟨Ga, Ca, hCa, hGa₀, hGaD, hGa⟩ := auxiliaryAdjoint_LLN_on_data_support hT hρ K hReg hMoment h a₀
  obtain ⟨D, hD, hSpace⟩ := h.depthVelocity_Lipschitz hρ K hReg
  have hfEq (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) (a : Θ) : Gf t s a = G t s a := by
    have K := norm_characteristic_sub_le hD hSpace s s (hGfD s a) (hGD s a) t ht
    simp only [hGf₀, hG0, sub_self, norm_zero, abs_zero, add_zero, zero_mul] at K
    exact sub_eq_zero.mp (norm_le_zero_iff.mp K)
  have haEq (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) (a : Θ) : Ga t s a = G t s a := by
    have K := norm_characteristic_sub_le hD hSpace s s (hGaD s a) (hGD s a) t ht
    simp only [hGa₀, hG0, sub_self, norm_zero, abs_zero, add_zero, zero_mul] at K
    exact sub_eq_zero.mp (norm_le_zero_iff.mp K)
  have hProj : ∀ᵐ xy : X × Z ∂ρ, xy.1 ∈ (ρ.map Prod.fst).support :=
    (ae_map_iff measurable_fst.aemeasurable (Measure.isClosed_support (μ := ρ.map Prod.fst)).measurableSet).mp
      (ρ.map Prod.fst).support_mem_ae
  have hAuxF (t : ℝ) (ht : t ∈ Icc 0 T) (L : ℕ+) (j : Fin L) : ∀ᵐ xy : X × Z ∂ρ,
      (∫ a, ‖forwardState L φ (auxiliaryTrainingParameters L G t a) (V xy.1) j.castSucc -
        z t (layerDepth L j) xy.1‖ ^ 2 ∂independentInitializationLaw L μ₀) ≤ Cf / (L.val : ℝ) := by
    filter_upwards [hProj] with xy hx
    simpa only [auxiliaryTrainingParameters, hfEq t ht] using hGf t ht xy.1 hx L j.castSucc
  have hAuxP (t : ℝ) (ht : t ∈ Icc 0 T) (L : ℕ+) (j : Fin L) : ∀ᵐ xy : X × Z ∂ρ,
      let hd := fun a => hφ.differentiable_one.comp
        (differentiable_id.prodMk (differentiable_const (c := a)))
      (∫ a, ‖networkAdjoint L φ hd (auxiliaryTrainingParameters L G t a) (V xy.1) xy.2 j.succ -
        p t (parameterCouplingDepth L j.succ) xy.1 xy.2‖ ^ 2 ∂independentInitializationLaw L μ₀) ≤
          Ca / (L.val : ℝ) := by
    filter_upwards [ρ.support_mem_ae] with xy hxy
    simpa only [auxiliaryTrainingParameters, haEq t ht] using hGa t ht xy hxy L j.succ
  obtain ⟨R, hR⟩ := hρ.bddAbove_image ((V.continuous.comp continuous_fst).norm.continuousOn)
  obtain ⟨S, hS⟩ := hρ.bddAbove_image (continuous_snd.norm.continuousOn)
  obtain ⟨P, hP⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let B_A : ℝ := (K : ℝ) * P
  have hBA : 0 ≤ B_A := mul_nonneg K.coe_nonneg P.coe_nonneg
  have hPV (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p t s xy.1 xy.2‖ ≤ (P : ℝ) := by
    obtain ⟨hzB, hpB⟩ := finiteSolution_profile_bounds h K hReg t ht
    exact hP _ _ hzB hpB
  have hVB (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) (a : Θ) :
      ‖continuumCoordinateVelocity ρ φ (z t) (p t) s a‖ ≤ B_A :=
    norm_continuumCoordinateVelocity_le (ρ := ρ) φ (z t) (p t) K.coe_nonneg
      hReg.parameter_bound s a ((hPV t ht).mono (fun _ hxy => hxy s))
  have hVcont (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) :
      Continuous (continuumCoordinateVelocity ρ φ (z t) (p t) s) := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨D, hD⟩) ?_).continuous
    intro a b
    simpa only [dist_eq_norm, sub_self, abs_zero, mul_zero, add_zero] using hSpace t ht s s a b
  have hzC (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) : Continuous (fun x : X => z t s x) := by
    letI := h.isProbabilityMeasure ⟨t, ht⟩
    exact continuumForward_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero (h.forward t ht) s
  have hpC (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) : Continuous (fun xy : X × Z => p t s xy.1 xy.2) := by
    letI := h.isProbabilityMeasure ⟨t, ht⟩
    obtain ⟨_, hpB⟩ := finiteSolution_profile_bounds h K hReg t ht
    exact continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
      hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
      (h.forward t ht) (h.adjoint t ht) hpB s
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ xy : X × Z ∂ρ,
      ‖V xy.1‖ ≤ R ∧ ‖xy.2‖ ≤ S ∧ (∀ s : Depth, ‖z t s xy.1‖ ≤ Real.exp K * R) ∧
      (∀ s : Depth, ‖p t s xy.1 xy.2‖ ≤ (P : ℝ)) ∧
      (∀ r s : Depth, ‖p t r xy.1 xy.2 - p t s xy.1 xy.2‖ ≤ B_A * |(r : ℝ) - (s : ℝ)|) := by
    letI := h.isProbabilityMeasure ⟨t, ht⟩
    obtain ⟨hzB, _⟩ := finiteSolution_profile_bounds h K hReg t ht
    filter_upwards [ρ.support_mem_ae, hPV t ht] with xy hxy hpB
    have hx : ‖V xy.1‖ ≤ R := hR ⟨xy, hxy, rfl⟩
    have hy : ‖xy.2‖ ≤ S := hS ⟨xy, hxy, rfl⟩
    refine ⟨hx, hy, ?_, hpB, ?_⟩
    · intro s
      rw [mul_comm]
      refine (hzB s xy.1).trans (mul_le_mul hx ?_ (Real.exp_nonneg _) ((norm_nonneg _).trans hx))
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left s.property.2 K.coe_nonneg).trans_eq (mul_one _))
    · intro r s
      let v (u : ℝ) :=
        if hu : u ∈ unitInterval then
          -(averagedStateJacobian φ (μ t) ⟨u, hu⟩ (z t u xy.1)).adjoint (p t u xy.1 xy.2)
        else 0
      have hd (u : ℝ) (hu : u ∈ unitInterval) :
          HasDerivWithinAt (fun u => p t u xy.1 xy.2) (v u) unitInterval u := by
        dsimp only [v]; rw [dif_pos hu]; exact (h.adjoint t ht).2 ⟨u, hu⟩ xy.1 xy.2
      have hnorm (u : ℝ) (hu : u ∈ unitInterval) : ‖v u‖ ≤ B_A := by
        dsimp only [v]
        rw [dif_pos hu, norm_neg]
        apply (ContinuousLinearMap.le_opNorm _ _).trans
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul (continuumJacobian_norm_le φ (μ t) hReg.state_bound _ _)
          (hpB ⟨u, hu⟩) (norm_nonneg _) K.coe_nonneg
      simpa only [Real.norm_eq_abs] using
        (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm s.property r.property
  obtain ⟨C, F, hC, hF₀, hFD, hFC, hA⟩ := parameterCoupling_actual_training hT ρ hρ V hReg μ₀
    z p G hG0 hGD hGC hVcont hBA hCf hCa hVB hzC hpC hBound hAuxF hAuxP
  exact ⟨C, G, F, hC, hG0, hGD, hGC, hF₀, hFD, hFC, hA⟩

end CompositionalNetwork
