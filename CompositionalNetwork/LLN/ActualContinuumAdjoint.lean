module

public import CompositionalNetwork.LLN.ActualIntermediateAdjoint
public import CompositionalNetwork.LLN.ActualContinuumForward
public import CompositionalNetwork.LLN.AuxiliaryAdjointTransfer

@[expose] public section

/-!
# Lemma 3.2 for the original auxiliary process

The strict-suffix intermediate estimate is combined with the exact B.2
same-label transfer. The actual auxiliary adjoint has its usual random
terminal, and only the intermediate recurrence uses the deterministic
continuum residual. Both auxiliary bounds refer to one characteristic.
-/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal

variable {X Θ d : Type*} [Fintype d]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [SecondCountableTopology (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]

local notation "Z" => EuclideanSpace ℝ d

set_option maxHeartbeats 1500000 in
/-- Lemma 3.2 on the original compact data support. The constant is
uniform in depth, training time and sample, and the expectation is
inside the time/layer/data quantifiers. -/
theorem auxiliaryAdjoint_LLN_on_data_support
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMoment : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) (a₀ : Θ) :
    ∃ (G : ℝ → Depth → Θ → Θ) (C : ℝ), 0 ≤ C ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) (xy : X × Z), xy ∈ ρ.support →
        ∀ (L : ℕ+) (j : Fin (L.val + 1)),
          let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun a =>
            (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
              (differentiable_id.prodMk (differentiable_const (c := a)))
          (∫ θ, ‖networkAdjoint L φ hDiff (fun i => G t (layerDepth L i) (θ i)) (V xy.1) xy.2 j -
            p t (llnDepthGrid L j) xy.1 xy.2‖ ^ 2 ∂(independentInitializationLaw L μ₀)) ≤ C / (L.val : ℝ)) := by
  obtain ⟨R, hR⟩ := hρ.bddAbove_image ((V.continuous.comp continuous_fst).norm.continuousOn)
  obtain ⟨S, hS⟩ := hρ.bddAbove_image (continuous_snd.norm.continuousOn)
  let R₀ : ℝ := max 0 R
  let S₀ : ℝ := max 0 S
  let M₁ := Real.exp K * R₀
  let M := M₁ + S₀
  obtain ⟨M₂, hEnv⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  let C₀ := Real.exp K * max 1 ((K : ℝ) * (Real.exp K * M))
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Real.exp_nonneg _) ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _))
  obtain ⟨F, CF, hCF, hF0, hFD, hFL⟩ :=
    auxiliaryForward_LLN_of_actual_continuum hT hρ K hReg hMoment h a₀ (R := R₀)
  obtain ⟨G, CI, hCI, hG0, hGD, hIL⟩ := intermediateAdjoint_LLN_on_data_support hT hρ K hReg hMoment h
  obtain ⟨_, _, H, _, _, hH0, hHD, _, _, hHC, _⟩ := h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨D, hD, hSpace⟩ := h.depthVelocity_Lipschitz hρ K hReg
  have hGsame (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (s : Depth) (a : Θ) :
      G t s a = H t s a := by
    have H := norm_characteristic_sub_le hD hSpace s s (hGD s a) (hHD s a) t ht
    simp only [hG0, hH0, sub_self, norm_zero, abs_zero, add_zero, zero_mul] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  have hFsame (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (s : Depth) (a : Θ) :
      F t s a = G t s a := by
    have H := norm_characteristic_sub_le hD hSpace s s (hFD s a) (hGD s a) t ht
    simp only [hF0, hG0, sub_self, norm_zero, abs_zero, add_zero, zero_mul] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  refine ⟨G, 12 * C₀ ^ 2 * CF + 2 * CI, by positivity, hG0, hGD, ?_⟩
  intro t ht xy hxy L j
  let ν := independentInitializationLaw L μ₀
  let θ (i : Fin L) (a : Fin L → Θ) := G t (layerDepth L i) (a i)
  let q (j : Fin (L.val + 1)) := z t (llnDepthGrid L j) xy.1
  let p₀ (j : Fin (L.val + 1)) := p t (llnDepthGrid L j) xy.1 xy.2
  have hx : ‖V xy.1‖ ≤ R₀ := (hR ⟨xy, hxy, rfl⟩).trans (le_max_right _ _)
  have hy : ‖xy.2‖ ≤ S₀ := (hS ⟨xy, hxy, rfl⟩).trans (le_max_right _ _)
  obtain ⟨hZB, hPB⟩ := finiteSolution_profile_bounds h K hReg t ht
  have hq (r : Fin (L.val + 1)) : ‖q r‖ ≤ M₁ := by
    let s : Depth := ⟨llnDepthGrid L r, llnDepthGrid_mem_unitInterval L r⟩
    have hs : (s : ℝ) ≤ 1 := s.property.2
    have H := hZB s xy.1
    have H' : ‖q r‖ ≤ R₀ * Real.exp K :=
      H.trans (mul_le_mul hx
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hs K.coe_nonneg).trans_eq (mul_one _)))
        (Real.exp_nonneg _) (le_max_left _ _))
    exact H'.trans_eq (mul_comm _ _)
  letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure ⟨t, ht⟩
  have hp (r : Fin (L.val + 1)) : ‖p₀ r‖ ≤ (M₂ : ℝ) := by
    let s : Depth := ⟨llnDepthGrid L r, llnDepthGrid_mem_unitInterval L r⟩
    exact norm_le_on_support_of_ae ρ
      (continuumAdjoint_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
        hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz
        hReg.state_bound (h.forward t ht) (h.adjoint t ht) hPB s)
      ((hEnv _ _ hZB hPB).mono (fun _ m => m s)) xy hxy
  have hGM (s : Depth) : Measurable (G t s) := by
    let e : Θ → Icc (0 : ℝ) T × Depth × Θ := fun a => (⟨t, ht⟩, s, a)
    have he : Continuous e := continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have hh : Measurable (fun a => H t s a) := (hHC.comp he).measurable
    rw [← show H t s = G t s from funext (fun a => (hGsame t ht s a).symm)]
    exact hh
  have hθ (i : Fin L) : Measurable (θ i) := (hGM _).comp (measurable_pi_apply i)
  have hFF (r : Fin (L.val + 1)) :
      (∫ a, ‖forwardState L φ (fun i => θ i a) (V xy.1) r - q r‖ ^ 2 ∂ν) ≤ CF / (L.val : ℝ) := by
    have H := hFL t ht xy.1 hx L r
    simpa only [hFsame t ht, θ, q, ν] using H
  have hII (r : Fin (L.val + 1)) :
      (∫ a, ‖backwardState L (fun i => continuumStatePartial φ (q i.castSucc) (θ i a))
        (q (Fin.last L) - xy.2) r - p₀ r‖ ^ 2 ∂ν) ≤ CI / (L.val : ℝ) := by
    have H := hIL t ht xy hxy L r
    have hGrid (i : Fin L) : llnDepthGrid L i.castSucc = (layerDepth L i : ℝ) := rfl
    simpa only [q, p₀, θ, ν, llnDepthGrid_last, hGrid] using H
  have hTransfer := auxiliaryAdjoint_transfer_of_intermediate (μ := ν)
    L K hReg θ hθ (V xy.1) xy.2 q p₀ hq hp hFF hII j
  refine hTransfer.trans ?_
  dsimp only [C₀, M, M₁]
  have hExpo : Real.exp K * ‖V xy.1‖ ≤ Real.exp K * R₀ :=
    mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)
  have hCsim : Real.exp K *
      max 1 ((K : ℝ) * (Real.exp K * (max (Real.exp K * ‖V xy.1‖) (Real.exp K * R₀) + ‖xy.2‖))) ≤
      Real.exp K * max 1 ((K : ℝ) * (Real.exp K * (Real.exp K * R₀ + S₀))) := by
    rw [max_eq_right hExpo]
    gcongr
  gcongr

end CompositionalNetwork
