module

public import CompositionalNetwork.LLN.TrainedParameterCoupling

@[expose] public section

/-! # Proposition 3.3 and Theorem 3.4
The finite dynamics, auxiliary dynamics, both auxiliary estimates,
and all transfers are the checked versions of the manuscript. The
single rate constant is independent of initialization, time and layer count.
-/
open MeasureTheory Set Filter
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

private theorem integrable_sq_of_continuous_pair
    {Ω E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup E] (ξ : Measure Ω) [IsProbabilityMeasure ξ]
    {f g : Ω → E} (hf : Continuous f) (hg : Continuous g)
    {B₁ B₂ : ℝ} (hB₁ : ∀ ω, ‖f ω‖ ≤ B₁) (hB₂ : ∀ ω, ‖g ω‖ ≤ B₂) :
    Integrable (fun ω => ‖f ω - g ω‖ ^ 2) ξ :=
  Integrable.of_bound (((hf.sub hg).norm.pow 2).aestronglyMeasurable) ((B₁ + B₂) ^ 2)
    (Eventually.of_forall (fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hB₁ ω) (hB₂ ω))) 2))

set_option maxHeartbeats 2800000 in
/-- All trained quantitative bounds in Proposition 3.3 and Theorem 3.4,
including the terminal network output. Expectations are inside their own
time/layer/data quantifiers and are always under the same initialization law. -/
theorem trainedCompositionalLLN_on_data_support
    {T : ℝ} (hT : 0 ≤ T)
    {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMoment : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) (a₀ : Θ) :
    let hφ := hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    let hd := fun a => hφ.differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))
    ∃ (C : ℝ) (G : ℝ → Depth → Θ → Θ) (F : (L : ℕ+) → ℝ → (Fin L → Θ) → (Fin L → Θ)),
      0 ≤ C ∧
      (∀ s a, G 0 s a = a) ∧
      (∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => G u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t) ∧
      (∀ L a, F L 0 a = a) ∧
      (∀ L a t, t ∈ Icc 0 T → HasDerivWithinAt (fun t => F L t a)
        (layerVelocity ρ hρ L V φ hφ (F L t a)) (Icc 0 T) t) ∧
      ∀ (L : ℕ+) t, t ∈ Icc (0 : ℝ) T →
        let ξ := independentInitializationLaw L μ₀
        (parameterCouplingError ξ L.val
          (fun t j a => F L t a j - auxiliaryTrainingParameters L G t a j) t ≤ C / (L.val : ℝ)) ∧
        (∀ (x : X), x ∈ (ρ.map Prod.fst).support → ∀ i : Fin (L.val + 1),
          (∫ a, ‖forwardState L φ (F L t a) (V x) i -
            forwardState L φ (auxiliaryTrainingParameters L G t a) (V x) i‖ ^ 2 ∂ξ) ≤ C / (L.val : ℝ)) ∧
        (∀ xy : X × Z, xy ∈ ρ.support → ∀ i : Fin (L.val + 1),
          (∫ a, ‖networkAdjoint L φ hd (F L t a) (V xy.1) xy.2 i -
            p t (parameterCouplingDepth L i) xy.1 xy.2‖ ^ 2 ∂ξ) ≤ C / (L.val : ℝ)) ∧
        (∀ (x : X), x ∈ (ρ.map Prod.fst).support → ∀ i : Fin (L.val + 1),
          (∫ a, ‖forwardState L φ (F L t a) (V x) i -
            z t (parameterCouplingDepth L i) x‖ ^ 2 ∂ξ) ≤ C / (L.val : ℝ)) ∧
        (∀ (x : X), x ∈ (ρ.map Prod.fst).support →
          (∫ a, ‖networkOutput L φ (F L t a) (V x) - z t 1 x‖ ^ 2 ∂ξ) ≤ C / (L.val : ℝ)) := by
  intro hφ hd
  classical
  obtain ⟨C₀, G, F, hC₀, hG0, hGD, hGC, hF0, hFD, hFC, hParam⟩ :=
    trainedParameterCoupling_on_data_support hT hρ K hReg hMoment h a₀
  obtain ⟨Gf, Cf, hCf, hGf₀, hGfD, hGf⟩ := auxiliaryForward_LLN_on_data_support hT hρ K hReg hMoment h a₀
  obtain ⟨Ga, Ca, hCa, hGa₀, hGaD, hGa⟩ := auxiliaryAdjoint_LLN_on_data_support hT hρ K hReg hMoment h a₀
  obtain ⟨Ba, _, H, hBa, _, hH0, hHD, _, hHT, _, _⟩ := h.actual_coordinateCharacteristic hT hρ K hReg
  obtain ⟨D, hD, hSpace⟩ := h.depthVelocity_Lipschitz hρ K hReg
  have sameG (J₀ : ℝ → Depth → Θ → Θ)
      (hJ₀ : ∀ s a, J₀ 0 s a = a)
      (hJD : ∀ s a t, t ∈ Icc (0 : ℝ) T → HasDerivWithinAt (fun u => J₀ u s a)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (J₀ t s a)) (Icc 0 T) t)
      (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) (a : Θ) : J₀ t s a = G t s a := by
    have K := norm_characteristic_sub_le hD hSpace s s (hJD s a) (hGD s a) t ht
    simp only [hJ₀, hG0, sub_self, norm_zero, abs_zero, add_zero, zero_mul] at K
    exact sub_eq_zero.mp (norm_le_zero_iff.mp K)
  obtain ⟨R, hR⟩ := hρ.bddAbove_image ((V.continuous.comp continuous_fst).norm.continuousOn)
  obtain ⟨S, hS⟩ := hρ.bddAbove_image (continuous_snd.norm.continuousOn)
  let M := Real.exp K * R + S
  let CQ := (Real.exp K * max 1 (K : ℝ)) ^ 2
  let CP := 3 * (Real.exp K * max 1 ((K : ℝ) * (Real.exp K * M))) ^ 2 * (2 * CQ + 1)
  let C₁ := CQ * C₀
  let C₂ := 2 * (CP * C₀ + Ca)
  let C₃ := 2 * (C₁ + Cf)
  let C := C₀ + C₁ + C₂ + C₃
  have hCQ : 0 ≤ CQ := sq_nonneg _
  have hCP : 0 ≤ CP := by dsimp only [CP]; positivity
  have hC₁ : 0 ≤ C₁ := mul_nonneg hCQ hC₀
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let Bf := ∫ xy : X × Z, (K : ℝ) * (Real.exp K * (Real.exp K * ‖V xy.1‖ + ‖xy.2‖)) ∂ρ
  have hBf : 0 ≤ Bf := integral_nonneg (fun _ => by positivity)
  refine ⟨C, G, F, hC, hG0, hGD, hF0, hFD, ?_⟩
  intro L t ht ξ
  let θf (a : Fin L → Θ) := F L t a
  let θa (a : Fin L → Θ) := auxiliaryTrainingParameters L G t a
  have hFct : Continuous θf :=
    (hFC L).comp (continuous_const.prodMk continuous_id :
      Continuous (fun a : Fin L → Θ => ((⟨t, ht⟩ : Icc 0 T), a)))
  have hAct : Continuous θa := by
    apply continuous_pi
    intro j
    exact hGC.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_apply j)) :
      Continuous (fun a : Fin L → Θ => ((⟨t, ht⟩ : Icc 0 T), layerDepth L j, a j)))
  have hBoundParam (a : Fin L → Θ) (j : Fin L) : ‖θf a j - θa a j‖ ≤ (Bf + Ba) * T := by
    have hFt (u : ℝ) (hu : u ∈ Icc 0 T) :
        HasDerivWithinAt (fun r => F L r a j) (layerVelocity ρ hρ L V φ hφ (F L u a) j) (Icc 0 T) u :=
      (hasDerivWithinAt_pi.mp (hFD L a u hu)) j
    have hN (u : ℝ) (_ : u ∈ Icc 0 T) :
        ‖layerVelocity ρ hρ L V φ hφ (F L u a) j‖ ≤ Bf :=
      norm_layerVelocity_le ρ hρ L V φ hφ K.coe_nonneg hReg.zero hReg.state_bound hReg.parameter_bound _ _
    have hf := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hFt hN ⟨le_rfl,hT⟩ ht
    have ha := hHT t ht 0 ⟨le_rfl,hT⟩ (layerDepth L j) (a j)
    rw [sameG H hH0 hHD t ht, hH0] at ha
    simp only [sub_zero, abs_of_nonneg ht.1] at ha
    simp only [hF0, sub_zero, Real.norm_of_nonneg ht.1] at hf
    calc
      _ ≤ ‖θf a j - a j‖ + ‖θa a j - a j‖ := by
        simpa only [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (θf a j - a j) (a j - θa a j)
      _ ≤ Bf * t + Ba * t := add_le_add hf ha
      _ = (Bf + Ba) * t := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.2 (add_nonneg hBf hBa)
  have hI (j : Fin L) : Integrable (fun a => ‖θf a j - θa a j‖ ^ 2) ξ := by
    apply Integrable.of_bound
      ((((continuous_apply j).comp hFct).sub ((continuous_apply j).comp hAct)).norm.pow 2).aestronglyMeasurable
      (((Bf + Ba) * T) ^ 2)
    filter_upwards [] with a
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBoundParam a j) 2
  have hFwd (x : X) (i : Fin (L.val + 1)) :
      Continuous (fun a => forwardState L φ (θf a) (V x) i) :=
    continuous_forwardState_composed L hReg hFct continuous_const i
  have hAux (x : X) (i : Fin (L.val + 1)) :
      Continuous (fun a => forwardState L φ (θa a) (V x) i) :=
    continuous_forwardState_composed L hReg hAct continuous_const i
  have hFwdB (θ : Fin L → Θ) (x : X) (i : Fin (L.val + 1)) :
      ‖forwardState L φ θ (V x) i‖ ≤ Real.exp K * ‖V x‖ :=
    norm_forwardState_le_exp φ K.coe_nonneg hReg.zero hd hReg.state_bound L θ (V x) i
  have hPart (x : X) (i : Fin (L.val + 1)) :
      (∫ a, ‖forwardState L φ (θf a) (V x) i - forwardState L φ (θa a) (V x) i‖ ^ 2 ∂ξ) ≤
        C₁ / (L.val : ℝ) := by
    have h := finiteForward_sq_expectation_le_parameterCoupling ξ L hReg
      (fun _ => θf) (fun _ => θa) t hI (V x) i
      (integrable_sq_of_continuous_pair ξ (hFwd x i) (hAux x i)
        (fun a => hFwdB (θf a) x i) (fun a => hFwdB (θa a) x i))
    exact h.trans ((mul_le_mul_of_nonneg_left (hParam L t ht) hCQ).trans_eq (by unfold C₁; ring))
  have hForward (x : X) (hx : x ∈ (ρ.map Prod.fst).support) (i : Fin (L.val + 1)) :
      (∫ a, ‖forwardState L φ (θf a) (V x) i - z t (parameterCouplingDepth L i) x‖ ^ 2 ∂ξ) ≤
        C₃ / (L.val : ℝ) := by
    have hB := hGf t ht x hx L i
    have hB' : (∫ a, ‖forwardState L φ (θa a) (V x) i - z t (parameterCouplingDepth L i) x‖ ^ 2 ∂ξ) ≤
      Cf / (L.val : ℝ) := by
      simpa only [θa, auxiliaryTrainingParameters, sameG Gf hGf₀ hGfD t ht] using hB
    exact trainedForward_sq_expectation_le_of_two_errors ξ
      (fun a => forwardState L φ (θf a) (V x) i) (fun a => forwardState L φ (θa a) (V x) i)
      (z t (parameterCouplingDepth L i) x)
      (integrable_sq_of_continuous_pair ξ (hFwd x i) (hAux x i)
        (fun a => hFwdB (θf a) x i) (fun a => hFwdB (θa a) x i))
      (integrable_sq_of_continuous_pair ξ (hAux x i) continuous_const
        (fun a => hFwdB (θa a) x i) (fun _ => le_rfl))
      (integrable_sq_of_continuous_pair ξ (hFwd x i) continuous_const
        (fun a => hFwdB (θf a) x i) (fun _ => le_rfl)) (hPart x i) hB'
  have hAdjoint (xy : X × Z) (hxy : xy ∈ ρ.support) (i : Fin (L.val + 1)) :
      (∫ a, ‖networkAdjoint L φ hd (θf a) (V xy.1) xy.2 i -
        p t (parameterCouplingDepth L i) xy.1 xy.2‖ ^ 2 ∂ξ) ≤ C₂ / (L.val : ℝ) := by
    let x := V xy.1
    let y := xy.2
    let pf (a : Fin L → Θ) := networkAdjoint L φ hd (θf a) x y i
    let pa (a : Fin L → Θ) := networkAdjoint L φ hd (θa a) x y i
    let pc := p t (parameterCouplingDepth L i) xy.1 xy.2
    have hpf : Continuous pf :=
      continuous_networkAdjoint_composed L hReg hd hFct continuous_const continuous_const i
    have hpa : Continuous pa :=
      continuous_networkAdjoint_composed L hReg hd hAct continuous_const continuous_const i
    have hN (θ : Fin L → Θ) : ‖networkAdjoint L φ hd θ x y i‖ ≤
        Real.exp K * (Real.exp K * ‖x‖ + ‖y‖) :=
      norm_networkAdjoint_le φ K.coe_nonneg hReg.zero hd hReg.state_bound L θ x y i
    have hx : ‖x‖ ≤ R := hR ⟨xy,hxy,rfl⟩
    have hy : ‖y‖ ≤ S := hS ⟨xy,hxy,rfl⟩
    have hT (θ : Fin L → Θ) : ‖networkOutput L φ θ x - y‖ ≤ M :=
      (norm_sub_le _ _).trans (add_le_add
        ((hFwdB θ xy.1 (Fin.last L)).trans (mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _))) hy)
    have hZZ (x : Z) (a : Θ) : ‖fderiv ℝ (fun w => continuumStatePartial φ w a) x‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ (hReg.statePartial_state_lipschitz a)
    have hZΘ (x : Z) (a : Θ) : ‖fderiv ℝ (continuumStatePartial φ x) a‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ (hReg.statePartial_parameter_lipschitz x)
    have hI₁ := integrable_sq_of_continuous_pair ξ hpf hpa (fun a => hN (θf a)) (fun a => hN (θa a))
    have hP₁ := finiteAdjoint_sq_expectation_le_parameterCoupling ξ L hReg hZZ hZΘ
      (fun _ => θf) (fun _ => θa) t hI x y i
      (Eventually.of_forall (fun a => max_le (hT (θf a)) (hT (θa a)))) hd hI₁
    have hA₁ : (∫ a, ‖pf a - pa a‖ ^ 2 ∂ξ) ≤ (CP * C₀) / (L.val : ℝ) :=
      hP₁.trans ((mul_le_mul_of_nonneg_left (hParam L t ht) hCP).trans_eq (by ring))
    have hP₂ : (∫ a, ‖pa a - pc‖ ^ 2 ∂ξ) ≤ Ca / (L.val : ℝ) := by
      simpa only [pa, pc, θa, auxiliaryTrainingParameters, x, y, sameG Ga hGa₀ hGaD t ht] using
        hGa t ht xy hxy L i
    exact trainedForward_sq_expectation_le_of_two_errors ξ pf pa pc hI₁
      (integrable_sq_of_continuous_pair ξ hpa continuous_const (fun a => hN (θa a)) (fun _ => le_rfl))
      (integrable_sq_of_continuous_pair ξ hpf continuous_const (fun a => hN (θf a)) (fun _ => le_rfl))
      hA₁ hP₂
  have hL : 0 ≤ (L.val : ℝ) := Nat.cast_nonneg _
  have h₀ : C₀ ≤ C := by dsimp only [C]; linarith
  have h₁ : C₁ ≤ C := by dsimp only [C]; linarith
  have h₂ : C₂ ≤ C := by dsimp only [C]; linarith
  have h₃ : C₃ ≤ C := by dsimp only [C]; linarith
  refine ⟨(hParam L t ht).trans (div_le_div_of_nonneg_right h₀ hL),
    fun x _ i => (hPart x i).trans (div_le_div_of_nonneg_right h₁ hL),
    fun xy hxy i => (hAdjoint xy hxy i).trans (div_le_div_of_nonneg_right h₂ hL),
    fun x hx i => (hForward x hx i).trans (div_le_div_of_nonneg_right h₃ hL), ?_⟩
  intro x hx
  simpa only [networkOutput, parameterCouplingDepth_last] using
    (hForward x hx (Fin.last L)).trans (div_le_div_of_nonneg_right h₃ hL)

end CompositionalNetwork
