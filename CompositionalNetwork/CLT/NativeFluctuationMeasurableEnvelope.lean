import CompositionalNetwork.CLT.ActualFluctuationTraining
import CompositionalNetwork.CLT.ActualFluctuationProfileEnvelope
import CompositionalNetwork.CLT.ActualSamplingDataEnvelopes
import CompositionalNetwork.CLT.FluctuationFourthEnvelope

/-! The measurable envelope behind the original C.9 fourth-moment argument.
Exposing the existing majorant makes the C.12 probability estimate independent
of any unproved measurability of an uncountable supremum. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- The C.9 proof's measurable a.e. majorant of the physical supremum in
(216), with its normalized expected value. Retains the original labels
and both actual data laws. -/
theorem nativeFluctuation_measurable_fourthEnvelope
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (F : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p) :
    let hdφ := fun a => (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c := a)))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ+, ∃ E : (Fin L → Θ) → ℝ≥0∞,
      Measurable E ∧
      (∀ᵐ a ∂independentInitializationLaw L μ₀, (⨆ t : Icc (0:ℝ) T,
        (⨆ i : Fin (L.val+1), ∫⁻ x, ENNReal.ofReal
          (‖forwardGridFluctuation L V φ (F.trained L t a) (z t) i x‖^4) ∂(ρ.map Prod.fst)) +
        (⨆ i : Fin (L.val+1), ∫⁻ xy, ENNReal.ofReal
          (‖adjointGridFluctuation L V φ hdφ (F.trained L t a) (p t) i xy.1 xy.2‖^4) ∂ρ) +
        (⨆ j : Fin L, ENNReal.ofReal
          (‖parameterGridFluctuation L (F.trained L t a) (F.auxVector L t a) j‖^4))) ≤ E a) ∧
      (∫⁻ a, E a ∂independentInitializationLaw L μ₀) ≤ ENNReal.ofReal C := by
  intro hdφ
  obtain ⟨B,hB,hData⟩ := actual_rawGridNoise_dataEnvelopes hT hρ hReg hMom h F
  obtain ⟨CQ,hCQ,hQ⟩ := actual_parameterGridFluctuation_bound_of_envelope hT hρ hReg hMom h F
  obtain ⟨CF,hCF,hF⟩ := actual_gridProfiles_bound_of_envelope hT hρ hReg hMom h F
  let D := CF*(1+CQ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := 144*D^4+8*CQ^4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCeq : ENNReal.ofReal C = 144*ENNReal.ofReal (D^4)+8*ENNReal.ofReal (CQ^4) := by
    dsimp only [C]
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ 144*D^4) (by positivity : 0 ≤ 8*CQ^4),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (144:ℝ)),
      ENNReal.ofReal_mul (by norm_num : 0 ≤ (8:ℝ))]
    simp only [ENNReal.ofReal_ofNat]
  refine ⟨C*(2+2*B),by positivity,?_⟩
  intro L
  obtain ⟨U,W,hU,hW,hUm,hWm,hUb,hWb⟩ := hData L
  let P := independentInitializationLaw L μ₀
  let M (a : Fin L → Θ) (xy : X × Z) := max (U a xy.1) (W a xy)
  have hMU : Measurable (fun axy : (Fin L → Θ) × (X × Z) => U axy.1 axy.2.1) :=
    hU.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm : Measurable (Function.uncurry M) := hMU.max hW
  have hMinner : Measurable (fun a => ∫⁻ xy, (M a xy)^8 ∂ρ) :=
    Measurable.lintegral_prod_right' (hm.pow_const 8)
  have hUInt : Measurable (fun a => ∫⁻ x, (U a x)^8 ∂ρ.map Prod.fst) :=
    Measurable.lintegral_prod_right' (hU.pow_const 8)
  have hmInt : (∫⁻ a, ∫⁻ xy, (M a xy)^8 ∂ρ ∂P) ≤
      ENNReal.ofReal B+ENNReal.ofReal B := by
    apply le_trans (lintegral_mono fun a => ?_)
    · rw [lintegral_add_left hUInt]
      exact add_le_add hUm hWm
    have hUa : Measurable (U a) := hU.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_map (hUa.pow_const 8) measurable_fst]
    have hma : Measurable (fun xy : X × Z => (U a xy.1)^8) :=
      (hUa.comp measurable_fst).pow_const 8
    rw [← lintegral_add_left (g := fun xy => (W a xy)^8) hma]
    apply lintegral_mono
    intro xy
    change (max (U a xy.1) (W a xy))^8 ≤ (U a xy.1)^8+(W a xy)^8
    rcases le_total (U a xy.1) (W a xy) with hle | hle
    · rw [max_eq_right hle]
      exact le_add_self
    · rw [max_eq_left hle]
      exact le_self_add
  have hmFin : (∫⁻ a, ∫⁻ xy, (M a xy)^8 ∂ρ ∂P) ≠ ∞ :=
    ne_of_lt (hmInt.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩))
  have hrec := populationEnvelopeRMS_receipt P ρ M hm hmFin
  have hbound : ∀ᵐ a ∂P,
      (⨆ t : Icc (0:ℝ) T,
        (⨆ i : Fin (L.val+1), ∫⁻ x, ENNReal.ofReal
          (‖forwardGridFluctuation L V φ (F.trained L t a) (z t) i x‖^4) ∂(ρ.map Prod.fst)) +
        (⨆ i : Fin (L.val+1), ∫⁻ xy, ENNReal.ofReal
          (‖adjointGridFluctuation L V φ hdφ (F.trained L t a) (p t) i xy.1 xy.2‖^4) ∂ρ) +
        (⨆ j : Fin L, ENNReal.ofReal
          (‖parameterGridFluctuation L (F.trained L t a) (F.auxVector L t a) j‖^4))) ≤
            ENNReal.ofReal C*(2+∫⁻ xy, (M a xy)^8 ∂ρ) := by
    filter_upwards [hrec] with a ha
    let w (xy : X × Z) := (M a xy).toReal
    let S := Real.sqrt (∫ xy, w xy^2 ∂ρ)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hw : ∀ᵐ xy ∂ρ, 0 ≤ w xy ∧
        ∀ (t : ℝ) (_ : t ∈ Icc (0:ℝ) T) (i : Fin (L.val+1)),
          ‖forwardRawGridNoise L φ (μ t) (z t) (F.auxVector L t a) i xy.1‖ ≤ w xy ∧
          ‖adjointRawGridNoise L φ (μ t) (z t) (p t) (F.auxVector L t a) i xy.1 xy.2‖ ≤ w xy := by
      filter_upwards [ha.1,ρ.support_mem_ae] with xy hfin hxy
      have hx : xy.1 ∈ (ρ.map Prod.fst).support := by
        rw [Measure.support_eq_forall_isOpen]
        intro U hUx hU
        rw [Measure.map_apply measurable_fst hU.measurableSet]
        exact (Measure.mem_support_iff_forall _).mp hxy _ ((hU.preimage continuous_fst).mem_nhds hUx)
      refine ⟨ENNReal.toReal_nonneg,?_⟩
      intro t ht i
      constructor
      · rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
        exact (hUb xy.1 hx a t ht i).trans (le_max_left _ _)
      · rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
        exact (hWb xy hxy a t ht i).trans (le_max_right _ _)
    have hQmean := hQ L a w ha.2.1 hw
    have hg := hF L a w (CQ*(1+S)) (by positivity) hQmean hw
    let b := 2+∫⁻ xy, (M a xy)^8 ∂ρ
    have hM : Measurable (M a) := hm.comp (measurable_const.prodMk measurable_id)
    apply iSup_le
    intro t
    have hR (xy : X × Z) : CF*(1+CQ*(1+S)+w xy) ≤ D*(1+S+w xy) := by
      dsimp only [D]
      have hh : 1+CQ*(1+S)+w xy ≤ (1+CQ)*(1+S+w xy) := by
        nlinarith only [hS,mul_nonneg hCQ (show 0 ≤ w xy from ENNReal.toReal_nonneg)]
      exact (mul_le_mul_of_nonneg_left hh hCF).trans_eq (by ring)
    have hf (i : Fin (L.val+1)) : (∫⁻ x, ENNReal.ofReal
        (‖forwardGridFluctuation L V φ (F.trained L t a) (z t) i x‖^4) ∂(ρ.map Prod.fst)) ≤
          72 * ENNReal.ofReal (D^4)*b := by
      let ff (x : X) := forwardGridFluctuation L V φ (F.trained L t a) (z t) i x
      letI : IsProbabilityMeasure (μ t) := h.isProbabilityMeasure t
      have hCz : Continuous (fun x : X => z t (llnDepthGrid L i) x) :=
        continuumForward_continuous_data (μ t) K hReg.state_lipschitz hReg.parameter_lipschitz
          hReg.zero (h.forward t t.property) ⟨_,llnDepthGrid_mem_unitInterval L i⟩
      have hCf : Continuous (fun x : X => forwardState L φ (F.trained L t a) (V x) i) :=
        (continuous_forwardState L (fun a => (hReg.state_lipschitz a).continuous) (F.trained L t a) i).comp V.continuous
      have hc : Continuous ff := (hCf.sub hCz).const_smul _
      change (∫⁻ x, ENNReal.ofReal (‖ff x‖^4) ∂(ρ.map Prod.fst)) ≤ _
      have hmff : Measurable (fun x : X => ENNReal.ofReal (‖ff x‖^4)) :=
        ENNReal.continuous_ofReal.measurable.comp (hc.norm.pow 4).measurable
      rw [lintegral_map hmff measurable_fst]
      apply lintegral_fluctuation_fourth_le ρ (M a) hM (fun xy => ‖ff xy.1‖) hD hS _ ha.2.2
      filter_upwards [hg] with xy hxy
      exact ⟨norm_nonneg _, ((hxy t t.property i).1).trans (hR xy)⟩
    have hp (i : Fin (L.val+1)) : (∫⁻ xy, ENNReal.ofReal
        (‖adjointGridFluctuation L V φ hdφ (F.trained L t a) (p t) i xy.1 xy.2‖^4) ∂ρ) ≤
          72 * ENNReal.ofReal (D^4)*b := by
      apply lintegral_fluctuation_fourth_le ρ (M a) hM _ hD hS _ ha.2.2
      filter_upwards [hg] with xy hxy
      exact ⟨norm_nonneg _, ((hxy t t.property i).2).trans (hR xy)⟩
    have hq (j : Fin L) : (ENNReal.ofReal
          (‖parameterGridFluctuation L (F.trained L t a) (F.auxVector L t a) j‖^4)) ≤
          8 * ENNReal.ofReal (CQ^4)*b := by
      have hh := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hQmean t t.property j) 4)
      rw [mul_pow,ENNReal.ofReal_mul (by positivity)] at hh
      exact hh.trans ((mul_le_mul_right ha.2.2 _).trans_eq (by dsimp only [b]; ring))
    apply (add_le_add (add_le_add (iSup_le hf) (iSup_le hp)) (iSup_le hq)).trans_eq
    rw [hCeq]
    ring
  refine ⟨(fun a => ENNReal.ofReal C*(2+∫⁻ xy, (M a xy)^8 ∂ρ)),
    measurable_const.mul (measurable_const.add hMinner),hbound,?_⟩
  rw [lintegral_const_mul _ (measurable_const.add hMinner),lintegral_add_left measurable_const]
  simp only [lintegral_const,measure_univ,mul_one]
  have hBeq : ENNReal.ofReal (2+2*B) = 2+(ENNReal.ofReal B+ENNReal.ofReal B) := by
    rw [two_mul,ENNReal.ofReal_add (by norm_num : 0 ≤ (2:ℝ)) (add_nonneg hB hB),
      ENNReal.ofReal_add hB hB]
    simp only [ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_mul hC,hBeq]
  exact mul_le_mul_right (add_le_add le_rfl hmInt) _

end CompositionalNetwork
