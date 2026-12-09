import CompositionalNetwork.CLT.ActualFluctuationDepthDefects
import CompositionalNetwork.CLT.FluctuationTrainingGronwall
import CompositionalNetwork.CLT.FluctuationRSSEnvelope
import CompositionalNetwork.CLT.NativeFluctuationFamily

/-! Exact C.9 training comparison driven by the population raw envelope. -/
namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped NNReal

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)]
  [SecondCountableTopology (Z →L[ℝ] Z)]

/-- Equation (223) for the actual coupled training family, for every
realization with a square-integrable joint raw forcing envelope. -/
theorem actual_parameterGridFluctuation_bound_of_envelope
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (F : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ+) (a : Fin L → Θ) (W : X × Z → ℝ),
      Integrable (fun xy => W xy ^ 2) ρ →
      (∀ᵐ xy ∂ρ, 0 ≤ W xy ∧ ∀ (t : ℝ) (_ : t ∈ Icc (0:ℝ) T) (i : Fin (L.val+1)),
        ‖forwardRawGridNoise L φ (μ t) (z t) (F.auxVector L t a) i xy.1‖ ≤ W xy ∧
        ‖adjointRawGridNoise L φ (μ t) (z t) (p t) (F.auxVector L t a) i xy.1 xy.2‖ ≤ W xy) →
      ∀ (t : ℝ) (_ : t ∈ Icc (0:ℝ) T) (j : Fin L),
        ‖parameterGridFluctuation L (F.trained L t a) (F.auxVector L t a) j‖ ≤
          C*(1+Real.sqrt (∫ xy, W xy^2 ∂ρ)) := by
  obtain ⟨DF,DP,DD,M,hDF,hDP,hDD,hM,hDepth⟩ :=
    actual_fluctuation_depthDefects hT hρ hReg hMom h
  let hdφ := fun a => (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
    (differentiable_id.prodMk (differentiable_const (c := a)))
  let k := (K:ℝ)
  let E := Real.exp (k+1)
  let Bf := 1+E*(k+DF)
  let Bp := 2+E*(Bf+2*k+k*M*(Bf+1)+k*DP+DD)
  let C := max (k*M) k
  let A := C*(1+2*Bf+2*(Bp+DP))
  have hk : 0 ≤ k := K.coe_nonneg
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hBf : 0 ≤ Bf := by dsimp [Bf]; positivity
  have hBp : 0 ≤ Bp := by dsimp [Bp]; positivity
  have hC : 0 ≤ C := hk.trans (le_max_right _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨Real.exp ((A+1)*T),Real.exp_nonneg _,?_⟩
  intro L a W hW₂ hW t ht j
  let c := Real.sqrt (L.val:ℝ)
  let δ := (L.val:ℝ)⁻¹
  have hc : 0 < c := Real.sqrt_pos.2 (Nat.cast_pos.mpr L.pos)
  have hc1 : c⁻¹ ≤ 1 := by
    have hL : 1 ≤ (L.val:ℝ) := by exact_mod_cast L.pos
    apply (inv_le_one₀ hc).2
    simpa only [c,Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have hcc : c*c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hcδ : c*δ = c⁻¹ := sqrtWidth_mul_inv_width L
  let S := Real.sqrt (∫ xy, W xy^2 ∂ρ)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let Q (u : ℝ) (i : Fin L) :=
    parameterGridFluctuation L (F.trained L u a) (F.auxVector L u a) i
  let Qd (u : ℝ) (i : Fin L) :=
    c • (layerVelocity ρ hρ L V φ (hReg.smooth.of_le (by decide)) (F.trained L u a) i -
      continuumCoordinateVelocity ρ φ (z u) (p u) (layerDepth L i) (F.auxVector L u a i))
  have hQi (u : ℝ) (i : Fin L) : ‖Q u i‖ ≤ ‖Q u‖ := norm_le_pi_norm (Q u) i
  have h0 : Q 0 = 0 := funext (F.parameterGridFluctuation_initial L a)
  have hQd (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) : HasDerivWithinAt Q (Qd u) (Icc 0 T) u :=
    hasDerivWithinAt_pi.mpr (fun i => F.parameterEquation L a i u hu)
  have hRate (u : ℝ) (hu : u ∈ Icc (0:ℝ) T) :
      ‖Qd u‖ ≤ A*(‖Q u‖+(1+S)) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A*(‖Q u‖+(1+S)))).mpr
    intro i
    let s := layerDepth L i
    let θ := F.trained L u a
    let a' := F.auxVector L u a
    let Zf (xy : X × Z) := forwardState L φ θ (V xy.1) i.castSucc
    let Pf (xy : X × Z) := networkAdjoint L φ hdφ θ (V xy.1) xy.2 i.succ
    let q := ‖Q u‖
    have hq : 0 ≤ q := norm_nonneg _
    have hprofiles : ∀ᵐ xy ∂ρ, ‖Zf xy-z u s xy.1‖ ≤ c⁻¹*Bf*(1+q+W xy) ∧
      ‖Pf xy-p u s xy.1 xy.2‖ ≤ c⁻¹*(Bp+DP)*(1+q+W xy) := by
      filter_upwards [hW,ρ.support_mem_ae] with xy hw hxy
      have hx : xy.1 ∈ (ρ.map Prod.fst).support := by
        rw [Measure.support_eq_forall_isOpen]
        intro U hUx hU
        rw [Measure.map_apply measurable_fst hU.measurableSet]
        exact (Measure.mem_support_iff_forall _).mp hxy _ ((hU.preimage continuous_fst).mem_nhds hUx)
      let U := 1+q+W xy
      have hU : 0 ≤ U := by dsimp [U]; linarith only [hq,hw.1]
      have hmW : W xy ≤ U := by dsimp [U]; linarith only [hq]
      have hmq : q ≤ U := by dsimp [U]; linarith only [hw.1]
      have hU1 : 1 ≤ U := by dsimp [U]; linarith only [hq,hw.1]
      obtain ⟨hPM,hCell⟩ := hDepth u hu
      have hzB := forwardGridFluctuation_bound_of_forcing hReg h u hu L θ a' xy.1
        hw.1 hq hDF (fun j => (hw.2 u hu j).1) (hQi u) (fun j => (hCell L j).1 xy.1 hx)
      have hZ : ∀ j, ‖forwardGridFluctuation L V φ θ (z u) j xy.1‖ ≤ Bf*U := by
        intro j
        apply (hzB j).trans
        change W xy + E*(k*W xy+k*q+DF) ≤ Bf*U
        have hSum : k*W xy+k*q+DF ≤ (k+DF)*U := by
          have hWq : W xy+q ≤ U := by dsimp [U]; linarith
          have h₁ := mul_le_mul_of_nonneg_left hWq hk
          have h₂ := mul_le_mul_of_nonneg_left hU1 hDF
          nlinarith only [h₁,h₂]
        exact ((add_le_add hmW (mul_le_mul_of_nonneg_left hSum hE))).trans_eq
          (by dsimp [Bf]; ring)
      have hpB := adjointGridFluctuation_bound_of_forcing hReg h u hu L θ a' hdφ xy.1 xy.2
        hw.1 hq hDD hDP hM (mul_nonneg hBf hU) (fun j => (hw.2 u hu j).2) (hQi u) hZ
        (fun j => hPM ⟨_,llnDepthGrid_mem_unitInterval L j⟩ xy hxy)
        (fun j => ((hCell L j).2 xy hxy).1) (fun j => ((hCell L j).2 xy hxy).2)
      have hP : ‖adjointGridFluctuation L V φ hdφ θ (p u) i.succ xy.1 xy.2‖ ≤ Bp*U := by
        apply (hpB _).trans
        change 2*W xy + E*(Bf*U+k*(2*W xy)+k*M*(Bf*U+q)+k*DP+DD) ≤ _
        have h₁ := mul_le_mul_of_nonneg_left hmW (by norm_num : (0:ℝ) ≤ 2)
        have h₂ := mul_le_mul_of_nonneg_left h₁ hk
        have h₃ := mul_le_mul_of_nonneg_left (add_le_add (le_refl (Bf*U)) hmq) (mul_nonneg hk hM)
        have h₄ := mul_le_mul_of_nonneg_left hU1 (mul_nonneg hk hDP)
        have h₅ := mul_le_mul_of_nonneg_left hU1 hDD
        dsimp only [Bp]
        have hi : Bf*U+k*(2*W xy)+k*M*(Bf*U+q)+k*DP+DD ≤
            (Bf+2*k+k*M*(Bf+1)+k*DP+DD)*U := by nlinarith only [h₂,h₃,h₄,h₅]
        nlinarith only [h₁,mul_le_mul_of_nonneg_left hi hE]
      have hzS : c*‖Zf xy-z u s xy.1‖ ≤ Bf*U := by
        simpa only [forwardGridFluctuation, Zf, s, c, norm_smul,Real.norm_eq_abs,
          abs_of_nonneg hc.le] using hZ i.castSucc
      have hpS : c*‖Pf xy-p u (llnDepthGrid L i.succ) xy.1 xy.2‖ ≤ Bp*U := by
        simpa only [adjointGridFluctuation, Pf,c,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg hc.le] using hP
      have hpD := ((hCell L i).2 xy hxy).1
      have hpD' := mul_le_mul_of_nonneg_left hpD hc.le
      change c*‖p u (llnDepthGrid L i.succ) xy.1 xy.2-p u s xy.1 xy.2‖ ≤ c*(δ*DP) at hpD'
      have hpD'' : c*(δ*DP) ≤ DP := by rw [← mul_assoc,hcδ]; exact mul_le_of_le_one_left hDP hc1
      have hpAll : c*‖Pf xy-p u s xy.1 xy.2‖ ≤ (Bp+DP)*U := by
        have htri := mul_le_mul_of_nonneg_left
          (norm_sub_le_norm_sub_add_norm_sub (Pf xy) (p u (llnDepthGrid L i.succ) xy.1 xy.2)
            (p u s xy.1 xy.2)) hc.le
        rw [mul_add] at htri
        have hDu := mul_le_mul_of_nonneg_left hU1 hDP
        nlinarith only [htri,hpS,hpD'.trans hpD'',hDu]
      refine ⟨?_,?_⟩
      · calc
          _ = c⁻¹*(c*‖Zf xy-z u s xy.1‖) := by rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hzS (inv_nonneg.mpr hc.le)
      · calc
          _ = c⁻¹*(c*‖Pf xy-p u s xy.1 xy.2‖) := by rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpAll (inv_nonneg.mpr hc.le)
    have hDataP : ∀ᵐ xy ∂ρ, ‖p u s xy.1 xy.2‖ ≤ M := by
      filter_upwards [ρ.support_mem_ae] with xy hxy
      exact (hDepth u hu).1 s xy hxy
    letI : IsProbabilityMeasure (μ u) := h.isProbabilityMeasure ⟨u,hu⟩
    have hz : Continuous (fun x : X => z u s x) :=
      continuumForward_continuous_data (μ u) K hReg.state_lipschitz hReg.parameter_lipschitz
        hReg.zero (h.forward u hu) s
    have hp : Continuous (fun xy : X × Z => p u s xy.1 xy.2) :=
      continuumAdjoint_continuous_data (μ u) K hReg.state_lipschitz hReg.parameter_lipschitz
        hReg.zero hReg.statePartial_state_lipschitz hReg.statePartial_parameter_lipschitz hReg.state_bound
        (h.forward u hu) (h.adjoint u hu) (finiteSolution_profile_bounds h K hReg u hu).2 s
    have hV := layerVelocity_continuumVelocity_le_dataRMS ρ hρ L V hReg θ i (a' i) (z u) (p u) s hz hp hDataP
    have hRg := sampling_rms_le_of_ae_le_add ρ (fun xy => ‖Zf xy-z u s xy.1‖) W
      (by positivity : 0 ≤ c⁻¹*Bf) (by positivity : 0 ≤ 1+q) hW₂
      (hprofiles.mono fun xy hxy => ⟨norm_nonneg _,hxy.1⟩)
    have hRp := sampling_rms_le_of_ae_le_add ρ (fun xy => ‖Pf xy-p u s xy.1 xy.2‖) W
      (by positivity : 0 ≤ c⁻¹*(Bp+DP)) (by positivity : 0 ≤ 1+q) hW₂
      (hprofiles.mono fun xy hxy => ⟨norm_nonneg _,hxy.2⟩)
    have hQinv : ‖θ i-a' i‖ = c⁻¹*‖Q u i‖ := by
      rw [show ‖Q u i‖ = c*‖θ i-a' i‖ by simp only [Q,parameterGridFluctuation,θ,a',
        c,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.le],← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]
    change ‖c • (_ - _)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.le]
    apply (mul_le_mul_of_nonneg_left hV hc.le).trans
    have hQi' := mul_le_mul_of_nonneg_left (hQi u i) (inv_nonneg.mpr hc.le)
    have hv := (add_le_add (add_le_add (hQinv.le.trans hQi') hRg) hRp)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hC) hc.le).trans
    dsimp only [A]
    change c*(C*(c⁻¹*q+c⁻¹*Bf*(2*(1+q+S))+c⁻¹*(Bp+DP)*(2*(1+q+S)))) ≤ _
    have hBound : q+Bf*(2*(1+q+S))+(Bp+DP)*(2*(1+q+S)) ≤
        (1+2*Bf+2*(Bp+DP))*(q+(1+S)) := by nlinarith only [hS]
    calc
      _ = C*(q+Bf*(2*(1+q+S))+(Bp+DP)*(2*(1+q+S))) := by
        rw [show c*(C*(c⁻¹*q+c⁻¹*Bf*(2*(1+q+S))+c⁻¹*(Bp+DP)*(2*(1+q+S)))) =
          (c*c⁻¹)*C*(q+Bf*(2*(1+q+S))+(Bp+DP)*(2*(1+q+S))) by ring,hcc,one_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hBound hC).trans_eq (by ring)
  exact (hQi t j).trans ((fluctuationTraining_bound_of_deriv hA (by positivity)
    Q Qd h0 hQd hRate t ht).trans_eq (mul_comm _ _))

end CompositionalNetwork
