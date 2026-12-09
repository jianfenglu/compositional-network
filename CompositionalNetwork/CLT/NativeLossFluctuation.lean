import CompositionalNetwork.CLT.NativeTerminalLossData
import CompositionalNetwork.CLT.NativeWidthSameLabelCoupling
import CompositionalNetwork.CLT.WeakMovingNormTails
import CompositionalNetwork.CLT.PredictionGaussianDifference
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Actual Corollary 4.6 and Remark 4.7, from the native terminal
weak limit. The quadratic error is paid by the already weakly
convergent terminal path norm, not by an unproved uniform moment. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

section Generic
variable {T : ℝ} {H E : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def cltLossObserverCLM
    (lift : H →L[ℝ] E) (r : ResponsePath T E) : ResponsePath T H →L[ℝ] ResponsePath T ℝ :=
  { toFun := cltLossObserver lift r
    map_add' := fun g h => ContinuousMap.ext fun t => by
      change ⟪r t,lift (g t+h t)⟫_ℝ = ⟪r t,lift (g t)⟫_ℝ+⟪r t,lift (h t)⟫_ℝ
      rw [map_add,inner_add_right]
    map_smul' := fun c g => ContinuousMap.ext fun t => by
      change ⟪r t,lift (c • g t)⟫_ℝ = c * ⟪r t,lift (g t)⟫_ℝ
      rw [map_smul,real_inner_smul_right]
    cont := continuous_cltLossObserver lift r }

/-- The literal linear and quadratic time path from the exact expansion. -/
noncomputable def cltScaledLossPath (lift : H →L[ℝ] E) (r : ResponsePath T E) (L : ℕ+)
    (g : ResponsePath T H) : ResponsePath T ℝ :=
  cltLossObserver lift r g +
    ⟨fun t => ‖g t‖^2 / (2*Real.sqrt (L.val:ℝ)),(g.continuous.norm.pow 2).div_const _⟩

theorem continuous_cltScaledLossPath (lift : H →L[ℝ] E) (r : ResponsePath T E) (L : ℕ+) :
    Continuous (cltScaledLossPath lift r L) := by
  apply (continuous_cltLossObserver lift r).add
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval.norm.pow 2).div_const _

private theorem dist_cltScaledLossPath_observer_le
    (lift : H →L[ℝ] E) (r : ResponsePath T E) (L : ℕ+) (g : ResponsePath T H) :
    dist (cltLossObserver lift r g) (cltScaledLossPath lift r L g) ≤
      ‖g‖^2 / (2*Real.sqrt (L.val:ℝ)) := by
  rw [dist_comm,dist_eq_norm]
  change ‖cltLossObserver lift r g +
      (⟨fun t => ‖g t‖^2 / (2*Real.sqrt (L.val:ℝ)),_⟩ : ResponsePath T ℝ) -
      cltLossObserver lift r g‖ ≤ _
  rw [add_sub_cancel_left]
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖‖g t‖^2 / (2*Real.sqrt (L.val:ℝ))‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm g t) 2) (by positivity)

variable [MeasurableSpace (ResponsePath T H)] [BorelSpace (ResponsePath T H)]
  [MeasurableSpace (ResponsePath T ℝ)] [BorelSpace (ResponsePath T ℝ)]

/-- The quadratic part of the exact loss path vanishes in probability
on the same terminal path law. -/
theorem cltScaledLossPath_tendsto_of_terminalLimit
    (lift : H →L[ℝ] E) (r : ResponsePath T E)
    (P : ℕ → ProbabilityMeasure (ResponsePath T H)) (Q : ProbabilityMeasure (ResponsePath T H))
    (hQ : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun n => (P n).map (continuous_cltScaledLossPath lift r (samplingWidth n)).measurable.aemeasurable)
      atTop (𝓝 (Q.map (continuous_cltLossObserver lift r).measurable.aemeasurable)) := by
  let L := samplingWidth
  let R (_ : ℕ) := cltLossObserver lift r
  let U (n : ℕ) := cltScaledLossPath lift r (L n)
  letI : ∀ n, IsProbabilityMeasure (P n : Measure (ResponsePath T H)) := fun _ => inferInstance
  have hR (n : ℕ) : Measurable (R n) := (continuous_cltLossObserver lift r).measurable
  have hU (n : ℕ) : Measurable (U n) := (continuous_cltScaledLossPath lift r (L n)).measurable
  have hWidth : Tendsto (fun n => ((L n).val:ℝ)) atTop atTop := by
    have hs : StrictMono (fun n : ℕ => n+1) := fun _ _ h => Nat.add_lt_add_right h 1
    exact tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop
  have hDist (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => (P n : Measure (ResponsePath T H)) {g | δ ≤ dist (R n g) (U n g)})
        atTop (𝓝 0) := by
    let S (n : ℕ) := Real.sqrt ((2*δ)*Real.sqrt ((L n).val:ℝ))
    have hS : Tendsto S atTop atTop := Real.tendsto_sqrt_atTop.comp
      ((Real.tendsto_sqrt_atTop.comp hWidth).const_mul_atTop (by positivity))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (norm_tail_tendsto_zero_of_weak P Q hQ S hS) (fun _ => zero_le _)
    intro n
    apply measure_mono
    intro g hg
    have hk := hg.trans (dist_cltScaledLossPath_observer_le lift r (L n) g)
    change Real.sqrt ((2*δ)*Real.sqrt ((L n).val:ℝ)) ≤ ‖g‖
    rw [Real.sqrt_le_left (norm_nonneg _)]
    have hpos : 0 < 2*Real.sqrt ((L n).val:ℝ) :=
      mul_pos (by norm_num) (Real.sqrt_pos.2 (Nat.cast_pos.2 (L n).pos))
    nlinarith only [(le_div_iff₀ hpos).1 hk]
  exact weak_sameLabel_pair_of_distance_tail (fun n => (P n : Measure (ResponsePath T H)))
    R U hR hU _ (cltLossObserver_weak_convergence lift r hQ) hDist

end Generic

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)


local instance nativeLossForwardPathMeasurableSpace : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
local instance nativeLossForwardPathBorelSpace : BorelSpace (ResponsePath T (ForwardDataHilbert ρ)) := ⟨rfl⟩
local instance nativeLossRealPathMeasurableSpace : MeasurableSpace (ResponsePath T ℝ) := borel _
local instance nativeLossRealPathBorelSpace : BorelSpace (ResponsePath T ℝ) := ⟨rfl⟩

set_option maxHeartbeats 1000000 in
/-- The original scaled loss trajectory is the pushforward of the
terminal state law under the exact same-data expansion. Its limit
is the centered Gaussian residual readout from Corollary 4.6. -/
theorem nativeCorollary46_of_terminalLimit
    (Q : ProbabilityMeasure (ResponsePath T (ForwardDataHilbert ρ)))
    (hQ : Tendsto (fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)) atTop (𝓝 Q))
    (hGaussian : CenteredGaussianDualCharacteristic
      (Q : Measure (ResponsePath T (ForwardDataHilbert ρ)))) :
    let r := continuumTerminalResidualPath hρ h hReg
    let L (n : ℕ) := samplingWidth n
    Tendsto (fun n => (nativeTerminalPredictionPathLaw hρ h hReg N (L n)).map
      (continuous_cltScaledLossPath (terminalDataLift ρ) r (L n)).measurable.aemeasurable) atTop
      (𝓝 (Q.map (continuous_cltLossObserver (terminalDataLift ρ) r).measurable.aemeasurable)) ∧
    CenteredGaussianDualCharacteristic (Measure.map
      (cltLossObserver (terminalDataLift ρ) r) (Q : Measure (ResponsePath T (ForwardDataHilbert ρ)))) ∧
    (∀ (L : ℕ+) (a : Fin L → Θ) t,
      cltScaledLossPath (terminalDataLift ρ) r L (nativeTerminalPredictionPath hρ h hReg N L a) t =
        Real.sqrt (L.val:ℝ) *
          (populationLoss ρ hρ L V φ (fun b => (hReg.state_lipschitz b).continuous) (N.trained L t a) -
            continuumLoss ρ (z t))) := by
  dsimp only
  refine ⟨cltScaledLossPath_tendsto_of_terminalLimit _ _ _ _ hQ,
    hGaussian.map (cltLossObserverCLM (terminalDataLift ρ) (continuumTerminalResidualPath hρ h hReg)),
    ?_⟩
  intro L a t
  exact (nativeScaledPopulationLoss_exactExpansion hρ h hReg N L a t).symm

/-- Exact changed scaling from Remark 4.7 when the continuum loss at
the selected time is zero. -/
theorem nativeVanishingContinuumLoss_scale
    (t : Icc (0:ℝ) T) (h0 : continuumLoss ρ (z t) = 0)
    (L : ℕ+) (a : Fin L → Θ) :
    (L.val:ℝ) *
      populationLoss ρ hρ L V φ (fun b => (hReg.state_lipschitz b).continuous) (N.trained L t a) =
      ‖nativeTerminalPredictionPath hρ h hReg N L a t‖^2 / 2 := by
  have h0' := continuumLoss_eq_terminalResidual_sq hρ h hReg t
  rw [h0] at h0'
  have hz : continuumTerminalResidual hρ h hReg t = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (continuumTerminalResidual hρ h hReg t)]
  rw [nativeFiniteLoss_eq_terminalResidual_add hρ h hReg N L a t, hz,zero_add,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt (L.val:ℝ))⁻¹),
    mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),norm_terminalDataLift]
  have hne : (L.val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr L.pos.ne'
  field_simp

/-- The actual fixed-time population loss at width scale has the precise
quadratic observation of the native terminal Gaussian law. -/
theorem nativeRemark47_of_terminalLimit
    (Q : ProbabilityMeasure (ResponsePath T (ForwardDataHilbert ρ)))
    (hQ : Tendsto (fun n => nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)) atTop (𝓝 Q))
    (t : Icc (0:ℝ) T) (h0 : continuumLoss ρ (z t) = 0) :
    let f (g : ResponsePath T (ForwardDataHilbert ρ)) := ‖g t‖^2/2
    let hF : Continuous f := ((continuous_eval_const t).norm.pow 2).div_const 2
    Tendsto (fun n => (nativeTerminalPredictionPathLaw hρ h hReg N (samplingWidth n)).map
      hF.measurable.aemeasurable) atTop (𝓝 (Q.map hF.measurable.aemeasurable)) ∧
      (∀ (L : ℕ+) (a : Fin L → Θ), (L.val:ℝ) *
        populationLoss ρ hρ L V φ (fun b => (hReg.state_lipschitz b).continuous) (N.trained L t a) =
          f (nativeTerminalPredictionPath hρ h hReg N L a)) := by
  dsimp only
  have hf : Continuous (fun g : ResponsePath T (ForwardDataHilbert ρ) => ‖g t‖^2/2) :=
    ((continuous_eval_const t).norm.pow 2).div_const 2
  exact ⟨ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQ hf,
    nativeVanishingContinuumLoss_scale hρ h hReg N t h0⟩

end CompositionalNetwork.CLT
