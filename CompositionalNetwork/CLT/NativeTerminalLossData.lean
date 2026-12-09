import CompositionalNetwork.CLT.NativePredictionPathLaw
import CompositionalNetwork.CLT.TerminalObservers
import Mathlib.MeasureTheory.Function.L2Space

/-! The genuine terminal residual and the exact (2)/(8) loss expansion on
the original joint data probability, without changing its forward marginal. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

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

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] in
private theorem integral_sq_norm_L2_eq_sq_norm
    {A : Type*} [MeasurableSpace A] {η : Measure A} (g : Lp Z 2 η) :
    (∫ a, ‖g a‖^2 ∂η) = ‖g‖^2 := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

include h hReg in
omit [BorelSpace X] [SecondCountableTopology X] [BorelSpace Z] [SecondCountableTopology Z]
  [ProperSpace Θ] [IsProbabilityMeasure ρ] in
theorem continuumTerminalResidual_continuous_data (t : Icc (0:ℝ) T) :
    Continuous (fun xy : X × Z => p t 1 xy.1 xy.2) := by
  let L : ℕ+ := 1
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun a =>
    ((hReg.smooth.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).differentiable_one.comp
      (differentiable_id.prodMk (differentiable_const (c:=a))))
  have hp := (actualGridDataContinuous h hReg t t.property L 0 hDiff (Fin.last L.val)).2.1
  have hlast : llnDepthGrid L (Fin.last L.val) = 1 := by
    change (L.val:ℝ)/(L.val:ℝ)=1
    exact div_self (Nat.cast_ne_zero.mpr L.pos.ne')
  simpa only [hlast] using hp

include hρ h hReg in
omit [ProperSpace Θ] in
/-- At the original joint data law the solved adjoint boundary is a literal
square-integrable residual; no auxiliary sample or weight is introduced. -/
theorem continuumTerminalResidual_memLp (t : Icc (0:ℝ) T) :
    MemLp (fun xy : X × Z => p t 1 xy.1 xy.2) 2 ρ := by
  have hC := continuumTerminalResidual_continuous_data h hReg t
  obtain ⟨B,hB⟩ := (hρ.image hC).isBounded.exists_norm_le
  exact MemLp.of_bound hC.aestronglyMeasurable B
    ((show ∀ᵐ xy ∂ρ, xy ∈ ρ.support from ρ.support_mem_ae).mono
      fun xy hxy => hB _ ⟨xy,hxy,rfl⟩)

noncomputable def continuumTerminalResidual (t : Icc (0:ℝ) T) : AdjointDataHilbert ρ :=
  (continuumTerminalResidual_memLp hρ h hReg t).toLp _

omit [ProperSpace Θ] in
/-- This is exactly the residual in (7) and (8), as a true class on ρ. -/
theorem continuumTerminalResidual_ae (t : Icc (0:ℝ) T) :
    continuumTerminalResidual hρ h hReg t =ᵐ[ρ] fun xy => z t 1 xy.1-xy.2 := by
  change (continuumTerminalResidual_memLp hρ h hReg t).toLp _ =ᵐ[ρ] _
  filter_upwards [(continuumTerminalResidual_memLp hρ h hReg t).coeFn_toLp] with xy hxy
  exact hxy.trans ((h.adjoint t t.property).1 xy.1 xy.2)

omit [ProperSpace Θ] in
theorem continuous_continuumTerminalResidual :
    Continuous (continuumTerminalResidual hρ h hReg) := by
  obtain ⟨_,_,C,_,_,hC,hT⟩ := h.time_estimates hρ hReg
  apply (LipschitzWith.of_dist_le_mul (K:=⟨C,hC⟩) ?_).continuous
  intro t u
  rw [dist_eq_norm]
  let r := continuumTerminalResidual hρ h hReg
  let M := C * |(t:ℝ)-u|
  have hM : 0 ≤ M := mul_nonneg hC (abs_nonneg _)
  have hBound : ∀ᵐ xy ∂ρ, ‖(r t-r u) xy‖ ≤ M := by
    filter_upwards [ρ.support_mem_ae, Lp.coeFn_sub (r t) (r u),
      (continuumTerminalResidual_memLp hρ h hReg t).coeFn_toLp,
      (continuumTerminalResidual_memLp hρ h hReg u).coeFn_toLp] with xy hx htu ht hu
    rw [htu,Pi.sub_apply,show r t xy = _ from ht,show r u xy = _ from hu]
    exact (hT t t.property u u.property).2.2 (1:Depth) xy hx
  simpa [measureUnivNNReal,M,Real.dist_eq] using Lp.norm_le_of_ae_bound hM hBound

noncomputable def continuumTerminalResidualPath : ResponsePath T (AdjointDataHilbert ρ) :=
  ⟨continuumTerminalResidual hρ h hReg,continuous_continuumTerminalResidual hρ h hReg⟩

omit [ProperSpace Θ] in
theorem continuumLoss_eq_terminalResidual_sq (t : Icc (0:ℝ) T) :
    continuumLoss ρ (z t) = ‖continuumTerminalResidual hρ h hReg t‖^2 / 2 := by
  unfold continuumLoss sampleLoss
  rw [← integral_sq_norm_L2_eq_sq_norm, integral_div]
  congr 1
  exact integral_congr_ae ((continuumTerminalResidual_ae hρ h hReg t).mono
    fun _ hxy => congrArg (fun z : Z => ‖z‖^2) hxy.symm)

set_option maxHeartbeats 900000 in
/-- The finite terminal residual is exactly continuum residual plus the
original scaled forward fluctuation on the original joint law. -/
theorem nativeFiniteLoss_eq_terminalResidual_add (L : ℕ+) (a : Fin L → Θ) (t : Icc (0:ℝ) T) :
    populationLoss ρ hρ L V φ (fun b => (hReg.state_lipschitz b).continuous) (N.trained L t a) =
      ‖continuumTerminalResidual hρ h hReg t + (Real.sqrt (L.val:ℝ))⁻¹ •
        terminalDataLift ρ (nativeTerminalPredictionPath hρ h hReg N L a t)‖^2 / 2 := by
  let g := nativeTerminalPredictionPath hρ h hReg N L a t
  let r := continuumTerminalResidual hρ h hReg t
  let e := terminalDataLift ρ g
  let d := (Real.sqrt (L.val:ℝ))⁻¹
  have hd : Real.sqrt (L.val:ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 L.pos)).ne'
  have hga : g =ᵐ[ρ.map Prod.fst] forwardGridFluctuation L V φ (N.trained L t a) (z t)
      (Fin.last L.val) := by
    change nativeTrainingForwardClass hρ h hReg N t L a (Fin.last L.val) =ᵐ[ρ.map Prod.fst] _
    unfold nativeTrainingForwardClass
    exact MemLp.coeFn_toLp _
  have hg₁ : ∀ᵐ xy ∂ρ, g xy.1 =
      forwardGridFluctuation L V φ (N.trained L t a) (z t) (Fin.last L.val) xy.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hga
  have halign : r + d • e =ᵐ[ρ] fun xy => networkOutput L φ (N.trained L t a) (V xy.1)-xy.2 := by
    filter_upwards [Lp.coeFn_add r (d • e), Lp.coeFn_smul d e,
      terminalDataLift_ae_apply ρ g, hg₁,continuumTerminalResidual_ae hρ h hReg t] with xy ha hs he hg hr
    rw [ha,Pi.add_apply,hs,Pi.smul_apply,he,hg,hr]
    unfold forwardGridFluctuation networkOutput
    have hlast : llnDepthGrid L (Fin.last L.val) = 1 := by
      change (L.val:ℝ)/(L.val:ℝ)=1
      exact div_self (Nat.cast_ne_zero.mpr L.pos.ne')
    rw [hlast,smul_smul,show d * Real.sqrt (L.val:ℝ) = 1 from inv_mul_cancel₀ hd,one_smul]
    abel
  change _ = ‖r+d • e‖^2/2
  rw [populationLoss_eq_half_integral,← integral_sq_norm_L2_eq_sq_norm]
  congr 1
  exact integral_congr_ae (halign.mono fun _ hx => congrArg (fun z : Z => ‖z‖^2) hx.symm)

/-- Corollary 4.6's exact finite data expansion, after actual sqrt(L)
scaling. Both losses here are the original population integrals. -/
theorem nativeScaledPopulationLoss_exactExpansion
    (L : ℕ+) (a : Fin L → Θ) (t : Icc (0:ℝ) T) :
    let g := nativeTerminalPredictionPath hρ h hReg N L a t
    Real.sqrt (L.val:ℝ) *
      (populationLoss ρ hρ L V φ (fun b => (hReg.state_lipschitz b).continuous) (N.trained L t a) -
        continuumLoss ρ (z t)) =
      cltLossObserver (terminalDataLift ρ) (continuumTerminalResidualPath hρ h hReg)
        (nativeTerminalPredictionPath hρ h hReg N L a) t + ‖g‖^2 / (2*Real.sqrt (L.val:ℝ)) := by
  dsimp only
  rw [nativeFiniteLoss_eq_terminalResidual_add hρ h hReg N L a t,
    continuumLoss_eq_terminalResidual_sq hρ h hReg t]
  change _ = ⟪continuumTerminalResidual hρ h hReg t,
    terminalDataLift ρ (nativeTerminalPredictionPath hρ h hReg N L a t)⟫_ℝ + _
  rw [← norm_terminalDataLift ρ (nativeTerminalPredictionPath hρ h hReg N L a t)]
  exact clt_squared_loss_exact_expansion _ _ (Real.sqrt_pos.2 (Nat.cast_pos.2 L.pos)).ne'

end CompositionalNetwork.CLT
