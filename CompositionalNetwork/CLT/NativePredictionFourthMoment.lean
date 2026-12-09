import CompositionalNetwork.CLT.NativeFluctuationFourthMoment
import CompositionalNetwork.CLT.PhysicalResponseModel
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Corollary 4.8: the true output Hilbert law inherits C.9's data L⁴
bound. No moment conclusion is taken from weak convergence alone. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal

/-- On a probability data law, the fourth power of the L² norm is
bounded by the integral of the fourth power of the raw data norm. -/
theorem enorm_Lp_two_pow_four_le_lintegral
    {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    {ν : Measure A} [IsProbabilityMeasure ν] (g : Lp E 2 ν) :
    (‖g‖₊ : ℝ≥0∞)^4 ≤ ∫⁻ x, ENNReal.ofReal (‖g x‖^4) ∂ν := by
  have hg : ‖g‖ₑ ≤ eLpNorm g 4 ν := by
    rw [Lp.enorm_def]
    exact eLpNorm_le_eLpNorm_of_exponent_le (μ:=ν) (by norm_num : (2:ℝ≥0∞) ≤ 4)
      (Lp.aestronglyMeasurable g)
  change ‖g‖ₑ^4 ≤ _
  apply (pow_le_pow_left' hg 4).trans_eq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num),
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
  rw [show (1 / (4 : ℝ)) * ((4 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [ENNReal.rpow_ofNat, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Uniform actual C.9 fourth moments at the output layer, now for the
pushforward measure of the actual output Hilbert class. The only receiver
inputs are measurability and a.e. agreement with the real forward sample. -/
theorem nativeForwardOutputLaw_uniform_fourthMoment
    {T : ℝ} (hT : 0 ≤ T) {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ]
    (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀] (hMom : InitialPathMoment μ₀)
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (F : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)
    (Y : ∀ (L : ℕ+), Icc (0:ℝ) T → (Fin L → Θ) → ForwardDataHilbert ρ)
    (hY : ∀ L t, @AEMeasurable _ _ (borel (ForwardDataHilbert ρ)) _ (Y L t) (independentInitializationLaw L μ₀))
    (hYae : ∀ L t a, Y L t a =ᵐ[ρ.map Prod.fst] fun x =>
      forwardGridFluctuation L V φ (F.trained L t a) (z t) (Fin.last L.val) x) :
    ∃ C : ℝ≥0, ∀ L t, (∫⁻ y : ForwardDataHilbert ρ, (‖y‖₊ : ℝ≥0∞)^4
      ∂(@Measure.map _ _ _ (borel (ForwardDataHilbert ρ)) (Y L t) (independentInitializationLaw L μ₀)))
      ≤ (C : ℝ≥0∞) := by
  letI : MeasurableSpace (ForwardDataHilbert ρ) := borel _
  letI : BorelSpace (ForwardDataHilbert ρ) := ⟨rfl⟩
  letI : IsProbabilityMeasure (ρ.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨C,hC,hMomC⟩ := nativeFluctuation_uniform_fourthMoment hT hρ hReg hMom h F
  refine ⟨⟨C,hC⟩,?_⟩
  intro L t
  have hMeas : Measurable (fun y : ForwardDataHilbert ρ => (‖y‖₊ : ℝ≥0∞)^4) := by
    simp only [← ENNReal.coe_pow]
    exact (ENNReal.continuous_coe.comp (continuous_nnnorm.pow 4)).measurable
  rw [lintegral_map' hMeas.aemeasurable (hY L t)]
  rw [← ENNReal.ofReal_eq_coe_nnreal hC]
  apply le_trans _ (hMomC L)
  apply lintegral_mono
  intro a
  have hLp := enorm_Lp_two_pow_four_le_lintegral (Y L t a)
  have hEq : (∫⁻ x, ENNReal.ofReal (‖Y L t a x‖^4) ∂ρ.map Prod.fst) =
      ∫⁻ x, ENNReal.ofReal (‖forwardGridFluctuation L V φ (F.trained L t a) (z t)
        (Fin.last L.val) x‖^4) ∂ρ.map Prod.fst := by
    apply lintegral_congr_ae
    filter_upwards [hYae L t a] with x hx
    rw [hx]
  rw [hEq] at hLp
  apply hLp.trans
  apply le_iSup_of_le t
  exact ((le_iSup (fun i : Fin (L.val+1) =>
    ∫⁻ x, ENNReal.ofReal (‖forwardGridFluctuation L V φ (F.trained L t a) (z t) i x‖^4)
      ∂ρ.map Prod.fst) (Fin.last L.val)).trans le_self_add).trans le_self_add

end CompositionalNetwork.CLT
