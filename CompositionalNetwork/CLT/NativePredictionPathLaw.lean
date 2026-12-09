import CompositionalNetwork.CLT.NativePredictionPath
import CompositionalNetwork.CLT.NativePredictionFourthMoment
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The native terminal continuous-path law uses the original independent
initialization. Its evaluations inherit the actual C.9 fourth moments. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]

omit [NormedSpace ℝ X] [InnerProductSpace ℝ Z] [CompleteSpace Z] [BorelSpace Z] in
theorem forwardDataHilbert_secondCountable (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] :
    SecondCountableTopology (ForwardDataHilbert ρ) := by
  letI : IsProbabilityMeasure (ρ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ (hReg.smooth.of_le (by decide)) z p)

/-- The exact terminal path probability on the original product of layer labels. -/
noncomputable def nativeTerminalPredictionPathLaw (L : ℕ+) :
    letI : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
    ProbabilityMeasure (ResponsePath T (ForwardDataHilbert ρ)) := by
  let E := ResponsePath T (ForwardDataHilbert ρ)
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let f := nativeTerminalPredictionPath hρ h hReg N L
  have hf : Measurable f := (continuous_nativeTerminalPredictionPath hρ h hReg N L).measurable
  exact ⟨Measure.map f (independentInitializationLaw L μ₀),
    Measure.isProbabilityMeasure_map hf.aemeasurable⟩

variable [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)] in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Time evaluations have uniformly bounded Hilbert fourth moment, with
no additional data representative or path measurability premise. -/
theorem nativeTerminalPredictionPathLaw_eval_uniform_fourthMoment
    (hT : 0 ≤ T) (hMom : InitialPathMoment μ₀) :
    letI : MeasurableSpace (ForwardDataHilbert ρ) := borel _
    letI : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
    ∃ C : ℝ≥0, ∀ (L : ℕ+) t,
       (∫⁻ y : ForwardDataHilbert ρ, (‖y‖₊ : ℝ≥0∞)^4
         ∂Measure.map (fun f : ResponsePath T (ForwardDataHilbert ρ) => f t)
           (nativeTerminalPredictionPathLaw hρ h hReg N L : Measure _)) ≤ ↑C := by
  let H := ForwardDataHilbert ρ
  let E := ResponsePath T H
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let Y (L : ℕ+) (t : Icc (0:ℝ) T) (a : Fin L → Θ) :=
    nativeTrainingForwardClass hρ h hReg N t L a (Fin.last L.val)
  have hY (L : ℕ+) (t : Icc (0:ℝ) T) : AEMeasurable (Y L t) (independentInitializationLaw L μ₀) :=
    ((nativeTrainingForwardClass_joint_continuous hρ h hReg N L (Fin.last L.val)).comp
      (continuous_const.prodMk continuous_id)).measurable.aemeasurable
  have hYae (L : ℕ+) (t : Icc (0:ℝ) T) (a : Fin L → Θ) :
      Y L t a =ᵐ[ρ.map Prod.fst] forwardGridFluctuation L V φ (N.trained L t a) (z t)
        (Fin.last L.val) := MemLp.coeFn_toLp _
  obtain ⟨C,hC⟩ := nativeForwardOutputLaw_uniform_fourthMoment hT hρ hReg hMom h N Y hY hYae
  refine ⟨C,fun L t => ?_⟩
  change (∫⁻ y : H, (‖y‖₊ : ℝ≥0∞)^4 ∂Measure.map (fun f : E => f t)
    (Measure.map (nativeTerminalPredictionPath hρ h hReg N L) (independentInitializationLaw L μ₀))) ≤ ↑C
  rw [Measure.map_map (continuous_eval_const t).measurable
    (continuous_nativeTerminalPredictionPath hρ h hReg N L).measurable]
  exact hC L t

/-- The unscaled terminal difference is an actual L² class. The
shared deterministic continuum prediction cancels. -/
noncomputable def nativeTerminalPredictionDifference
    (L : ℕ+) (t : Icc (0:ℝ) T) (ab : (Fin L → Θ) × (Fin L → Θ)) : ForwardDataHilbert ρ :=
  (Real.sqrt (L.val:ℝ))⁻¹ •
    (nativeTerminalPredictionPath hρ h hReg N L ab.1 t -
      nativeTerminalPredictionPath hρ h hReg N L ab.2 t)

/-- Almost-everywhere identification with the exact two finite terminal outputs. -/
theorem nativeTerminalPredictionDifference_ae
    (L : ℕ+) (t : Icc (0:ℝ) T) (ab : (Fin L → Θ) × (Fin L → Θ)) :
    nativeTerminalPredictionDifference hρ h hReg N L t ab =ᵐ[ρ.map Prod.fst] fun x =>
      forwardState L φ (N.trained L t ab.1) (V x) (Fin.last L.val) -
        forwardState L φ (N.trained L t ab.2) (V x) (Fin.last L.val) := by
  let H := ForwardDataHilbert ρ
  let Y (a : Fin L → Θ) : H := nativeTerminalPredictionPath hρ h hReg N L a t
  let r := Real.sqrt (L.val:ℝ)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 L.property)).ne'
  have hY (a : Fin L → Θ) : Y a =ᵐ[ρ.map Prod.fst]
      forwardGridFluctuation L V φ (N.trained L t a) (z t) (Fin.last L.val) := by
    change nativeTrainingForwardClass hρ h hReg N t L a (Fin.last L.val) =ᵐ[ρ.map Prod.fst] _
    unfold nativeTrainingForwardClass
    exact MemLp.coeFn_toLp _
  change r⁻¹ • (Y ab.1-Y ab.2) =ᵐ[ρ.map Prod.fst] _
  filter_upwards [Lp.coeFn_smul r⁻¹ (Y ab.1-Y ab.2),Lp.coeFn_sub (Y ab.1) (Y ab.2),
    hY ab.1,hY ab.2] with x hx hs h1 h2
  rw [hx,Pi.smul_apply,hs,Pi.sub_apply,h1,h2]
  unfold forwardGridFluctuation
  change r⁻¹ • (r • (_-_) - r • (_-_)) = _
  rw [← smul_sub,smul_smul,inv_mul_cancel₀ hr,one_smul,sub_sub_sub_cancel_right]

/-- Exact width conversion for the L² discrepancy under the product
of the two original initialization laws. -/
theorem nativeTerminalPredictionDifference_sampleMean_eq
    (L : ℕ+) (t : Icc (0:ℝ) T) :
    letI : MeasurableSpace (ForwardDataHilbert ρ) := borel _
    letI : MeasurableSpace (ResponsePath T (ForwardDataHilbert ρ)) := borel _
    let μt := Measure.map (fun f : ResponsePath T (ForwardDataHilbert ρ) => f t)
      (nativeTerminalPredictionPathLaw hρ h hReg N L : Measure _)
    let μL := independentInitializationLaw L μ₀
    (∫ xy : ForwardDataHilbert ρ × ForwardDataHilbert ρ, ‖xy.1-xy.2‖^2 ∂μt.prod μt) =
      (L.val:ℝ) * ∫ ab : (Fin L → Θ) × (Fin L → Θ),
        ‖nativeTerminalPredictionDifference hρ h hReg N L t ab‖^2 ∂μL.prod μL := by
  let H := ForwardDataHilbert ρ
  let E := ResponsePath T H
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : SecondCountableTopology H := forwardDataHilbert_secondCountable ρ
  let α := Fin L → Θ
  let Y (a : α) : H := nativeTerminalPredictionPath hρ h hReg N L a t
  let μL := independentInitializationLaw L μ₀
  let r := Real.sqrt (L.val:ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (Nat.cast_pos.2 L.property)
  have hY : Measurable Y :=
    ((continuous_eval_const t).comp (continuous_nativeTerminalPredictionPath hρ h hReg N L)).measurable
  dsimp only
  have hmap :
      Measure.map (fun f : E => f t) (nativeTerminalPredictionPathLaw hρ h hReg N L : Measure E) =
        Measure.map Y μL := by
    exact Measure.map_map (continuous_eval_const t).measurable
      (continuous_nativeTerminalPredictionPath hρ h hReg N L).measurable
  rw [hmap,Measure.map_prod_map _ _ hY hY]
  have hP : Measurable (Prod.map Y Y) :=
    (hY.comp measurable_fst).prodMk (hY.comp measurable_snd)
  rw [integral_map hP.aemeasurable
    (((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ab
  change ‖Y ab.1-Y ab.2‖^2 = (L.val:ℝ) * ‖r⁻¹ • (Y ab.1-Y ab.2)‖^2
  let w := Y ab.1-Y ab.2
  have hw : r • (r⁻¹ • w) = w := by
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  calc
    ‖w‖^2 = ‖r • (r⁻¹ • w)‖^2 := congrArg (fun z : H => ‖z‖^2) hw.symm
    _ = (L.val:ℝ) * ‖r⁻¹ • w‖^2 := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
      exact congrArg (fun a : ℝ => a * ‖r⁻¹ • w‖^2) (Real.sq_sqrt (Nat.cast_nonneg _))

end CompositionalNetwork.CLT
