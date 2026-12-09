import CompositionalNetwork.CLT.NativeWeightedStateReadouts
import CompositionalNetwork.CLT.WeightedPopulationAverageBound

/-! The (G,A) readout center equals the manuscript's original averaged
Jacobian, not merely an abstract vector integral. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open PhysicalResponseModel
open scoped ENNReal NNReal

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

omit [CompleteSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)] in
private theorem joint_continuumStatePartial_continuous
    (h : ContDiff ℝ 2 (Function.uncurry φ)) :
    Continuous (Function.uncurry (continuumStatePartial φ)) := by
  have hSw : ContDiff ℝ 2 (Function.uncurry (fun (za : Z × Θ) (z : Z) => φ z za.2)) :=
    h.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact (hSw.fderiv (n:=0) (g:=Prod.fst) contDiff_fst (by decide)).continuous

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1000000 in
omit [NormedSpace ℝ X] [BorelSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] in
/-- At any actual incoming depth, abstract Hilbert centering of the
state readout is exactly the coefficient in Proposition 4.3. -/
theorem nativeWeightedForwardA_average_eq
    {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 ≤ T) (t : Icc (0:ℝ) T) (s r : Depth)
    (hz : Continuous (fun x : X => z t s x)) (hG : Continuous (m.G t s))
    {B : ℝ} (S : m.NativeWeightedStateReadouts hT t s r B)
    (w : PhysicalForcing T ρ) :
    (∫ a, S.forwardA a w ∂depthMarginal μ₀ s) =
      m.coeff.A t s (m.weightedForwardResponseEval hT t s w) := by
  let ν := depthMarginal μ₀ s
  let ρX := ρ.map Prod.fst
  letI : IsProbabilityMeasure ρX := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  let g := m.weightedForwardResponseEval hT t s w
  let A (a : Θ) (x : X) := continuumStatePartial φ (z t s x) (m.G t s a)
  let R (a : Θ) (x : X) := A a x (g x)
  have hc : Continuous (Function.uncurry A) :=
    (joint_continuumStatePartial_continuous hReg.smooth).comp
      ((hz.comp continuous_snd).prodMk (hG.comp continuous_fst))
  have hi : Integrable (fun a => S.forwardA a w) ν :=
    Integrable.of_bound (S.continuous_forwardA.clm_apply continuous_const).aestronglyMeasurable
      (B*‖w‖) (Eventually.of_forall (fun a => ((S.forwardA a).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (S.uniform a).1 (norm_nonneg _))))
  have hRow : AEStronglyMeasurable (Function.uncurry R) (ν.prod ρX) := by
    have hPair := hc.aestronglyMeasurable.prodMk ((Lp.aestronglyMeasurable g).comp_snd (μ:=ν))
    exact ((continuous_fst.clm_apply continuous_snd : Continuous
      (fun f : (Z →L[ℝ] Z) × Z => f.1 f.2))).comp_aestronglyMeasurable hPair
  have hB : ∀ᵐ ax ∂ν.prod ρX, ‖R ax.1 ax.2‖ ≤ (K:ℝ)*‖g ax.2‖ :=
    Eventually.of_forall (fun ax => ((A ax.1 ax.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hReg.state_bound _ _) (norm_nonneg _)))
  refine integral_weightedLp_eq_of_pointwise_bound _ _ _ g hi (fun a => S.forward_ae a w)
    ?_ hRow hB
  filter_upwards [m.forward_matrix t s g] with x hx
  rw [hx]
  have hh : Continuous (fun a => continuumStatePartial φ (z t s x) a) :=
    (joint_continuumStatePartial_continuous hReg.smooth).comp (continuous_const.prodMk continuous_id)
  have hQa : Continuous (fun a => A a x) := hh.comp hG
  have hI : Integrable (fun a => A a x) ν := Integrable.of_bound hQa.aestronglyMeasurable
    K (Eventually.of_forall (fun _ => hReg.state_bound _ _))
  let E := ContinuousLinearMap.apply ℝ Z (g x)
  rw [averagedStateJacobian_eq_marginal φ (μ t) s (z t s x) hh,m.characteristic_law t s]
  have hm : (∫ a, continuumStatePartial φ (z t s x) a ∂ν.map (m.G t s)) =
      ∫ a, A a x ∂ν :=
    integral_map hG.measurable.aemeasurable hh.aestronglyMeasurable
  change (∫ a, continuumStatePartial φ (z t s x) a ∂ν.map (m.G t s)) (g x) =
    ∫ a, A a x (g x) ∂ν
  rw [hm]
  exact (E.integral_comp_comm hI).symm

end CompositionalNetwork.CLT
