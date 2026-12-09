import CompositionalNetwork.CLT.NativeWeightedColumns
import CompositionalNetwork.CLT.NativeWeightedResponseNorm
import CompositionalNetwork.CLT.WeightedSampledParameterOperators
import CompositionalNetwork.CLT.WeightedInitializedMoment
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! First actual fixed-time receiver for (225): the (G,C) branch. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open PhysicalResponseModel
open scoped NNReal ENNReal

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

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

local instance : IsProbabilityMeasure (ρ.map Prod.fst) :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

local instance : SecondCountableTopology (ForwardDataHilbert ρ) := by
  unfold ForwardDataHilbert
  infer_instance

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4096 in
set_option maxSynthPendingDepth 3 in
/-- The physical forward-parameter error, with the exact centered
population readout, at a specified incoming prefix. The forcing columns
are the actual continuum-label replays of the very same model. This
proves a width-independent fourth-moment constant for this branch. -/
theorem nativeWeightedForwardParameter_fourthMoment
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {K : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K) (hMom : InitialPathMoment μ₀)
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) :
    ∃ (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
      (w : ∀ L : ℕ+, Fin L → Θ → PhysicalForcing T ρ) (C : ℝ)
      (hR : ∀ (t : Icc (0:ℝ) T) (s : Depth) v,
        Continuous (fun a => m.weightedForwardParameterReadout hT t s a v))
      (hB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedForwardParameterReadout hT t s a‖ ≤
        (K:ℝ)*(‖m.point.profile hT‖*‖m.coeff.solve hT‖)),
      0 ≤ C ∧
      (∀ (t : Icc (0:ℝ) T) s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP) ∧
      (∀ (L : ℕ+) (j : Fin L) (a : Θ) (t : Icc (0:ℝ) T) (s : Depth),
        ((w L j a) t).1 s = forcingWeight L j s • (F t (layerDepth L j) a).fst ∧
        ((w L j a) t).2 s = forcingWeight L j s • (F t (layerDepth L j) a).snd) ∧
      ∀ (L : ℕ+) (t : Icc (0:ℝ) T) (k : Fin (L.val+1)),
        let I : Finset (Fin L) := Finset.univ.filter (fun i => i.val < k.val)
        let R (i : Fin L) := m.weightedForwardParameterReadout hT t (layerDepth L i)
        let E := weightedCenteredResponseError L I μ₀ R
          ((K:ℝ)*(‖m.point.profile hT‖*‖m.coeff.solve hT‖))
          (fun i => hR t (layerDepth L i)) (fun i => hB t (layerDepth L i))
          (fun a => (Real.sqrt (L.val:ℝ))⁻¹ • ∑ j, w L j (a j))
        (∫ a, ‖E a‖^4 ∂independentInitializationLaw L μ₀) ≤ C/(L.val:ℝ)^2 := by
  obtain ⟨F,W,w,hW,hFc,hF,hCol,hColumn⟩ := nativeWeightedColumns_of_physicalModel hT hρ hReg hMom hsol m
  obtain ⟨_,_,hG,_⟩ := hsol.sampling_characteristic_moduli hT hρ hReg hMom
    m.G m.characteristic_zero m.characteristic_deriv
  let B := (K:ℝ)*(‖m.point.profile hT‖*‖m.coeff.solve hT‖)
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hc (t : Icc (0:ℝ) T) (s : Depth) (v : PhysicalForcing T ρ) :
      Continuous (fun a => m.weightedForwardParameterReadout hT t s a v) := by
    have hm := (m.weightedForwardParameterMatrix_geometry hReg t s (hG t t.property s).1).1
    have hv : Continuous (fun a => m.responseRepresentative hT v t (s,a)) :=
      ((m.responseRepresentative hT v) t).continuous.comp (continuous_const.prodMk continuous_id)
    simp only [weightedForwardParameterReadout,ContinuousLinearMap.comp_apply,
      weightedParameterResponseEval_apply]
    exact hm.clm_apply hv
  have hB (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) :
      ‖m.weightedForwardParameterReadout hT t s a‖ ≤ B := by
    have hA := (m.weightedForwardParameterMatrix_geometry hReg t s (hG t t.property s).1).2 a
    have hV := m.norm_weightedParameterResponseEval_le hT t s a
    exact ((m.forward_parameter_matrix t (s,a)).opNorm_comp_le _).trans
      (mul_le_mul hA hV (norm_nonneg _) K.coe_nonneg)
  refine ⟨F,w,(4:ℝ)^8*(2*B*W)^4,hc,hB,
    by positivity,hF,hColumn,?_⟩
  intro L t k
  letI : MeasurableSpace (ForwardDataHilbert ρ) := borel _
  letI : BorelSpace (ForwardDataHilbert ρ) := ⟨rfl⟩
  let I : Finset (Fin L) := Finset.univ.filter (fun i => i.val < k.val)
  let R (i : Fin L) := m.weightedForwardParameterReadout hT t (layerDepth L i)
  exact weightedResponse_fourthMoment_initializedLaw (E:=PhysicalForcing T ρ) (H:=ForwardDataHilbert ρ)
    L I μ₀ R hB₀ hW (fun i => hc t (layerDepth L i)) (fun i => hB t (layerDepth L i)) (w L)
    (fun j => (hCol L j).1) (fun j => (hCol L j).2.1)
    (fun j => (hCol L j).2.2.1) (fun j => (hCol L j).2.2.2)

end CompositionalNetwork.CLT
