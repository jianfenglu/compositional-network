import CompositionalNetwork.CLT.NativeResponseGridRows
import CompositionalNetwork.CLT.NativeWeightedFiveVanishing

/-! Identify the five norms controlled by the actual native C.10 theorem
with the centered vector sums in the C.12 finite-grid comparison. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal BigOperators

private theorem weightedCenteredResponseError_eq_rowSum
    {Θ E H : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [SecondCountableTopology Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [SecondCountableTopology H]
    (L : ℕ+) (I : Finset (Fin L)) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (R : Fin L → Θ → E →L[ℝ] H) (B : ℝ) (hR : ∀ i v, Continuous (fun a => R i a v))
    (hB : ∀ i a, ‖R i a‖ ≤ B) (W : (Fin L → Θ) → E) (a : Fin L → Θ)
    (u v : Fin L → H) (hu : ∀ i, R i (a i) (W a) = u i)
    (hv : ∀ i, (∫ b, R i b (W a) ∂depthMarginal μ₀ (layerDepth L i)) = v i) :
    weightedCenteredResponseError L I μ₀ R B hR hB W a =
      ∑ j ∈ I, (L.val : ℝ)⁻¹ • (u j-v j) := by
  rw [weightedCenteredResponseError,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ContinuousLinearMap.sub_apply,averagedWeightedReadout_apply,hu j,hv j]

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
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
local instance : SecondCountableTopology (AdjointDataHilbert ρ) := by
  unfold AdjointDataHilbert
  infer_instance

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
set_option maxSynthPendingDepth 3 in
omit [NormedSpace ℝ X] in
theorem nativeTraining_centeredSelectorRows
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) (hT : 0 ≤ T)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hFc : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (M : ℝ)
    (S : ∀ (t : Icc (0:ℝ) T) (s r : Depth), m.NativeWeightedStateReadouts hT t s r M)
    (hC : ∀ (t : Icc (0:ℝ) T) (s : Depth) w, Continuous (fun a => m.weightedForwardParameterReadout hT t s a w))
    (hD : ∀ (t : Icc (0:ℝ) T) (s : Depth) w, Continuous (fun a => m.weightedAdjointParameterReadout hT t s a w))
    (hCB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedForwardParameterReadout hT t s a‖ ≤ M)
    (hDB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedAdjointParameterReadout hT t s a‖ ≤ M)
    (L : ℕ+) (t : Icc (0:ℝ) T) (k : Fin (L.val+1)) (a : Fin L → Θ)
    (JA : Fin L → ForwardDataHilbert ρ →L[ℝ] ForwardDataHilbert ρ)
    (JH : Fin L → AdjointDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ)
    (JB : Fin L → ForwardDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ)
    (hJA : ∀ (j : Fin L) u, JA j u =ᵐ[ρ.map Prod.fst] fun x =>
      continuumStatePartial φ (z t (layerDepth L j) x) (m.G t (layerDepth L j) (a j)) (u x))
    (hJH : ∀ (j : Fin L) u, JH j u =ᵐ[ρ] fun xy =>
      (continuumStatePartial φ (z t (layerDepth L j) xy.1) (m.G t (layerDepth L j) (a j))).adjoint (u xy))
    (hJB : ∀ (j : Fin L) u, JB j u =ᵐ[ρ] fun xy =>
      (stateStatePartial φ (z t (layerDepth L j) xy.1,m.G t (layerDepth L j) (a j)) (u xy.1)).adjoint
        (p t (layerDepth L j) xy.1 xy.2))
    (hCenters : ∀ (s r : Depth) (w : PhysicalForcing T ρ),
      (∫ a, (S t s r).forwardA a w ∂depthMarginal μ₀ s) =
        m.coeff.A t s (m.weightedForwardResponseEval hT t s w) ∧
      (∫ a, (S t s r).adjointA a w ∂depthMarginal μ₀ s) =
        m.coeff.Aadj t s (m.weightedAdjointResponseEval hT t r w) ∧
      (∫ a, (S t s r).adjointB a w ∂depthMarginal μ₀ s) =
        m.cross_matrix t s (m.weightedForwardResponseEval hT t s w)) :
    let W (a : Fin L → Θ) := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hFc a)
    let w := W a
    let Y := m.coeff.solve hT w
    let g := (Y.1 t).1
    let v := (Y.1 t).2
    let q := m.responseRepresentative hT w t
    let pre := (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k.val)
    let suf := (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val)
    let E := nativeWeightedFiveErrorNorm m hT F hFc M S hC hD hCB hDB L t k a
    let s := layerDepth L
    let r (j : Fin L) := nativeLayerGridDepth L j.succ
    let b := (L.val : ℝ)⁻¹
    ‖∑ j ∈ pre, b • (JA j (g (s j))-m.coeff.A t (s j) (g (s j)))‖ = E 0 ∧
    ‖∑ j ∈ pre, b • (m.forward_parameter_matrix t (s j,a j) (q (s j,a j))-
      m.instantParameterC hT w t (s j))‖ = E 1 ∧
    ‖∑ j ∈ suf, b • (JH j (v (r j))-m.coeff.Aadj t (s j) (v (r j)))‖ = E 2 ∧
    ‖∑ j ∈ suf, b • (JB j (g (s j))-m.cross_matrix t (s j) (g (s j)))‖ = E 3 ∧
    ‖∑ j ∈ suf, b • (m.adjoint_parameter_matrix t (s j,a j) (q (s j,a j))-
      m.instantParameterD hT w t (s j))‖ = E 4 := by
  let W (a : Fin L → Θ) := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hFc a)
  let w := W a
  let Y := m.coeff.solve hT w
  let g := (Y.1 t).1
  let v := (Y.1 t).2
  let q := m.responseRepresentative hT w t
  let s := layerDepth L
  let r (j : Fin L) := nativeLayerGridDepth L j.succ
  let I := (Finset.univ : Finset (Fin L)).filter (fun j => j.val < k.val)
  let J := (Finset.univ : Finset (Fin L)).filter (fun j => k.val ≤ j.val)
  let S₀ (j : Fin L) := S t (s j) (r j)
  have hP0 (j : Fin L) : (S₀ j).forwardA (a j) w = JA j (g (s j)) := by
    apply Lp.ext
    have hu := (S₀ j).forward_ae (a j) w
    rw [weightedForwardResponseEval_apply] at hu
    exact hu.trans (hJA j (g (s j))).symm
  have hP2 (j : Fin L) : (S₀ j).adjointA (a j) w = JH j (v (r j)) := by
    apply Lp.ext
    have hu := (S₀ j).adjoint_ae (a j) w
    rw [weightedAdjointResponseEval_apply] at hu
    exact hu.trans (hJH j (v (r j))).symm
  have hP3 (j : Fin L) : (S₀ j).adjointB (a j) w = JB j (g (s j)) := by
    apply Lp.ext
    have hu := (S₀ j).cross_ae (a j) w
    rw [weightedForwardResponseEval_apply] at hu
    exact hu.trans (hJB j (g (s j))).symm
  have hAvg (j : Fin L) :
      (∫ a, (S₀ j).forwardA a w ∂depthMarginal μ₀ (s j)) = m.coeff.A t (s j) (g (s j)) ∧
      (∫ a, (S₀ j).adjointA a w ∂depthMarginal μ₀ (s j)) = m.coeff.Aadj t (s j) (v (r j)) ∧
      (∫ a, (S₀ j).adjointB a w ∂depthMarginal μ₀ (s j)) = m.cross_matrix t (s j) (g (s j)) := by
    simpa only [S₀,weightedForwardResponseEval_apply,weightedAdjointResponseEval_apply] using hCenters (s j) (r j) w
  dsimp only
  unfold nativeWeightedFiveErrorNorm
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact congrArg norm (weightedCenteredResponseError_eq_rowSum L I μ₀
      (fun i => (S₀ i).forwardA) M (fun i _ => (S₀ i).continuous_forwardA.clm_apply continuous_const)
      (fun i x => ((S₀ i).uniform x).1) W a _ _ hP0 (fun j => (hAvg j).1)).symm
  · simp only [weightedCenteredResponseError,Finset.smul_sum,ContinuousLinearMap.sub_apply,
      averagedWeightedReadout_apply,weightedForwardParameterReadout,ContinuousLinearMap.comp_apply,
      weightedParameterResponseEval_apply,PhysicalResponseModel.instantParameterC]
    rfl
  · exact congrArg norm (weightedCenteredResponseError_eq_rowSum L J μ₀
      (fun i => (S₀ i).adjointA) M (fun i _ => (S₀ i).continuous_adjointA.clm_apply continuous_const)
      (fun i x => ((S₀ i).uniform x).2.1) W a _ _ hP2 (fun j => (hAvg j).2.1)).symm
  · exact congrArg norm (weightedCenteredResponseError_eq_rowSum L J μ₀
      (fun i => (S₀ i).adjointB) M (fun i _ => (S₀ i).continuous_adjointB.clm_apply continuous_const)
      (fun i x => ((S₀ i).uniform x).2.2) W a _ _ hP3 (fun j => (hAvg j).2.2)).symm
  · simp only [weightedCenteredResponseError,Finset.smul_sum,ContinuousLinearMap.sub_apply,
      averagedWeightedReadout_apply,weightedAdjointParameterReadout,ContinuousLinearMap.comp_apply,
      weightedParameterResponseEval_apply,PhysicalResponseModel.instantParameterD]
    rfl


end CompositionalNetwork.CLT

