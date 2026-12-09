import CompositionalNetwork.CLT.NativeWeightedFiveReadouts
import CompositionalNetwork.CLT.NativeWeightedColumns
import CompositionalNetwork.CLT.NativeWeightedColumnSum
import CompositionalNetwork.CLT.WeightedInitializedMoment
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Apply the same exact centered-column lemma to all five C.10 terms. -/

namespace CompositionalNetwork.CLT
open Set MeasureTheory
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

local instance : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

local instance : IsProbabilityMeasure (ρ.map Prod.fst) :=
  Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

local instance : SecondCountableTopology (ForwardDataHilbert ρ) := by
  unfold ForwardDataHilbert
  infer_instance

local instance : SecondCountableTopology (AdjointDataHilbert ρ) := by
  unfold AdjointDataHilbert
  infer_instance

private noncomputable def forwardGridPrefix (L : ℕ+) (k : Fin (L.val+1)) : Finset (Fin L) :=
  Finset.univ.filter (fun i => i.val < k.val)

private noncomputable def adjointGridSuffix (L : ℕ+) (k : Fin (L.val+1)) : Finset (Fin L) :=
  Finset.univ.filter (fun i => k.val ≤ i.val)

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Simultaneous (225) for all five original sample profiles. Both
(C)/(D) evaluate the canonical parameter response at the same original
label, and every row uses exactly the original common forcing. The
first-label averages are Bochner averages of the corresponding readouts. -/
theorem nativeWeightedFive_fourthMoments
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} (K K₃ : ℝ≥0)
    (hReg : ContinuumResidualRegularity φ K) (hMom : InitialPathMoment μ₀)
    (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (hZZ : ∀ q, ‖stateStatePartial φ q‖ ≤ (K:ℝ))
    (hZΘ : ∀ q, ‖parameterStatePartial φ q‖ ≤ (K:ℝ))
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) :
    ∃ (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
      (hFc : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
      (C B : ℝ)
      (S : ∀ (t : Icc (0:ℝ) T) (s r : Depth), m.NativeWeightedStateReadouts hT t s r B)
      (hC : ∀ (t : Icc (0:ℝ) T) (s : Depth) w,
        Continuous (fun a => m.weightedForwardParameterReadout hT t s a w))
      (hD : ∀ (t : Icc (0:ℝ) T) (s : Depth) w,
        Continuous (fun a => m.weightedAdjointParameterReadout hT t s a w))
      (hCB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a,
        ‖m.weightedForwardParameterReadout hT t s a‖ ≤ B)
      (hDB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a,
        ‖m.weightedAdjointParameterReadout hT t s a‖ ≤ B),
      0 ≤ C ∧
      (∀ (t : Icc (0:ℝ) T) s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP) ∧
      ∀ (L : ℕ+) (t : Icc (0:ℝ) T) (k : Fin (L.val+1)),
        let W (a : Fin L → Θ) := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hFc a)
        let I := forwardGridPrefix L k
        let J := adjointGridSuffix L k
        let S₀ (i : Fin L) := S t (layerDepth L i) (⟨llnDepthGrid L i.succ,llnDepthGrid_mem_unitInterval L i.succ⟩ : Depth)
        let GA := weightedCenteredResponseError L I μ₀ (fun i => (S₀ i).forwardA) B
          (fun i _ => (S₀ i).continuous_forwardA.clm_apply continuous_const)
          (fun i a => ((S₀ i).uniform a).1) W
        let GC := weightedCenteredResponseError L I μ₀ (fun i => m.weightedForwardParameterReadout hT t (layerDepth L i)) B
          (fun i => hC t (layerDepth L i)) (fun i => hCB t (layerDepth L i)) W
        let HA := weightedCenteredResponseError L J μ₀ (fun i => (S₀ i).adjointA) B
          (fun i _ => (S₀ i).continuous_adjointA.clm_apply continuous_const)
          (fun i a => ((S₀ i).uniform a).2.1) W
        let HB := weightedCenteredResponseError L J μ₀ (fun i => (S₀ i).adjointB) B
          (fun i _ => (S₀ i).continuous_adjointB.clm_apply continuous_const)
          (fun i a => ((S₀ i).uniform a).2.2) W
        let HD := weightedCenteredResponseError L J μ₀ (fun i => m.weightedAdjointParameterReadout hT t (layerDepth L i)) B
          (fun i => hD t (layerDepth L i)) (fun i => hDB t (layerDepth L i)) W
        (∫ a, ‖GA a‖^4 ∂independentInitializationLaw L μ₀) ≤ C/(L.val:ℝ)^2 ∧
        (∫ a, ‖GC a‖^4 ∂independentInitializationLaw L μ₀) ≤ C/(L.val:ℝ)^2 ∧
        (∫ a, ‖HA a‖^4 ∂independentInitializationLaw L μ₀) ≤ C/(L.val:ℝ)^2 ∧
        (∫ a, ‖HB a‖^4 ∂independentInitializationLaw L μ₀) ≤ C/(L.val:ℝ)^2 ∧
        (∫ a, ‖HD a‖^4 ∂independentInitializationLaw L μ₀) ≤ C/(L.val:ℝ)^2 := by
  obtain ⟨F,M,w,hM,hFc,hF,hCol,hColumn⟩ := nativeWeightedColumns_of_physicalModel hT hρ hReg hMom hsol m
  obtain ⟨B,hB,hGeo⟩ := m.exists_nativeWeightedFiveReadouts hT hρ K K₃ hReg h₃ hK₃ hZZ hZΘ hMom hsol
  let S (t : Icc (0:ℝ) T) (s r : Depth) := Classical.choice (hGeo t s r).1
  let hC (t : Icc (0:ℝ) T) (s : Depth) (w : PhysicalForcing T ρ) := ((hGeo t s s).2.1 w).1
  let hD (t : Icc (0:ℝ) T) (s : Depth) (w : PhysicalForcing T ρ) := ((hGeo t s s).2.1 w).2
  let hCB (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) := ((hGeo t s s).2.2 a).1
  let hDB (t : Icc (0:ℝ) T) (s : Depth) (a : Θ) := ((hGeo t s s).2.2 a).2
  refine ⟨F,hFc,(4:ℝ)^8*(2*B*M)^4,B,S,hC,hD,hCB,hDB,by positivity,hF,?_⟩
  intro L t k W I J S₀ GA GC HA HB HD
  have hW : W = (fun a => (Real.sqrt (L.val:ℝ))⁻¹ • ∑ i, w L i (a i)) := by
    funext a
    exact physicalForcingOfSamplingPath_eq_nativeWeightedColumnSum hT L F hFc (w L) (hColumn L) a
  letI : MeasurableSpace (ForwardDataHilbert ρ) := borel _
  letI : BorelSpace (ForwardDataHilbert ρ) := ⟨rfl⟩
  letI : MeasurableSpace (AdjointDataHilbert ρ) := borel _
  letI : BorelSpace (AdjointDataHilbert ρ) := ⟨rfl⟩
  have hMom (H : Type _) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
      (I₀ : Finset (Fin L)) (R : Fin L → Θ → PhysicalForcing T ρ →L[ℝ] H)
      (hR : ∀ i u, Continuous (fun a => R i a u)) (hBound : ∀ i a, ‖R i a‖ ≤ B) :
      (∫ a, ‖weightedCenteredResponseError L I₀ μ₀ R B hR hBound W a‖^4 ∂independentInitializationLaw L μ₀)
        ≤ (4:ℝ)^8*(2*B*M)^4/(L.val:ℝ)^2 := by
    rw [hW]
    exact weightedResponse_fourthMoment_initializedLaw (E:=PhysicalForcing T ρ) (H:=H) L I₀ μ₀ R hB hM hR hBound (w L)
      (fun j => (hCol L j).1) (fun j => (hCol L j).2.1)
      (fun j => (hCol L j).2.2.1) (fun j => (hCol L j).2.2.2)
  refine ⟨?_,?_,?_,?_,?_⟩
  · dsimp only [GA]; exact hMom (ForwardDataHilbert ρ) I (fun i => (S₀ i).forwardA) _ _
  · dsimp only [GC]; exact hMom (ForwardDataHilbert ρ) I
      (fun i => m.weightedForwardParameterReadout hT t (layerDepth L i)) _ _
  · dsimp only [HA]; exact hMom (AdjointDataHilbert ρ) J (fun i => (S₀ i).adjointA) _ _
  · dsimp only [HB]; exact hMom (AdjointDataHilbert ρ) J (fun i => (S₀ i).adjointB) _ _
  · dsimp only [HD]; exact hMom (AdjointDataHilbert ρ) J
      (fun i => m.weightedAdjointParameterReadout hT t (layerDepth L i)) _ _

end CompositionalNetwork.CLT
