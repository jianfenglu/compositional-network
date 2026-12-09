import CompositionalNetwork.CLT.NativeWeightedFiveMoments
import CompositionalNetwork.CLT.NativeWeightedReadoutSecants
import CompositionalNetwork.CLT.NativeWeightedRowVanishing

/-! The actual five weighted error processes vanish jointly in the sense
of the manuscript's fixed physical-time interval. -/

namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open PhysicalResponseModel
open scoped ENNReal NNReal Topology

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
/-- The norm of one of the five native rows, in the order GA, GC, HA,
HB, HD, all on the very same original physical forcing. -/
noncomputable def nativeWeightedFiveErrorNorm
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (hT : 0 ≤ T)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hFc : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (B : ℝ)
    (S : ∀ (t : Icc (0:ℝ) T) (s r : Depth), m.NativeWeightedStateReadouts hT t s r B)
    (hC : ∀ (t : Icc (0:ℝ) T) (s : Depth) w, Continuous (fun a => m.weightedForwardParameterReadout hT t s a w))
    (hD : ∀ (t : Icc (0:ℝ) T) (s : Depth) w, Continuous (fun a => m.weightedAdjointParameterReadout hT t s a w))
    (hCB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedForwardParameterReadout hT t s a‖ ≤ B)
    (hDB : ∀ (t : Icc (0:ℝ) T) (s : Depth) a, ‖m.weightedAdjointParameterReadout hT t s a‖ ≤ B)
    (L : ℕ+) (t : Icc (0:ℝ) T) (k : Fin (L.val+1)) (a : Fin L → Θ) (j : Fin 5) : ℝ :=
  let W (a : Fin L → Θ) := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hFc a)
  let I := forwardGridPrefix L k
  let J := adjointGridSuffix L k
  let S₀ (i : Fin L) := S t (layerDepth L i) (⟨llnDepthGrid L i.succ,llnDepthGrid_mem_unitInterval L i.succ⟩ : Depth)
  match j.val with
  | 0 => ‖weightedCenteredResponseError L I μ₀ (fun i => (S₀ i).forwardA) B
      (fun i _ => (S₀ i).continuous_forwardA.clm_apply continuous_const)
      (fun i b => ((S₀ i).uniform b).1) W a‖
  | 1 => ‖weightedCenteredResponseError L I μ₀ (fun i => m.weightedForwardParameterReadout hT t (layerDepth L i)) B
      (fun i => hC t (layerDepth L i)) (fun i => hCB t (layerDepth L i)) W a‖
  | 2 => ‖weightedCenteredResponseError L J μ₀ (fun i => (S₀ i).adjointA) B
      (fun i _ => (S₀ i).continuous_adjointA.clm_apply continuous_const)
      (fun i b => ((S₀ i).uniform b).2.1) W a‖
  | 3 => ‖weightedCenteredResponseError L J μ₀ (fun i => (S₀ i).adjointB) B
      (fun i _ => (S₀ i).continuous_adjointB.clm_apply continuous_const)
      (fun i b => ((S₀ i).uniform b).2.2) W a‖
  | _ => ‖weightedCenteredResponseError L J μ₀ (fun i => m.weightedAdjointParameterReadout hT t (layerDepth L i)) B
      (fun i => hD t (layerDepth L i)) (fun i => hDB t (layerDepth L i)) W a‖

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- Simultaneous (225) and (226) for all five true native physical
weighted sampling error rows, on their original common initialization. -/
theorem nativeWeightedFive_uniform_vanishing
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
      let E := nativeWeightedFiveErrorNorm m hT F hFc B S hC hD hCB hDB
      (∀ (L : ℕ+) (t : Icc (0:ℝ) T) (k : Fin (L.val+1)) (j : Fin 5),
        (∫ a, (E L t k a j)^4 ∂independentInitializationLaw L μ₀) ≤ C/(L.val:ℝ)^2) ∧
      ∀ (j : Fin 5) ε, 0 < ε →
        Tendsto (fun n : ℕ => let L : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
          independentInitializationLaw L μ₀ {a | ∃ t k, ε ≤ E L t k a j}) atTop (𝓝 0) := by
  obtain ⟨F,hFc,C,B,S,hC,hD,hCB,hDB,hC₀,hF,hFixed⟩ :=
    nativeWeightedFive_fourthMoments hT hρ K K₃ hReg hMom h₃ hK₃ hZZ hZΘ hsol m
  obtain ⟨D,hD₀,hΔ⟩ := exists_nativeWeightedReadout_secants
    hT hρ K K₃ hReg hMom h₃ hK₃ hZZ hZΘ hsol m
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hCB ⟨0,le_rfl,hT⟩ ⟨0,le_rfl,zero_le_one⟩ 0)
  refine ⟨F,hFc,C,B,S,hC,hD,hCB,hDB,hC₀,hF,?_⟩
  intro E
  constructor
  · intro L t k j
    fin_cases j
    · exact (hFixed L t k).1
    · exact (hFixed L t k).2.1
    · exact (hFixed L t k).2.2.1
    · exact (hFixed L t k).2.2.2.1
    · exact (hFixed L t k).2.2.2.2
  · let Sd (L : ℕ+) (t : Icc (0:ℝ) T) (i : Fin L) :=
      S t (layerDepth L i) (⟨llnDepthGrid L i.succ,llnDepthGrid_mem_unitInterval L i.succ⟩ : Depth)
    intro j ε hε
    fin_cases j
    · exact nativeWeightedRow_uniform_vanishing_of_secant (H:=ForwardDataHilbert ρ)
        hT hρ hReg hMom hsol m F hFc hF forwardGridPrefix
        (fun L t i => (Sd L t i).forwardA) hB₀ hC₀ hD₀
        (fun L t i _ => (Sd L t i).continuous_forwardA.clm_apply continuous_const) (fun L t i a => ((Sd L t i).uniform a).1)
        (fun L t u i a w => (hΔ t u _ _ (Sd L t i) (Sd L u i) a w).1)
        (fun L t k => (hFixed L t k).1) ε hε
    · exact nativeWeightedRow_uniform_vanishing_of_secant (H:=ForwardDataHilbert ρ)
        hT hρ hReg hMom hsol m F hFc hF forwardGridPrefix
        (fun L t i => m.weightedForwardParameterReadout hT t (layerDepth L i)) hB₀ hC₀ hD₀
        (fun L t i w => hC t (layerDepth L i) w) (fun L t i a => hCB t (layerDepth L i) a)
        (fun L t u i a w => (hΔ t u _ _ (Sd L t i) (Sd L u i) a w).2.1)
        (fun L t k => (hFixed L t k).2.1) ε hε
    · exact nativeWeightedRow_uniform_vanishing_of_secant (H:=AdjointDataHilbert ρ)
        hT hρ hReg hMom hsol m F hFc hF adjointGridSuffix
        (fun L t i => (Sd L t i).adjointA) hB₀ hC₀ hD₀
        (fun L t i _ => (Sd L t i).continuous_adjointA.clm_apply continuous_const) (fun L t i a => ((Sd L t i).uniform a).2.1)
        (fun L t u i a w => (hΔ t u _ _ (Sd L t i) (Sd L u i) a w).2.2.1)
        (fun L t k => (hFixed L t k).2.2.1) ε hε
    · exact nativeWeightedRow_uniform_vanishing_of_secant (H:=AdjointDataHilbert ρ)
        hT hρ hReg hMom hsol m F hFc hF adjointGridSuffix
        (fun L t i => (Sd L t i).adjointB) hB₀ hC₀ hD₀
        (fun L t i _ => (Sd L t i).continuous_adjointB.clm_apply continuous_const) (fun L t i a => ((Sd L t i).uniform a).2.2)
        (fun L t u i a w => (hΔ t u _ _ (Sd L t i) (Sd L u i) a w).2.2.2.1)
        (fun L t k => (hFixed L t k).2.2.2.1) ε hε
    · exact nativeWeightedRow_uniform_vanishing_of_secant (H:=AdjointDataHilbert ρ)
        hT hρ hReg hMom hsol m F hFc hF adjointGridSuffix
        (fun L t i => m.weightedAdjointParameterReadout hT t (layerDepth L i)) hB₀ hC₀ hD₀
        (fun L t i w => hD t (layerDepth L i) w) (fun L t i a => hDB t (layerDepth L i) a)
        (fun L t u i a w => (hΔ t u _ _ (Sd L t i) (Sd L u i) a w).2.2.2.2)
        (fun L t k => (hFixed L t k).2.2.2.2) ε hε

end CompositionalNetwork.CLT
