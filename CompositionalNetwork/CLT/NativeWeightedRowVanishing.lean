import CompositionalNetwork.CLT.NativeWeightedRawCompactModulus
import CompositionalNetwork.CLT.NativeWeightedJointBound
import CompositionalNetwork.CLT.WeightedRowNodeTails
import CompositionalNetwork.CLT.WeightedRowTimeModulus
import CompositionalNetwork.CLT.WeightedNodeRate

/-! Real same-model native C.10 time-mesh assembly. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter PhysicalResponseModel
open scoped ENNReal NNReal Topology

variable {X Z Θ H : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxSynthPendingDepth 3 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- The fixed-time fourth moment and the true full-time raw readout
secant imply (226) for a specified native row. No hypothetical
tightness or independence between the forcing and its sampled readout
is assumed: both gaps use the actual sampling response. -/
theorem nativeWeightedRow_uniform_vanishing_of_secant
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {K : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K) (hMom : InitialPathMoment μ₀)
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (hActual : ∀ (t : Icc (0:ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP)
    (I : ∀ L : ℕ+, Fin (L.val+1) → Finset (Fin L))
    (R : ∀ L : ℕ+, Icc (0:ℝ) T → Fin L → Θ → PhysicalForcing T ρ →L[ℝ] H)
    {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : ∀ L t i w, Continuous (fun a => R L t i a w))
    (hRB : ∀ L t i a, ‖R L t i a‖ ≤ B)
    (hSec : ∀ (L : ℕ+) (t u : Icc (0:ℝ) T) (i : Fin L) (a : Θ) (w : PhysicalForcing T ρ),
      let S := (m.coeff.solve hT w).1
      let Q := m.responseRepresentative hT w
      ‖R L t i a w-R L u i a w‖ ≤ D*(‖S t-S u‖+‖Q t-Q u‖+
        dist t u*(‖S u‖+‖Q u‖))) :
    let W (L : ℕ+) (a : Fin L → Θ) := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a)
    let E (L : ℕ+) (t : Icc (0:ℝ) T) (k : Fin (L.val+1)) := weightedCenteredResponseError
      L (I L k) μ₀ (R L t) B (hR L t) (hRB L t) (W L)
    (∀ L t k, (∫ a, ‖E L t k a‖^4 ∂independentInitializationLaw L μ₀) ≤ C/(L.val:ℝ)^2) →
    ∀ ε > 0,
      Tendsto (fun n : ℕ => let L : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
        independentInitializationLaw L μ₀ {a | ∃ t k, ε ≤ ‖E L t k a‖}) atTop (𝓝 0) := by
  intro W E hMoments ε hε
  let L (n : ℕ) : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
  let Ω (n : ℕ) := Fin (L n) → Θ
  let P (n : ℕ) := independentInitializationLaw (L n) μ₀
  let f (n : ℕ) (a : Ω n) (t : Icc (0:ℝ) T) (k : Fin (n+2)) := E (L n) t k a
  let QRate (ε : ℝ) (n : ℕ) := ENNReal.ofReal ((C/(ε/2)^4)/((n+1:ℕ):ℝ)^2)
  obtain ⟨M,hM,hFM⟩ := exists_bound_literalJointSamplingProfile hT hρ hReg hMom hsol
    m.G m.characteristic_zero m.characteristic_deriv F hActual
  have hNode (ε : ℝ) (hε : 0 < ε) (n : ℕ) (t : Icc (0:ℝ) T) (k : Fin (n+2)) :
      P n {a | ε/2 ≤ ‖f n a t k‖} ≤ QRate ε n := by
    let l := L n
    have hW : Continuous (W l) :=
      lipschitzWith_physicalForcingOfSamplingPath.continuous.comp
        (continuous_initializedPhysicalSamplingPath hT l F hF)
    have hE : Continuous (E l t k) :=
      continuous_weightedCenteredResponseError l (I l k) μ₀ (R l t) B (hR l t) (hRB l t) (W l) hW
    have hBM (a : Ω n) : ‖f n a t k‖ ≤ 2*B*(Real.sqrt (l.val:ℝ)*M) := by
      apply (norm_weightedCenteredResponseError_le l (I l k) μ₀ (R l t) hB (hR l t) (hRB l t) (W l) a).trans
      exact mul_le_mul_of_nonneg_left
        (physicalInitializedSamplingForcing_bounds hT l F hF M hM hFM a).1 (by positivity)
    have hi : Integrable (fun a : Ω n => ‖f n a t k‖^4) (P n) := by
      apply Integrable.of_bound (hE.norm.pow 4).aestronglyMeasurable ((2*B*(Real.sqrt (l.val:ℝ)*M))^4)
      refine Eventually.of_forall fun a => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBM a) 4
    have hb := weightedCenteredNode_probability_le (P n) (fun a => f n a t k) (by positivity : 0 < ε/2)
      hi (hMoments l t k)
    apply hb.trans_eq
    change ENNReal.ofReal ((C/((n+1:ℕ):ℝ)^2)/(ε/2)^4) =
      ENNReal.ofReal ((C/(ε/2)^4)/((n+1:ℕ):ℝ)^2)
    congr 1
    ring
  have hRate (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
      Tendsto (fun n : ℕ => (j:ℝ≥0∞)*((n+2:ℕ):ℝ≥0∞)*QRate ε n) atTop (𝓝 0) :=
    tendsto_fixedMesh_weightedNodeRate j (C/(ε/2)^4) (by positivity)
  change Tendsto (fun n => P n {a | ∃ t k, ε ≤ ‖f n a t k‖}) atTop (𝓝 0)
  refine tendsto_weightedEnvelope_of_timeMesh (Ω:=Ω) (τ:=Icc (0:ℝ) T) (H:=H) P f QRate hNode hRate ?_ hε
  intro ε hε η hη
  obtain ⟨ηR,hηR,hηLe⟩ : ∃ ηR : ℝ, 0 < ηR ∧ ENNReal.ofReal ηR ≤ η := by
    by_cases hi : η = ⊤
    · exact ⟨1,one_pos,hi ▸ le_top⟩
    · exact ⟨η.toReal,ENNReal.toReal_pos hη.ne' hi,(ENNReal.ofReal_toReal hi).le⟩
  obtain ⟨Q,hQ,hQP⟩ := nativeWeightedResponse_compact_containment hT hρ hReg hMom hsol m F hF hActual hηR
  obtain ⟨δ,hδ,hRaw⟩ := nativeWeightedRawReadout_compact_modulus hT m R hD hSec Q hQ hε
  let G (n : ℕ) : Set (Ω n) := {a | ((m.coeff.solve hT (W (L n) a)).1,m.responseRepresentative hT (W (L n) a)) ∈ Q}
  refine ⟨δ,hδ,G,fun n => (hQP (L n)).trans hηLe,?_⟩
  intro n a ha t u htu k
  have hRead (i : Fin (L n)) (b : Θ) :
      ‖R (L n) t i b (W (L n) a)-R (L n) u i b (W (L n) a)‖ ≤ ε/8 :=
    hRaw (L n) t u i b (W (L n) a) ha htu
  change ‖E (L n) t k a-E (L n) u k a‖ < ε/2
  apply (norm_weightedCenteredResponseError_time_diff_le (L n) (I (L n) k) μ₀ _ _ B
    (hR (L n) t) (hR (L n) u) (hRB (L n) t) (hRB (L n) u) (W (L n)) a
    (by positivity : 0 ≤ ε/8) hRead).trans_lt
  linarith

end CompositionalNetwork.CLT
