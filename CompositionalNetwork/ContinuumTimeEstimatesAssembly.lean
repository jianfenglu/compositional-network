module

public import CompositionalNetwork.ContinuumTimeEstimates
public import CompositionalNetwork.ContinuumAssembly
public import CompositionalNetwork.ContinuumVelocityContinuous

@[expose] public section

/-! # Time estimates for the actual finite-horizon continuum solution
This discharges the abstract coupling and adjoint-bound inputs against
the original path-law characteristic equation and compact data support.
-/


open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace CompositionalNetwork

variable {X Z Θ : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [SecondCountableTopology X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [MeasurableSpace Z] [SecondCountableTopology Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

set_option maxHeartbeats 700000 in
/-- Proposition 2.5 (21)–(22) for the actual original finite-horizon law.
There is an explicit shared-path transport plan. Both profile estimates
use constants independent of the chosen pair of times, data and depth. -/
theorem FiniteContinuumPathLawSolution.time_estimates
    {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {K : ℝ≥0}
    (h : ContinuumResidualRegularity φ K)
    {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
    {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p) :
    ∃ B Cq Cp : ℝ, 0 ≤ B ∧ 0 ≤ Cq ∧ 0 ≤ Cp ∧
      ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
        (∀ s : Depth,
          let C := depthTransportCostSquared (depthMarginal (μ t) s) (depthMarginal (μ t') s)
          C < ⊤ ∧ Real.sqrt C.toReal ≤ B * |t - t'|) ∧
        (∀ (s : Depth) x, ‖z t s x - z t' s x‖ ≤ Cq * |t - t'|) ∧
        (∀ (s : Depth) (xy : X × Z), xy ∈ ρ.support →
          ‖p t s xy.1 xy.2 - p t' s xy.1 xy.2‖ ≤ Cp * |t - t'|) := by
  classical
  obtain ⟨M, hM⟩ := exists_fixedProfile_common_adjoint_envelope ρ hρ V K
  have hΨ (t : ℝ) (ht : t ∈ Icc 0 T) : Measurable (Ψ t) :=
    (hsol.continuousPath.comp (continuous_const.prodMk continuous_id :
      Continuous (fun γ : ParameterPath Θ => ((⟨t, ht⟩ : Icc 0 T), γ)))).measurable
  have hProb (t : ℝ) (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (μ t) := by
    rw [hsol.law t ht]
    exact Measure.isProbabilityMeasure_map (hΨ t ht).aemeasurable
  have hzB (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) (x : X) :
      ‖z t s x‖ ≤ ‖V x‖ * Real.exp ((K : ℝ) * s) := by
    letI := hProb t ht
    obtain ⟨q, _, hqb, hqu⟩ := fixedProfile_forward_exists_unique φ (h.smooth.of_le (by decide))
      (μ t) K h.state_bound h.zero V
    rw [← hqu (z t) (hsol.forward t ht) s x]
    exact hqb s x
  have hpB (t : ℝ) (ht : t ∈ Icc 0 T) (s : Depth) (x : X) (y : Z) :
      ‖p t s x y‖ ≤ ‖z t 1 x - y‖ * Real.exp ((K : ℝ) * (1 - s)) := by
    letI := hProb t ht
    obtain ⟨q, _, hqb, hqu⟩ := fixedProfile_adjoint_exists_unique φ (h.smooth.of_le (by decide))
      (μ t) K h.state_bound (hsol.forward t ht)
    rw [← hqu (p t) (hsol.adjoint t ht) s x y]
    exact hqb s x y
  have hpM (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ xy : X × Z ∂ρ, ∀ s : Depth, ‖p t s xy.1 xy.2‖ ≤ (M : ℝ) :=
    hM _ _ (hzB t ht) (hpB t ht)
  have hpSupport (t : ℝ) (ht : t ∈ Icc 0 T) (xy : X × Z) (hxy : xy ∈ ρ.support) (s : Depth) :
      ‖p t s xy.1 xy.2‖ ≤ (M : ℝ) := by
    letI := hProb t ht
    exact norm_le_on_support_of_ae ρ
      (continuumAdjoint_continuous_data (μ t) K h.state_lipschitz h.parameter_lipschitz
        h.zero h.statePartial_state_lipschitz h.statePartial_parameter_lipschitz h.state_bound
        (hsol.forward t ht) (hsol.adjoint t ht) (hpB t ht) s)
      ((hpM t ht).mono (fun _ hxy => hxy s)) xy hxy
  let B : ℝ := (K : ℝ) * (M : ℝ)
  have hB : 0 ≤ B := mul_nonneg K.coe_nonneg M.coe_nonneg
  let U (t : ℝ) (γ : ParameterPath Θ) : ParameterPath Θ :=
    if ht : t ∈ Icc 0 T then
      ⟨fun s => continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ t γ s),
        hsol.velocityContinuous t ht (Ψ t γ)⟩
    else 0
  have hDer (t : ℝ) (ht : t ∈ Icc 0 T) (γ : ParameterPath Θ) :
      HasDerivWithinAt (fun r => Ψ r γ) (U t γ) (Icc 0 T) t := by
    dsimp only [U]
    rw [dif_pos ht]
    exact hsol.characteristic t ht γ
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) (γ : ParameterPath Θ) : ‖U t γ‖ ≤ B := by
    apply (ContinuousMap.norm_le _ hB).mpr
    intro s
    dsimp only [U]
    rw [dif_pos ht]
    change ‖continuumCoordinateVelocity ρ φ (z t) (p t) s (Ψ t γ s)‖ ≤ B
    exact norm_continuumCoordinateVelocity_le (ρ := ρ) φ (z t) (p t) K.coe_nonneg
      h.parameter_bound s (Ψ t γ s) ((hpM t ht).mono (fun _ hxy => hxy s))
  have hΨtime (t : ℝ) (ht : t ∈ Icc 0 T) (t' : ℝ) (ht' : t' ∈ Icc 0 T) :
      ∀ᵐ γ ∂μ₀, ‖Ψ t γ - Ψ t' γ‖ ≤ B * |t - t'| :=
    Eventually.of_forall (path_time_displacement_le Ψ U hDer hU ht ht')
  let Aq := (K : ℝ) * Real.exp (K + 1)
  let Ap := (Aq + (K : ℝ) * (Aq + 1) * M) * Real.exp (K + 1)
  have hq : 0 ≤ Aq := by dsimp [Aq]; positivity
  have hp : 0 ≤ Ap := by dsimp [Ap]; positivity
  refine ⟨B, Aq * B, Ap * B, hB, mul_nonneg hq hB, mul_nonneg hp hB, ?_⟩
  intro t ht t' ht'
  exact ⟨fun s => depthTransportCost_time_le μ₀ Ψ μ hB hΨ hsol.law hΨtime ht ht' s,
    continuumProfiles_time_le μ₀ Ψ μ hB M.coe_nonneg hΨ hsol.law hΨtime h
      z p hsol.forward hsol.adjoint ρ.support hpSupport ht ht'⟩

end CompositionalNetwork
