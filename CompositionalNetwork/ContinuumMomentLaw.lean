module

public import CompositionalNetwork.ContinuumMoment

@[expose] public section

/-!
# Equation (19) for the exact continuum path-law candidate

Evaluate the actual Banach-valued characteristic by its bounded linear
depth evaluation map, then transfer the proved same-path moment to the
actual path law. No solution-existence premise is hidden here.
-/

namespace CompositionalNetwork

open Set MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω X Z Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Equation (19) for an actual solution candidate, conditional on the
coordinate velocity estimate (the uniform Lipschitz bounds of Appendix
A.1). Uses the same lifted path at both depths and the actual time law. -/
theorem ContinuumPathLawSolution.depthMoment
    {ρ : Measure (X × Z)} {V : X →L[ℝ] Z} {φ : Z → Θ → Z}
    {μ₀ : Measure (ParameterPath Θ)} {μ : ℝ → Measure (ParameterPath Θ)}
    {θ : ℝ → Ω → ParameterPath Θ} {z : ℝ → ℝ → X → Z}
    {p : ℝ → ℝ → X → Z → Z}
    (h : ContinuumPathLawSolution ν ρ V φ μ₀ μ θ z p) (hMoment : InitialPathMoment μ₀)
    {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hv : ∀ t ∈ Icc (0 : ℝ) T, ∀ r s : Depth, ∀ x y : Θ,
      ‖continuumCoordinateVelocity ρ φ (z t) (p t) r x -
        continuumCoordinateVelocity ρ φ (z t) (p t) s y‖ ≤
        C * ‖x - y‖ + C * |(r : ℝ) - (s : ℝ)|) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) T) (r s : Depth),
      (∫⁻ γ, ENNReal.ofReal (‖γ r - γ s‖ ^ 2) ∂(μ t)) ≤
        ENNReal.ofReal (M * |(r : ℝ) - (s : ℝ)| ^ 2) := by
  have h0 : μ₀ = ν.map (θ 0) := h.initial.symm.trans (h.law 0 (mem_Ici.mpr le_rfl))
  have hMeas (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Measurable (θ t) := h.measurablePath t ht.1
  have hEq : ∀ᵐ ω ∂ν, ∀ (s : Depth) (t : ℝ), t ∈ Icc (0 : ℝ) T →
      HasDerivWithinAt (fun u => θ u ω s)
        (continuumCoordinateVelocity ρ φ (z t) (p t) s (θ t ω s)) (Icc 0 T) t := by
    filter_upwards [h.characteristic] with ω hω
    intro s t ht
    let ev : ParameterPath Θ →L[ℝ] Θ := ContinuousMap.evalCLM ℝ s
    exact (ev.hasFDerivAt.comp_hasDerivWithinAt t (hω t ht.1)).mono Icc_subset_Ici_self
  obtain ⟨M, hM, hBound⟩ := pathLaw_depthMoment_of_characteristics θ μ₀ h0 hMoment hC hT hv hMeas hEq
  exact ⟨M, hM, fun t ht r s => (h.law t ht.1) ▸ hBound t ht r s⟩

section Bochner

variable {P : Measure (ParameterPath Θ)} [IsProbabilityMeasure P]

omit [InnerProductSpace ℝ Θ] [CompleteSpace Θ] in
/-- Convert a finite genuine extended moment to the integrable ordinary
moment needed in Appendix B.1. No integrability can be obtained just by
postulating a real-valued Bochner bound. -/
theorem depthMoment_bochner_of_lintegral (r s : Depth) {M : ℝ} (hM : 0 ≤ M)
    (hQ : (∫⁻ γ, ENNReal.ofReal (‖γ r - γ s‖ ^ 2) ∂P) ≤
      ENNReal.ofReal (M * |(r : ℝ) - (s : ℝ)| ^ 2)) :
    Integrable (fun γ => dist (γ r) (γ s)) P ∧
      Integrable (fun γ => dist (γ r) (γ s) ^ 2) P ∧
      (∫ γ, dist (γ r) (γ s) ^ 2 ∂P) ≤ (Real.sqrt M * |(r : ℝ) - (s : ℝ)|) ^ 2 := by
  let d : ParameterPath Θ → ℝ := fun γ => dist (γ r) (γ s)
  have hcd : Continuous d := (continuous_eval_const r).dist (continuous_eval_const s)
  have hQ' : (∫⁻ γ, ENNReal.ofReal (d γ ^ 2) ∂P) ≤
      ENNReal.ofReal (M * |(r : ℝ) - (s : ℝ)| ^ 2) := by
    simpa only [d, dist_eq_norm] using hQ
  have hp : 0 ≤ᵐ[P] fun γ => d γ ^ 2 := ae_of_all _ fun _ => sq_nonneg _
  have hI : Integrable (fun γ => d γ ^ 2) P :=
    ⟨(hcd.pow 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr
      (hQ'.trans_lt ENNReal.ofReal_lt_top)⟩
  have hId : Integrable d P := by
    apply Integrable.mono' (hI.add (integrable_const (1 : ℝ))) hcd.aestronglyMeasurable
    refine ae_of_all _ fun γ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (dist_nonneg (x := γ r) (y := γ s))]
    change d γ ≤ d γ ^ 2 + 1
    nlinarith [sq_nonneg (d γ - 1 / 2)]
  refine ⟨hId, hI, ?_⟩
  change (∫ γ, d γ ^ 2 ∂P) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hp hI.aestronglyMeasurable,
    mul_pow, Real.sq_sqrt hM]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ').trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Bochner

end CompositionalNetwork
