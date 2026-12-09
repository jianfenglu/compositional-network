module

public import CompositionalNetwork.Continuum
public import CompositionalNetwork.LLN.PathForward

@[expose] public section

/-!
# Auxiliary forward error for the repository's exact continuum model

This is the fixed-time statement underlying Lemma 3.1. It is tied to
the manuscript's product initialization and to the actual evaluation of
one common continuum parameter path. The fixed-time marginal relation
(12) and propagated moment (19) still have to come from Proposition 2.5.
-/

namespace CompositionalNetwork

open MeasureTheory Set
open scoped ProbabilityTheory

variable {X Θ d : Type*} [Fintype d] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]

local notation "Z" => EuclideanSpace ℝ d

/-- Lemma 3.1 at a fixed training time, conditional on the established
continuum forward equation and its own characteristic and moment inputs.
The initial labels are the exact independent product of depth marginals. -/
theorem auxiliaryForward_secondMoment_le_of_continuumForward
    (L : ℕ+) (V : X →L[ℝ] Z) {φ : Z → Θ → Z}
    (hφ : Measurable (Function.uncurry φ))
    (μ₀ μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (G : Depth → Θ → Θ) (hG : ∀ s, Measurable (G s))
    (hChar : ∀ s : Depth, Measure.map (G s) (depthMarginal μ₀ s) = depthMarginal μ s)
    (a₀ : Θ) (z : ℝ → X → Z) (hZ : ContinuumForward V φ μ z) (x : X)
    {C D B : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hφzero : ∀ a, φ 0 a = 0)
    (hφdiff : ∀ a, Differentiable ℝ (fun w => φ w a))
    (hφderiv : ∀ w a, ‖fderiv ℝ (fun u => φ u a) w‖ ≤ C)
    (hParam : ∀ w, Differentiable ℝ (φ w))
    (hDiffMixed : ∀ a, Differentiable ℝ (fun w => fderiv ℝ (φ w) a))
    (hMixed : ∀ w a, ‖fderiv ℝ (fun u => fderiv ℝ (φ u) a) w‖ ≤ D)
    (hDist : ∀ r s : Depth, Integrable (fun γ : ParameterPath Θ => dist (γ r) (γ s)) μ ∧
      Integrable (fun γ : ParameterPath Θ => dist (γ r) (γ s) ^ 2) μ ∧
      (∫ γ : ParameterPath Θ, dist (γ r) (γ s) ^ 2 ∂μ) ≤ (B * |(r : ℝ) - (s : ℝ)|) ^ 2)
    (j : Fin (L.val + 1)) :
    let M := Real.exp C * ‖V x‖
    (∫ θ, ‖forwardState L φ (fun i => G (layerDepth L i) (θ i)) (V x) j - z (llnDepthGrid L j) x‖ ^ 2
      ∂(independentInitializationLaw L μ₀)) ≤
      (3 * (C * M) ^ 2 + 4 * (C * (C * M) + (D * B) * M) ^ 2) *
        Real.exp (2 * C + 3 * C ^ 2 + 1) / (L.val : ℝ) := by
  let clamp (r : ℝ) : Depth := ⟨max 0 (min 1 r), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩
  have hCl (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : clamp r = ⟨r, hr⟩ := by
    apply Subtype.ext
    exact (max_eq_right (le_min zero_le_one hr.1)).trans (min_eq_right hr.2)
  have hGrid (i : Fin L) : clamp (llnDepthGrid L i.castSucc) = layerDepth L i :=
    (hCl _ (llnDepthGrid_mem_unitInterval L i.castSucc)).trans (Subtype.ext (by rfl))
  apply auxiliaryForward_secondMoment_le_of_pathMoments (μ := independentInitializationLaw L μ₀)
    (η := μ) L hφ (fun i => measurable_pi_apply i)
    (independentInitializationLaw_iIndepFun L μ₀)
    (fun i => G (layerDepth L i)) (fun i => hG _)
    (fun s => depthMarginal μ₀ (clamp s)) (fun s γ => γ (clamp s))
    (fun s => measurable_depthEval (clamp s)) ?_ ?_ a₀ (V x) (fun s => z s x) (hZ.1 x)
    hC hD hB hφzero hφdiff hφderiv
    (norm_block_param_sub_le_of_mixedDerivative hφzero hParam hDiffMixed hMixed) ?_ ?_ j
  · intro i
    simpa only [hGrid i] using independentInitializationLaw_map_eval L μ₀ i
  · intro i
    simpa only [hGrid i] using hChar (layerDepth L i)
  · intro r hr s hs
    simpa only [hCl r hr, hCl s hs] using hDist ⟨r, hr⟩ ⟨s, hs⟩
  · intro r hr
    simpa only [hCl r hr] using hZ.2 ⟨r, hr⟩ x

end CompositionalNetwork
