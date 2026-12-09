module

public import CompositionalNetwork.LLN.FixedTimeForward
public import CompositionalNetwork.LLN.CoupledAveraging
public import CompositionalNetwork.LLN.DepthODEBounds

@[expose] public section

/-!
# Fixed-time forward LLN using one continuum path and characteristic maps

The finite labels are independent initial draws pushed through the given
one-depth characteristics; the separate continuum pair used in the depth
estimate is read from one random parameter path. This joins the analytic
and stochastic components of Appendix B.1 without constructing the
coupled continuum training system.
-/

namespace CompositionalNetwork

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {Ω Ξ Θ d : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype d]
variable [MeasurableSpace Θ] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {η : Measure Ξ} [IsProbabilityMeasure η]

local notation "Z" => EuclideanSpace ℝ d

omit [MeasurableSpace Θ] [MeasurableSpace Z] [BorelSpace Z] in
/-- The weighted parameter Lipschitz bound used in (114) is a consequence
of the mixed derivative bound and the exact vanishing at zero state. -/
theorem norm_block_param_sub_le_of_mixedDerivative
    {φ : Z → Θ → Z} {D : ℝ}
    (hZero : ∀ a, φ 0 a = 0)
    (hDiffParam : ∀ z, Differentiable ℝ (φ z))
    (hDiffMixed : ∀ a, Differentiable ℝ (fun z => fderiv ℝ (φ z) a))
    (hMixed : ∀ z a, ‖fderiv ℝ (fun u => fderiv ℝ (φ u) a) z‖ ≤ D) :
    ∀ z a b, ‖φ z a - φ z b‖ ≤ D * ‖z‖ * dist a b := by
  intro z a b
  have hφ0 : φ 0 = fun _ => 0 := funext hZero
  have hDeriv0 (u : Θ) : fderiv ℝ (φ 0) u = 0 := by simp [hφ0]
  have hDeriv (u : Θ) : ‖fderiv ℝ (φ z) u‖ ≤ D * ‖z‖ := by
    have H := (convex_univ : Convex ℝ (univ : Set Z)).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x => fderiv ℝ (φ x) u) (C := D)
      (fun x _ => hDiffMixed u x) (fun x _ => hMixed x u) (mem_univ 0) (mem_univ z)
    simpa only [hDeriv0, sub_zero] using H
  rw [dist_eq_norm]
  exact (convex_univ : Convex ℝ (univ : Set Θ)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hDiffParam z u) (fun u _ => hDeriv u) (mem_univ b) (mem_univ a)

omit [NormedSpace ℝ Θ] in
/-- Appendix B.1 for a whole given fixed-time continuum configuration:
the path-law moment (19), actual marginal characteristic relation (12)
and existing finite network are connected to the solved forward ODE (6).
The constant no longer depends on independent continuum-state bounds.
The same time-t path law need not be sampled to initialize the actual
independent finite layer labels. -/
theorem auxiliaryForward_secondMoment_le_of_pathMoments
    (L : ℕ+) {φ : Z → Θ → Z} (hφ : Measurable (Function.uncurry φ))
    {θ₀ : Fin L → Ω → Θ} (hθ₀ : ∀ i, Measurable (θ₀ i)) (hInd₀ : iIndepFun θ₀ μ)
    (G : Fin L → Θ → Θ) (hG : ∀ i, Measurable (G i))
    (ν₀ : ℝ → Measure Θ) (e : ℝ → Ξ → Θ) (he : ∀ s, Measurable (e s))
    (hInitLaw : ∀ i : Fin L, Measure.map (θ₀ i) μ = ν₀ (llnDepthGrid L i.castSucc))
    (hCharLaw : ∀ i : Fin L, Measure.map (G i) (ν₀ (llnDepthGrid L i.castSucc)) =
      Measure.map (e (llnDepthGrid L i.castSucc)) η)
    (a₀ : Θ) (z₀ : Z) (q : ℝ → Z) (hInit : q 0 = z₀)
    {C D B : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hφzero : ∀ a, φ 0 a = 0)
    (hφdiff : ∀ a, Differentiable ℝ (fun z => φ z a))
    (hφderiv : ∀ z a, ‖fderiv ℝ (fun u => φ u a) z‖ ≤ C)
    (hφparam : ∀ z a b, ‖φ z a - φ z b‖ ≤ D * ‖z‖ * dist a b)
    (hDist : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun ξ => dist (e r ξ) (e s ξ)) η ∧
      Integrable (fun ξ => dist (e r ξ) (e s ξ) ^ 2) η ∧
      (∫ ξ, dist (e r ξ) (e s ξ) ^ 2 ∂η) ≤ (B * |r - s|) ^ 2)
    (hODE : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q
      (∫ ξ, φ (q s) (e s ξ) ∂η) (Icc (0 : ℝ) 1) s)
    (j : Fin (L.val + 1)) :
    let M := Real.exp C * ‖z₀‖
    (∫ ω, ‖forwardState L φ (fun i => G i (θ₀ i ω)) z₀ j - q (llnDepthGrid L j)‖ ^ 2 ∂μ) ≤
      (3 * (C * M) ^ 2 + 4 * (C * (C * M) + (D * B) * M) ^ 2) *
        Real.exp (2 * C + 3 * C ^ 2 + 1) / (L.val : ℝ) := by
  let ν (s : ℝ) := Measure.map (e s) η
  let A (s : ℝ) (z : Z) := ∫ v, φ z v ∂(ν s)
  let M := Real.exp C * ‖z₀‖
  have hM : 0 ≤ M := by positivity
  have hK : 0 ≤ C * M := mul_nonneg hC hM
  have hDB : 0 ≤ D * B := mul_nonneg hD hB
  have hProb (s : ℝ) : IsProbabilityMeasure (ν s) :=
    Measure.isProbabilityMeasure_map (he s).aemeasurable
  have hLaw (i : Fin L) :
      Measure.map (G i ∘ θ₀ i) μ = ν (llnDepthGrid L i.castSucc) := by
    rw [← Measure.map_map (hG i) (hθ₀ i), hInitLaw i, hCharLaw i]
  have hφMeas (z : Z) : Measurable (φ z) :=
    hφ.comp (measurable_const.prodMk measurable_id)
  have hLip (v : Θ) (x y : Z) : ‖φ x v - φ y v‖ ≤ C * ‖x - y‖ :=
    (convex_univ : Convex ℝ (univ : Set Z)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hφdiff v z) (fun z _ => hφderiv z v) (mem_univ y) (mem_univ x)
  have hBlock (x : Z) (v : Θ) : ‖φ x v‖ ≤ C * ‖x‖ := by
    simpa [hφzero] using hLip v x 0
  have hMap (s : ℝ) (z : Z) : A s z = ∫ ξ, φ z (e s ξ) ∂η := by
    unfold A ν
    exact integral_map (he s).aemeasurable (hφMeas z).aestronglyMeasurable
  have hGrowth (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) : ‖A s (q s)‖ ≤ C * ‖q s‖ := by
    rw [hMap]
    simpa using norm_integral_le_of_norm_le_const (μ := η) (Filter.Eventually.of_forall fun v =>
      hBlock (q s) (e s v))
  have hState (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) (x y : Z) :
      ‖A s x - A s y‖ ≤ C * ‖x - y‖ := by
    letI : IsProbabilityMeasure (ν s) := hProb s
    have hInt (z : Z) : Integrable (φ z) (ν s) := Integrable.of_bound
      (hφMeas z).aestronglyMeasurable (C * ‖z‖) (Filter.Eventually.of_forall (hBlock z))
    simpa [A, ← integral_sub (hInt x) (hInt y)] using
      (norm_integral_le_of_norm_le_const (μ := ν s) (f := fun v => φ x v - φ y v)
        (Filter.Eventually.of_forall fun v => hLip v x y))
  have hDepth (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : Z) :
      ‖A r z - A s z‖ ≤ D * B * |r - s| * ‖z‖ := by
    have hInt (u : ℝ) : Integrable (fun ξ => φ z (e u ξ)) η := Integrable.of_bound
      ((hφMeas z).comp (he u)).aestronglyMeasurable (C * ‖z‖)
        (Filter.Eventually.of_forall fun ξ => hBlock z (e u ξ))
    obtain ⟨h1, h2, h3⟩ := hDist r hr s hs
    calc
      _ ≤ (D * ‖z‖) * (B * |r - s|) :=
        norm_integral_map_sub_le_of_coupled_dist_sq (he r) (he s) (φ z) (hφMeas z)
          (hInt r) (hInt s) (by positivity) (by positivity) (hφparam z) h1 h2 h3
      _ = _ := by ring
  have hEq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt q (A s (q s)) (Icc (0 : ℝ) 1) s := by
    rw [hMap]
    exact hODE s hs
  obtain ⟨hNorm, hLipschitz⟩ := depthState_bounds_of_derivWithin q (fun s => A s (q s)) hC hEq hGrowth
  rw [hInit] at hNorm hLipschitz
  exact auxiliaryForward_secondMoment_le_of_averagedDepth L hφ
    (fun i => (hG i).comp (hθ₀ i)) (hInd₀.comp G hG) ν (fun s _ => hProb s) hLaw
    a₀ z₀ q hInit hC hDB hK hM hφzero hφdiff hφderiv hDepth hLipschitz hNorm
    (fun a ha b hb hab =>
      depthState_integralIncrement_of_derivWithin A q hC hDB hEq hGrowth hState hDepth a b ha hb hab) j

end CompositionalNetwork
