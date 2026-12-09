module

public import CompositionalNetwork.LLN.FixedTimeAdjoint
public import CompositionalNetwork.LLN.AdjointAverage
public import CompositionalNetwork.LLN.DepthODEBounds
public import CompositionalNetwork.ContinuumProfiles
public import CompositionalNetwork.ContinuumLawUnique

@[expose] public section

/-!
# Intermediate adjoint for the exact continuum-profile and label laws

Equation (28) freezes both the continuum forward states and the
continuum residual at the terminal. The only random data here are the
independent characteristic labels, read in reverse layer order.
-/

namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Set
open scoped NNReal BoundedContinuousFunction

variable {X Θ d : Type*} [Fintype d]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
variable [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [SecondCountableTopology (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]

local notation "Z" => EuclideanSpace ℝ d

omit [CompleteSpace Θ] in
set_option maxHeartbeats 1000000 in
/-- The true intermediate adjoint, with deterministic terminal
Z(1,x)-y, satisfies the scoped Appendix B.3 mean-square estimate.
The fixed-law hypotheses are the actual solved depth equations,
a genuine characteristic pushforward and same-path moments. -/
theorem intermediateAdjoint_secondMoment_le_of_continuumAdjoint
    (L : ℕ+) (V : X →L[ℝ] Z) {φ : Z → Θ → Z} (K : ℝ≥0) (hReg : ContinuumResidualRegularity φ K)
    (μ₀ μ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (G : Depth → Θ → Θ) (hG : ∀ s, Measurable (G s))
    (hChar : ∀ s : Depth, Measure.map (G s) (depthMarginal μ₀ s) = depthMarginal μ s)
    {z : ℝ → X → Z} {p : ℝ → X → Z → Z}
    (hZ : ContinuumForward V φ μ z) (hP : ContinuumAdjoint φ μ z p)
    (x : X) (y : Z) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hpBound : ∀ s : Depth, ‖p s x y‖ ≤ M)
    (hDist : ∀ r s : Depth, Integrable (fun γ : ParameterPath Θ => dist (γ r) (γ s)) μ ∧
      Integrable (fun γ : ParameterPath Θ => dist (γ r) (γ s) ^ 2) μ ∧
      (∫ γ : ParameterPath Θ, dist (γ r) (γ s) ^ 2 ∂μ) ≤ (B * |(r : ℝ) - (s : ℝ)|) ^ 2)
    (j : Fin (L.val + 1)) :
    let C := (K : ℝ)
    let D := C * (C * (Real.exp C * ‖V x‖) + B)
    (∫ θ, ‖backwardState L
      (fun i => continuumStatePartial φ (z (layerDepth L i) x) (G (layerDepth L i) (θ i)))
      (z 1 x - y) j - p (llnDepthGrid L j) x y‖ ^ 2 ∂(independentInitializationLaw L μ₀)) ≤
      (3 * (C * M) ^ 2 + 4 * (2 * C * (C * M) + D * M) ^ 2) *
        Real.exp (2 * C + 3 * C ^ 2 + 1) / (L.val : ℝ) := by
  let C : ℝ := K
  let Mz := Real.exp C * ‖V x‖
  let D := C * (C * Mz + B)
  have hD : 0 ≤ D := by dsimp [D, Mz]; positivity
  let ν := independentInitializationLaw L μ₀
  let Q (u : ℝ) := z u x
  let P (u : ℝ) := p u x y
  let clamp := continuumTimeClamp (T := 1) zero_le_one
  have hClamp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (clamp u : ℝ) = u :=
    coe_continuumTimeClamp zero_le_one hu
  have hAQ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt Q (averagedResidual φ μ (clamp u) (Q u)) (Icc 0 1) u := by
    have H := hZ.2 (clamp u) x
    simpa only [Q, hClamp u hu] using H
  have hQGrowth (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) :
      ‖averagedResidual φ μ (clamp u) (Q u)‖ ≤ C * ‖Q u‖ := by
    unfold averagedResidual
    have H : ∀ᵐ γ : ParameterPath Θ ∂μ, ‖φ (Q u) (γ (clamp u))‖ ≤ C * ‖Q u‖ :=
      Filter.Eventually.of_forall fun γ => by
        simpa only [hReg.zero (γ (clamp u)), sub_zero] using
          (hReg.state_lipschitz (γ (clamp u))).norm_sub_le (Q u) 0
    simpa using norm_integral_le_of_norm_le_const (μ := μ) H
  obtain ⟨_, hQLip⟩ := depthState_bounds_of_derivWithin Q
    (fun u => averagedResidual φ μ (clamp u) (Q u)) K.coe_nonneg hAQ hQGrowth
  have hQL (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖Q r - Q s‖ ≤ C * Mz * |r - s| := by
    simpa only [Q, hZ.1 x, Mz] using hQLip r hr s hs
  let A (u : ℝ) := (averagedStateJacobian φ μ (clamp u) (Q u)).adjoint
  have hA (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) : ‖A u‖ ≤ C := by
    dsimp only [A]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact continuumJacobian_norm_le φ μ hReg.state_bound _ _
  have hAL (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖A r - A s‖ ≤ D * |r - s| := by
    have hZrs := hQL r hr s hs
    obtain ⟨h1, h2, h3⟩ := hDist (clamp r) (clamp s)
    have hrhs : ‖averagedStateJacobian φ μ (clamp r) (Q r) -
        averagedStateJacobian φ μ (clamp s) (Q s)‖ ≤ C * (‖Q r - Q s‖ + B * |r - s|) := by
      have h := norm_averagedStateJacobian_sub_le_of_pathMoment μ K hReg (clamp r) (clamp s)
        (Q r) (Q s) (mul_nonneg hB (abs_nonneg _)) h1 h2 h3
      simpa only [hClamp r hr, hClamp s hs] using h
    dsimp only [A]
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    exact (hrhs.trans (mul_le_mul_of_nonneg_left (add_le_add hZrs le_rfl) K.coe_nonneg)).trans_eq
      (by unfold D; ring)
  have hPB (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖P u‖ ≤ M := by
    simpa only [P, hClamp u hu] using hpBound (clamp u)
  have hPD (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt P (-(A u (P u))) (Icc 0 1) u := by
    have H := hP.2 (clamp u) x y
    simpa only [A, P, Q, hClamp u hu] using H
  have hPL (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖P r - P s‖ ≤ C * M * |r - s| := by
    have hOrd (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hle : a ≤ b) :
        ‖P b - P a‖ ≤ C * M * (b - a) := by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun u hu => ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
      apply norm_image_sub_le_of_norm_deriv_le_segment'
        (fun u hu => (hPD u (hsub hu)).mono hsub) ?_ b ⟨hle, le_rfl⟩
      intro u hu
      have hu' := hsub (Ico_subset_Icc_self hu)
      rw [norm_neg]
      exact ((A u).le_opNorm (P u)).trans
        (mul_le_mul (hA u hu') (hPB u hu') (norm_nonneg _) K.coe_nonneg)
    rcases le_total r s with hrs | hsr
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
      exact hOrd r s hr hs hrs
    · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
      exact hOrd s r hs hr hsr
  have hODE (i : Fin L) : P (llnDepthGrid L i.castSucc) - P (llnDepthGrid L i.succ) =
      ∫ r in llnDepthGrid L i.castSucc..llnDepthGrid L i.succ, A r (P r) := by
    let q (u : ℝ) := -P u
    let F (u : ℝ) (w : Z) := -A u w
    have hq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt q (F u (q u)) (Icc 0 1) u := by simpa [q, F] using (hPD u hu).neg
    have hF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖F u (q u)‖ ≤ C * ‖q u‖ := by
      simpa only [F, norm_neg] using ((A u).le_opNorm (q u)).trans
        (mul_le_mul_of_nonneg_right (hA u hu) (norm_nonneg _))
    have hFs (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (v w : Z) : ‖F u v - F u w‖ ≤ C * ‖v - w‖ := by
      simpa only [F, neg_sub_neg, map_sub, norm_sub_rev] using ((A u).le_opNorm (v - w)).trans
        (mul_le_mul_of_nonneg_right (hA u hu) (norm_nonneg _))
    have hFd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (w : Z) :
        ‖F u w - F v w‖ ≤ D * |u - v| * ‖w‖ := by
      simpa only [F, neg_sub_neg, ContinuousLinearMap.sub_apply, norm_sub_rev] using
        ((A u - A v).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hAL u hu v hv) (norm_nonneg _))
    simpa only [q, F, neg_sub_neg, map_neg, neg_neg] using depthState_integralIncrement_of_derivWithin F q K.coe_nonneg hD hq hF hFs hFd
      (llnDepthGrid L i.castSucc) (llnDepthGrid L i.succ)
      (llnDepthGrid_mem_unitInterval L i.castSucc) (llnDepthGrid_mem_unitInterval L i.succ)
      (llnDepthGrid_castSucc_le_succ L i)
  let Jl (i : Fin L) (a : Θ) := continuumStatePartial φ (z (layerDepth L i) x) (G (layerDepth L i) a)
  let J (i : Fin L) (θ : Fin L → Θ) := Jl i (θ i)
  have hJl (i : Fin L) : Measurable (Jl i) :=
    ((hReg.statePartial_parameter_lipschitz _).continuous.measurable).comp (hG _)
  have hJ (i : Fin L) : Measurable (J i) := (hJl i).comp (measurable_pi_apply i)
  have hInd : iIndepFun J ν :=
    (independentInitializationLaw_iIndepFun L μ₀).comp Jl hJl
  have hOp (i : Fin L) (ω : Fin L → Θ) : ‖J i ω‖ ≤ C := hReg.state_bound _ _
  have hMean (i : Fin L) (w : Z) : (∫ ω, (J i ω).adjoint w ∂ν) =
      A (llnDepthGrid L i.castSucc) w := by
    let s := layerDepth L i
    have hm : Measurable (fun θ : Fin L → Θ => G s (θ i)) :=
      (hG s).comp (measurable_pi_apply i)
    have hLaw : Measure.map (fun θ : Fin L → Θ => G s (θ i)) ν = depthMarginal μ s := by
      rw [show (fun θ : Fin L → Θ => G s (θ i)) = G s ∘ (fun θ : Fin L → Θ => θ i) from rfl,
        ← Measure.map_map (hG s) (measurable_pi_apply i), independentInitializationLaw_map_eval L μ₀ i]
      exact hChar s
    have hInt : Integrable (J i) ν := Integrable.of_bound (hJ i).aestronglyMeasurable C
      (Filter.Eventually.of_forall (hOp i))
    have hDense : (∫ ω, J i ω ∂ν) = averagedStateJacobian φ μ s (z s x) := by
      rw [averagedStateJacobian_eq_marginal φ μ s _ (hReg.statePartial_parameter_lipschitz _).continuous, ← hLaw]
      change (∫ θ, continuumStatePartial φ (z s x) (G s (θ i)) ∂ν) =
        ∫ a, continuumStatePartial φ (z s x) a ∂Measure.map (fun θ => G s (θ i)) ν
      exact (integral_map hm.aemeasurable
        (hReg.statePartial_parameter_lipschitz (z s x)).continuous.aestronglyMeasurable).symm
    rw [integral_adjoint_apply ν (J i) hInt w, hDense]
    have hGrid : clamp (llnDepthGrid L i.castSucc) = s :=
      Subtype.ext ((hClamp _ (llnDepthGrid_mem_unitInterval L i.castSucc)).trans (by rfl))
    simp only [A, Q, hGrid]
    rfl
  exact intermediateAdjoint_secondMoment_le_of_averagedDepth L hJ hInd A P (z 1 x - y)
    (hP.1 x y) K.coe_nonneg hD (mul_nonneg K.coe_nonneg hM) hM hOp
    hA hAL hPL hPB hMean hODE j

end CompositionalNetwork
