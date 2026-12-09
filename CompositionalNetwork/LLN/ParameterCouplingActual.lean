module

public import CompositionalNetwork.LLN.ParameterCouplingResidualModel
public import CompositionalNetwork.LLN.FiniteTrainingFamily
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! # Joining the actual finite and auxiliary training curves
This proves (32) for the canonical exact finite training family and
the continuum characteristic labels. The supplied profile conditions
concern the exact continuum fields, and the two auxiliary LLN
estimates are stated on the original common product initialization law.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace CompositionalNetwork

variable {X Z Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [ProperSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]

/-- Incoming characteristic labels, with the product initialization
drawn once and used by both finite and auxiliary trajectories. -/
noncomputable def auxiliaryTrainingParameters
    (L : ℕ+) (G : ℝ → Depth → Θ → Θ) (t : ℝ) (a : Fin L → Θ) : Fin L → Θ :=
  fun j => G t (layerDepth L j) (a j)

set_option maxHeartbeats 2000000 in
/-- The exact trained parameter estimate (32) from the original
continuum characteristic and its two auxiliary moment estimates.
No regularity or moment assumptions are imposed on the finite
trajectory beyond those obtained from its exact ODE. -/
theorem parameterCoupling_actual_training
    {T : ℝ} (hT : 0 ≤ T)
    (ρ : Measure (X × Z)) [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
    (V : X →L[ℝ] Z) {φ : Z → Θ → Z} {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
    (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (z : ℝ → ℝ → X → Z) (p : ℝ → ℝ → X → Z → Z)
    (G : ℝ → Depth → Θ → Θ)
    (hG0 : ∀ s a, G 0 s a = a)
    (hGD : ∀ s a t, t ∈ Icc 0 T → HasDerivWithinAt (fun u => G u s a)
      (continuumCoordinateVelocity ρ φ (z t) (p t) s (G t s a)) (Icc 0 T) t)
    (hGC : Continuous (fun pt : Icc (0 : ℝ) T × Depth × Θ => G pt.1 pt.2.1 pt.2.2))
    (hVcont : ∀ t ∈ Icc 0 T, ∀ s : Depth,
      Continuous (continuumCoordinateVelocity ρ φ (z t) (p t) s))
    {B_A R S P J C_F C_P : ℝ} (hBA : 0 ≤ B_A) (hCF : 0 ≤ C_F) (hCP : 0 ≤ C_P)
    (hVB : ∀ t ∈ Icc 0 T, ∀ s : Depth, ∀ a : Θ,
      ‖continuumCoordinateVelocity ρ φ (z t) (p t) s a‖ ≤ B_A)
    (hzC : ∀ t ∈ Icc 0 T, ∀ s : Depth, Continuous (fun x : X => z t s x))
    (hpC : ∀ t ∈ Icc 0 T, ∀ s : Depth, Continuous (fun xy : X × Z => p t s xy.1 xy.2))
    (hBound : ∀ t ∈ Icc 0 T, ∀ᵐ xy : X × Z ∂ρ,
      ‖V xy.1‖ ≤ R ∧ ‖xy.2‖ ≤ S ∧
      (∀ s : Depth, ‖z t s xy.1‖ ≤ Real.exp K * R) ∧
      (∀ s : Depth, ‖p t s xy.1 xy.2‖ ≤ P) ∧
      (∀ r s : Depth, ‖p t r xy.1 xy.2 - p t s xy.1 xy.2‖ ≤ J * |(r : ℝ) - (s : ℝ)|))
    (hAuxF : ∀ t ∈ Icc 0 T, ∀ (L : ℕ+) (j : Fin L), ∀ᵐ xy : X × Z ∂ρ,
      (∫ a, ‖forwardState L φ (auxiliaryTrainingParameters L G t a) (V xy.1) j.castSucc -
        z t (layerDepth L j) xy.1‖ ^ 2 ∂independentInitializationLaw L μ₀) ≤ C_F / (L.val : ℝ))
    (hAuxP : ∀ t ∈ Icc 0 T, ∀ (L : ℕ+) (j : Fin L), ∀ᵐ xy : X × Z ∂ρ,
      let hd := fun a => (hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.comp
        (differentiable_id.prodMk (differentiable_const (c := a)))
      (∫ a, ‖networkAdjoint L φ hd (auxiliaryTrainingParameters L G t a) (V xy.1) xy.2 j.succ -
        p t (parameterCouplingDepth L j.succ) xy.1 xy.2‖ ^ 2 ∂independentInitializationLaw L μ₀) ≤
          C_P / (L.val : ℝ)) :
    let hφ := hReg.smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
    ∃ (C : ℝ) (F : (L : ℕ+) → ℝ → (Fin L → Θ) → (Fin L → Θ)), 0 ≤ C ∧
      (∀ L a, F L 0 a = a) ∧
      (∀ L a t, t ∈ Icc 0 T → HasDerivWithinAt (fun t => F L t a)
        (layerVelocity ρ hρ L V φ hφ (F L t a)) (Icc 0 T) t) ∧
      (∀ (L : ℕ+), Continuous (fun ta : Icc (0 : ℝ) T × (Fin L → Θ) => F L ta.1 ta.2)) ∧
      ∀ (L : ℕ+) t, t ∈ Icc (0 : ℝ) T →
        parameterCouplingError (independentInitializationLaw L μ₀) L.val
          (fun t j a => F L t a j - auxiliaryTrainingParameters L G t a j) t ≤ C / (L.val : ℝ) := by
  intro hφ
  classical
  have hFamilies (L : ℕ+) := finite_training_family_on ρ hρ L V φ hReg.smooth
    K.coe_nonneg hReg.zero hReg.state_bound hReg.parameter_bound hT
  choose F hF₀ hFD hFC using hFamilies
  let Bf := ∫ xy : X × Z, (K : ℝ) * (Real.exp K * (Real.exp K * ‖V xy.1‖ + ‖xy.2‖)) ∂ρ
  let B := Bf + B_A
  have hBf : 0 ≤ Bf := integral_nonneg (fun _ => by positivity)
  have hB : 0 ≤ B := add_nonneg hBf hBA
  let Cq := Real.exp K * max 1 (K : ℝ)
  let Cp := Real.exp K * max 1 ((K : ℝ) * (Real.exp K * (Real.exp K * R + S)))
  let C₀ := max ((K : ℝ) * P) (K : ℝ)
  let D₀ := 2 * (Cq ^ 2 + C_F) + 4 * (3 * Cp ^ 2 * (2 * Cq ^ 2 + 1) + C_P) + 2 * J ^ 2
  have hC₀ : 0 ≤ C₀ := K.coe_nonneg.trans (le_max_right _ _)
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  let C := Real.exp ((C₀ * (4 + D₀)) * T) - 1
  have hC : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  refine ⟨C, F, hC, hF₀, ?_, hFC, ?_⟩
  · exact hFD
  intro L t ht
  let ξ := independentInitializationLaw L μ₀
  let θf (u : ℝ) (j : Fin L) (a : Fin L → Θ) := F L u a j
  let θa (u : ℝ) (j : Fin L) (a : Fin L → Θ) := G u (layerDepth L j) (a j)
  let vf (u : ℝ) (j : Fin L) (a : Fin L → Θ) := layerVelocity ρ hρ L V φ hφ (F L u a) j
  let va (u : ℝ) (j : Fin L) (a : Fin L → Θ) :=
    continuumCoordinateVelocity ρ φ (z u) (p u) (layerDepth L j) (θa u j a)
  let hd := fun a => hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c := a)))
  let Rz (u : ℝ) (j : Fin L) (a : Fin L → Θ) := ∫ xy,
    ‖forwardState L φ (F L u a) (V xy.1) j.castSucc - z u (layerDepth L j) xy.1‖ ^ 2 ∂ρ
  let Rp (u : ℝ) (j : Fin L) (a : Fin L → Θ) := ∫ xy,
    ‖networkAdjoint L φ hd (F L u a) (V xy.1) xy.2 j.succ -
      p u (layerDepth L j) xy.1 xy.2‖ ^ 2 ∂ρ
  have hFCu (u : ℝ) (hu : u ∈ Icc 0 T) : Continuous (F L u) :=
    (hFC L).comp (continuous_const.prodMk continuous_id :
      Continuous (fun a : Fin L → Θ => ((⟨u, hu⟩ : Icc 0 T), a)))
  have hACu (u : ℝ) (hu : u ∈ Icc 0 T) : Continuous (auxiliaryTrainingParameters L G u) := by
    apply continuous_pi
    intro j
    exact hGC.comp (continuous_const.prodMk
      (continuous_const.prodMk (continuous_apply j)) :
      Continuous (fun a : Fin L → Θ => ((⟨u, hu⟩ : Icc 0 T), layerDepth L j, a j)))
  have hPath (a : Fin L → Θ) (j : Fin L) :
      θf 0 j a = θa 0 j a ∧ ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun u => θf u j a) (vf u j a) (Icc 0 T) u ∧
      HasDerivWithinAt (fun u => θa u j a) (va u j a) (Icc 0 T) u ∧
      ‖vf u j a‖ ≤ B ∧ ‖va u j a‖ ≤ B := by
    refine ⟨?_, ?_⟩
    · simp only [θf, θa, hF₀ L a, hG0]
    · intro u hu
      exact ⟨(hasDerivWithinAt_pi.mp (hFD L a u hu)) j, hGD (layerDepth L j) (a j) u hu,
        (norm_layerVelocity_le ρ hρ L V φ hφ K.coe_nonneg hReg.zero hReg.state_bound
          hReg.parameter_bound (F L u a) j).trans (by dsimp only [B]; linarith),
        (hVB u hu (layerDepth L j) (θa u j a)).trans (by dsimp only [B]; linarith)⟩
  have hDis (u : ℝ) (hu : u ∈ Icc 0 T) (j : Fin L) (a : Fin L → Θ) :
      ‖θf u j a - θa u j a‖ ≤ (B + B) * T := by
    have hDu (r : ℝ) (hr : r ∈ Icc 0 T) :=
      ((hPath a j).2 r hr).1.sub ((hPath a j).2 r hr).2.1
    have hVu (r : ℝ) (hr : r ∈ Icc 0 T) : ‖vf r j a - va r j a‖ ≤ B + B :=
      (norm_sub_le _ _).trans (add_le_add ((hPath a j).2 r hr).2.2.1 ((hPath a j).2 r hr).2.2.2)
    have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hDu hVu ⟨le_rfl,hT⟩ hu
    change ‖(θf u j a - θa u j a) - (θf 0 j a - θa 0 j a)‖ ≤ (B + B) * ‖u - 0‖ at h
    simp only [(hPath a j).1, sub_self, sub_zero, Real.norm_of_nonneg hu.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hu.2 (add_nonneg hB hB))
  have hI (u : ℝ) (hu : u ∈ Icc 0 T) (j : Fin L) :
      Integrable (fun a => ‖θf u j a - θa u j a‖ ^ 2) ξ := by
    have hFCj : Continuous (θf u j) := (continuous_apply j).comp (hFCu u hu)
    have hACj : Continuous (θa u j) := (continuous_apply j).comp (hACu u hu)
    apply Integrable.of_bound ((hFCj.sub hACj).norm.pow 2).aestronglyMeasurable (((B+B)*T)^2)
    filter_upwards [] with a
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hDis u hu j a) 2
  have hModel (u : ℝ) (hu : u ∈ Icc 0 T) (j : Fin L) :
      Integrable (Rz u j) ξ ∧ Integrable (Rp u j) ξ ∧
      (∫ a, Rz u j a ∂ξ) + (∫ a, Rp u j a ∂ξ) ≤
        D₀ * (parameterCouplingError ξ L.val (fun u j a => θf u j a - θa u j a) u + 1 / (L.val : ℝ)) := by
    have hZZ (x : Z) (a : Θ) : ‖fderiv ℝ (fun w => continuumStatePartial φ w a) x‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ (hReg.statePartial_state_lipschitz a)
    have hZΘ (x : Z) (a : Θ) : ‖fderiv ℝ (continuumStatePartial φ x) a‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitz ℝ (hReg.statePartial_parameter_lipschitz x)
    exact parameterCoupling_actual_dataResidual_feedback ξ ρ L V hReg hZZ hZΘ
      (F L u) (auxiliaryTrainingParameters L G u) (hFCu u hu) (hACu u hu)
      (z u) (p u) j (hzC u hu) (hpC u hu) hCF hCP (hBound u hu) (hI u hu)
      (hAuxF u hu L j) (hAuxP u hu L j)
  have hVel (u : ℝ) (hu : u ∈ Ioo 0 T) (j : Fin L) : ∀ᵐ a ∂ξ,
      0 ≤ Rz u j a ∧ 0 ≤ Rp u j a ∧
      ‖vf u j a - va u j a‖ ≤ C₀ * (‖θf u j a - θa u j a‖ + Real.sqrt (Rz u j a) + Real.sqrt (Rp u j a)) := by
    have hu' := Ioo_subset_Icc_self hu
    exact Eventually.of_forall (fun a =>
      ⟨integral_nonneg (fun _ => sq_nonneg _), integral_nonneg (fun _ => sq_nonneg _),
        layerVelocity_continuumVelocity_le_dataRMS ρ hρ L V hReg (F L u a) j (θa u j a)
          (z u) (p u) (layerDepth L j) (hzC u hu' _) (hpC u hu' _)
          ((hBound u hu').mono (fun _ hxy => hxy.2.2.2.1 _))⟩)
  have hVf (u : ℝ) (hu : u ∈ Icc 0 T) (j : Fin L) : AEStronglyMeasurable (vf u j) ξ :=
    ((continuous_apply j).comp
      ((locallyLipschitz_layerVelocity ρ hρ L V φ hReg.smooth).continuous.comp (hFCu u hu))).aestronglyMeasurable
  have hVa (u : ℝ) (hu : u ∈ Icc 0 T) (j : Fin L) : AEStronglyMeasurable (va u j) ξ :=
    ((hVcont u hu (layerDepth L j)).comp ((continuous_apply j).comp (hACu u hu))).aestronglyMeasurable
  exact parameterCoupling_of_bounded_training_trajectories ξ L.val L.property hT hC₀ hD₀ hB
    θf θa vf va Rz Rp
    (fun u hu j => ((continuous_apply j).comp (hFCu u hu)).aestronglyMeasurable)
    (fun u hu j => ((continuous_apply j).comp (hACu u hu)).aestronglyMeasurable)
    hVf hVa (Eventually.of_forall hPath)
    (fun u hu j => ⟨(hModel u (Ioo_subset_Icc_self hu) j).1, (hModel u (Ioo_subset_Icc_self hu) j).2.1⟩)
    hVel (fun u hu j => (hModel u (Ioo_subset_Icc_self hu) j).2.2) t ht

end CompositionalNetwork
