import CompositionalNetwork.CLT.FiniteForcing
import CompositionalNetwork.Continuum

/-! The exact finite covariance of (39) in its original initialization law. -/

namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Finset Filter
open scoped InnerProductSpace ProbabilityTheory

variable {𝒯 Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual left-cell sample field with independent initial labels at
their own depths. Time may be the closed physical interval subtype. -/
noncomputable def initializedSamplingField (L : ℕ+) (F : 𝒯 → Depth → Θ → H)
    (t : 𝒯) (s : ℝ) (a : Fin L → Θ) : H :=
  finiteSamplingField L (fun t i => F t (layerDepth L i)) (fun i a => a i) t s a

/-- The prelimit analogue of (41). The inner integral is under the exact
initial one-depth marginal, and both factors evaluate the very same
initial label, including at two different training times. -/
theorem initializedSamplingField_covariance
    (L : ℕ+) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : 𝒯 → Depth → Θ → H) {M : ℝ} (hBound : ∀ t s a, ‖F t s a‖ ≤ M)
    (hContinuous : ∀ t s, Continuous (F t s))
    (hCenter : ∀ t s h, (∫ a, ⟪F t s a, h⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (t t' : 𝒯) (s r : ℝ) (h k : H) :
    (∫ a, ⟪initializedSamplingField L F t s a, h⟫_ℝ *
      ⟪initializedSamplingField L F t' r a, k⟫_ℝ ∂independentInitializationLaw L μ₀) =
      (L.val : ℝ)⁻¹ * ∑ i : Fin L, (forcingWeight L i s * forcingWeight L i r) *
        (∫ a, ⟪F t (layerDepth L i) a, h⟫_ℝ * ⟪F t' (layerDepth L i) a, k⟫_ℝ
          ∂depthMarginal μ₀ (layerDepth L i)) := by
  let ν := independentInitializationLaw L μ₀
  let ϑ (i : Fin L) (a : Fin L → Θ) := a i
  let B (u : 𝒯) (i : Fin L) (w : H) (a : Θ) := ⟪F u (layerDepth L i) a, w⟫_ℝ
  have hϑ (i : Fin L) : Measurable (ϑ i) := measurable_pi_apply i
  have hB (u : 𝒯) (i : Fin L) (w : H) : Measurable (B u i w) :=
    ((hContinuous u (layerDepth L i)).inner continuous_const).measurable
  have hN (u : 𝒯) (i : Fin L) (w : H) (a : Θ) : ‖B u i w a‖ ≤ M * ‖w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBound _ _ _) (norm_nonneg _))
  have hMap (i : Fin L) (g : Θ → ℝ) (hg : Measurable g) :
      (∫ a, g (ϑ i a) ∂ν) = ∫ a, g a ∂depthMarginal μ₀ (layerDepth L i) := by
    rw [← independentInitializationLaw_map_eval L μ₀ i]
    exact (integral_map (hϑ i).aemeasurable hg.aestronglyMeasurable).symm
  have hB₀ (i : Fin L) : (∫ a, B t i h (ϑ i a) ∂ν) = 0 :=
    (hMap i _ (hB t i h)).trans (hCenter t (layerDepth L i) h)
  have hInt (i j : Fin L) : Integrable (fun a => B t i h (ϑ i a) * B t' j k (ϑ j a)) ν := by
    apply Integrable.of_bound (((hB t i h).comp (hϑ i)).mul
      ((hB t' j k).comp (hϑ j))).aestronglyMeasurable ((M * ‖h‖) * (M * ‖k‖))
    apply Eventually.of_forall
    intro a
    rw [norm_mul]
    exact mul_le_mul (hN _ _ _ _) (hN _ _ _ _) (norm_nonneg _)
      ((norm_nonneg _).trans (hN t i h (ϑ i a)))
  unfold initializedSamplingField
  rw [integral_finiteSamplingField_inner_mul_eq
    L (fun u i => F u (layerDepth L i)) ϑ hϑ (independentInitializationLaw_iIndepFun L μ₀)
    t t' s r h k (fun i => hB t i h) (fun i => hB t' i k) hB₀ hInt]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hMap i (fun a => B t i h a * B t' i k a) ((hB t i h).mul (hB t' i k))]

end CompositionalNetwork
