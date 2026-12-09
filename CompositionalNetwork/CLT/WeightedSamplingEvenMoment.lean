import CompositionalNetwork.CLT.IndependentHilbertEvenMoments
import CompositionalNetwork.CLT.DiscreteSamplingCovariance

/-! Eighth moments for the exact independent initialization law. -/
namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Finset Filter
open scoped InnerProductSpace ProbabilityTheory

variable {Θ H : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Eighth moment with the deterministic squared budget of precisely
those row weights and envelopes; the constant does not depend on the
width, underlying label distribution, or output dimension. -/
theorem initialized_weighted_row_eighthMoment_le
    (L : ℕ+) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (g : Fin L → Θ → H) (hg : ∀ i, Continuous (g i))
    (q : Fin L → ℝ) (M : Fin L → ℝ) (hM : ∀ i,0≤M i)
    (hB : ∀ i a, ‖g i a‖≤M i)
    (h0 : ∀ i k, (∫ a, ⟪g i a,k⟫_ℝ ∂depthMarginal μ₀ (layerDepth L i))=0) :
    (∫ a, (‖(Real.sqrt (L.val:ℝ))⁻¹ • ∑ i, q i • g i (a i)‖^2)^4
      ∂independentInitializationLaw L μ₀) ≤
      hilbertEvenMomentConstant 4 * ((L.val:ℝ)⁻¹ * ∑ i, (q i)^2*(M i)^2)^4 := by
  let c := (Real.sqrt (L.val:ℝ))⁻¹
  let ν := independentInitializationLaw L μ₀
  let f (i : Fin L) (a : Θ) := (c*q i) • g i a
  let X (i : Fin L) (a : Fin L → Θ) := f i (a i)
  let B (i : Fin L) := |c*q i| * M i
  have hG (i : Fin L) : Integrable (g i) (depthMarginal μ₀ (layerDepth L i)) :=
    Integrable.of_bound (hg i).aestronglyMeasurable (M i) (Eventually.of_forall (hB i))
  have hG₀ (i : Fin L) : (∫ a, g i a ∂depthMarginal μ₀ (layerDepth L i))=0 := by
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ (g i) (hG i)
    intro k
    simpa only [real_inner_comm k] using h0 i k
  have hf (i : Fin L) : Measurable (f i) := ((hg i).const_smul (c*q i)).measurable
  have hX (i : Fin L) : Measurable (X i) := (hf i).comp (measurable_pi_apply i)
  have hInd : iIndepFun X ν :=
    (independentInitializationLaw_iIndepFun L μ₀).comp f hf
  have hBI (i : Fin L) : ∀ᵐ a ∂ν, ‖X i a‖≤B i := by
    apply Eventually.of_forall
    intro a
    change ‖(c*q i) • g i (a i)‖ ≤ |c*q i| * M i
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB i _) (abs_nonneg _)
  have hC (i : Fin L) : (∫ a, X i a ∂ν)=0 := by
    have hm : (∫ a, f i (a i) ∂ν) = ∫ a, f i a ∂depthMarginal μ₀ (layerDepth L i) := by
      rw [← independentInitializationLaw_map_eval L μ₀ i]
      exact (integral_map (measurable_pi_apply i).aemeasurable (hf i).aestronglyMeasurable).symm
    change (∫ a, f i (a i) ∂ν)=0
    rw [hm]
    change (∫ a, (c*q i) • g i a ∂depthMarginal μ₀ (layerDepth L i))=0
    rw [integral_smul,hG₀,smul_zero]
  have hI := (hilbert_evenMoment_independent_sum (Ω := (Fin L → Θ)) (H:=H) (ι:=Fin L) 4).2
    ν X hX hInd B (fun i => mul_nonneg (abs_nonneg _) (hM i)) hBI hC Finset.univ
  have hW (a : Fin L → Θ) : (∑ i, X i a) = c • ∑ i, q i • g i (a i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul c (q i) (g i (a i)))
  have hc : c^2=(L.val:ℝ)⁻¹ := by
    dsimp [c]
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hE (i : Fin L) : (B i)^2 = (L.val:ℝ)⁻¹*((q i)^2*(M i)^2) := by
    dsimp only [B]
    rw [mul_pow, sq_abs, mul_pow,hc,mul_assoc]
  simp only [hW,hE,← Finset.mul_sum] at hI
  exact hI

end CompositionalNetwork
