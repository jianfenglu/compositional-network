import CompositionalNetwork.CLT.WeightedSamplingEvenMoment
import CompositionalNetwork.CLT.SamplingDepthWeights

/-! Native sampling-field increment bounds in (182) and (184), p=8. -/
namespace CompositionalNetwork
open MeasureTheory Finset Filter
open scoped InnerProductSpace

variable {𝒯 Θ H : Type*}
variable [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Depth fourth-power bound for the true eighth moment, uniformly
across the partial-cell interpolation, including close points inside a cell. -/
theorem initializedSamplingField_depth_eighthMoment_le
    (L : ℕ+) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : 𝒯 → Depth → Θ → H) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ t s a, ‖F t s a‖≤M) (hC : ∀ t s, Continuous (F t s))
    (h0 : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (t : 𝒯) (s r : Depth) :
    (∫ a, (‖initializedSamplingField L F t s a-initializedSamplingField L F t r a‖^2)^4
      ∂independentInitializationLaw L μ₀) ≤
      hilbertEvenMomentConstant 4 * (M^2 * |(s:ℝ)-(r:ℝ)|)^4 := by
  let q (i : Fin L) := forcingWeight L i s - forcingWeight L i r
  have hEq (a : Fin L → Θ) :
      initializedSamplingField L F t s a - initializedSamplingField L F t r a =
        (Real.sqrt (L.val:ℝ))⁻¹ • ∑ i, q i • F t (layerDepth L i) (a i) := by
    simp only [initializedSamplingField, finiteSamplingField, ← smul_sub, ← Finset.sum_sub_distrib,
      ← sub_smul, q]
  simp_rw [hEq]
  have h := initialized_weighted_row_eighthMoment_le L μ₀ (fun i => F t (layerDepth L i))
    (fun i => hC t (layerDepth L i)) q (fun _ => M) (fun _ => hM)
    (fun i => hB t (layerDepth L i)) (fun i => h0 t (layerDepth L i))
  apply h.trans
  have hL : 0 < (L.val:ℝ) := Nat.cast_pos.mpr L.pos
  have hQ : (∑ i, (q i)^2) ≤ (L.val:ℝ)*|(s:ℝ)-(r:ℝ)| :=
    sum_sq_forcingWeight_sub_le L s.property r.property
  have hD : (L.val:ℝ)⁻¹*(∑ i, (q i)^2*M^2) ≤ M^2*|(s:ℝ)-(r:ℝ)| := by
    rw [← Finset.sum_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (sq_nonneg M)) (inv_nonneg.mpr hL.le)).trans_eq
    calc
      _ = ((L.val:ℝ)⁻¹*(L.val:ℝ))*(M^2*|(s:ℝ)-(r:ℝ)|) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hL.ne',one_mul]
  have hK : 0 ≤ hilbertEvenMomentConstant 4 :=
    zero_le_one.trans (hilbert_evenMoment_independent_sum (Ω:=Fin L→Θ) (H:=H) (ι:=Fin L) 4).1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD 4) hK

/-- At fixed depth the true eighth moment is of order |t-t'|⁸. The
two training times use each of the *same* sampled initial labels. -/
theorem initializedSamplingField_time_eighthMoment_le
    (L : ℕ+) (μ₀ : Measure (ParameterPath Θ)) [IsProbabilityMeasure μ₀]
    (F : 𝒯 → Depth → Θ → H) {M : ℝ}
    (hB : ∀ t s a, ‖F t s a‖≤M) (hC : ∀ t s, Continuous (F t s))
    (h0 : ∀ t s k, (∫ a, ⟪F t s a,k⟫_ℝ ∂depthMarginal μ₀ s) = 0)
    (t t' : 𝒯) (s : Depth) {D : ℝ} (hD : 0 ≤ D)
    (hLip : ∀ r a, ‖F t r a-F t' r a‖≤D) :
    (∫ a, (‖initializedSamplingField L F t s a-initializedSamplingField L F t' s a‖^2)^4
      ∂independentInitializationLaw L μ₀) ≤ hilbertEvenMomentConstant 4 * (D^2)^4 := by
  let q (i : Fin L) := forcingWeight L i s
  let g (i : Fin L) (a : Θ) := F t (layerDepth L i) a-F t' (layerDepth L i) a
  have hEq (a : Fin L → Θ) :
      initializedSamplingField L F t s a - initializedSamplingField L F t' s a =
        (Real.sqrt (L.val:ℝ))⁻¹ • ∑ i, q i • g i (a i) := by
    simp only [initializedSamplingField, finiteSamplingField, ← smul_sub, ← Finset.sum_sub_distrib, q,g]
  have hg (i : Fin L) : Continuous (g i) := (hC t (layerDepth L i)).sub (hC t' (layerDepth L i))
  have hi (u : 𝒯) (i : Fin L) (k : H) : Integrable
      (fun a => ⟪F u (layerDepth L i) a,k⟫_ℝ) (depthMarginal μ₀ (layerDepth L i)) := by
    apply Integrable.of_bound (((hC u (layerDepth L i)).inner continuous_const).aestronglyMeasurable) (M*‖k‖)
    exact Eventually.of_forall fun a =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB _ _ _) (norm_nonneg _))
  have hg0 (i : Fin L) (k : H) :
      (∫ a, ⟪g i a,k⟫_ℝ ∂depthMarginal μ₀ (layerDepth L i))=0 := by
    simp only [g, inner_sub_left]
    rw [integral_sub (hi t i k) (hi t' i k), h0, h0, sub_self]
  simp_rw [hEq]
  have h := initialized_weighted_row_eighthMoment_le L μ₀ g hg q (fun _ => D) (fun _ => hD)
    (fun i => hLip (layerDepth L i)) hg0
  apply h.trans
  have hL : 0 < (L.val:ℝ) := Nat.cast_pos.mpr L.pos
  have hQ : (∑ i : Fin L, (q i)^2) ≤ (L.val:ℝ) := by
    calc
      _ ≤ ∑ _ : Fin L, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        simpa only [one_pow] using pow_le_pow_left₀ (forcingWeight_nonneg L i s) (forcingWeight_le_one L i s) 2
      _ = _ := by simp
  have hBound : (L.val:ℝ)⁻¹*(∑ i, (q i)^2*D^2) ≤ D^2 := by
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (sq_nonneg D))
      (inv_nonneg.mpr hL.le)).trans_eq (by rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul])
  have hK : 0 ≤ hilbertEvenMomentConstant 4 :=
    zero_le_one.trans (hilbert_evenMoment_independent_sum (Ω:=Fin L→Θ) (H:=H) (ι:=Fin L) 4).1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBound 4) hK

end CompositionalNetwork
