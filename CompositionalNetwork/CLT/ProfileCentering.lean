import CompositionalNetwork.CLT.ContinuumProfiles
import Mathlib.MeasureTheory.Integral.Prod

/-! Pointwise centering yields centering in the genuine Hilbert readouts. -/

namespace CompositionalNetwork
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

section Fubini
variable {A D E : Type*} [MeasurableSpace A] [MeasurableSpace D]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A jointly measurable pointwise centered family with a uniform data bound
has all its L² projections centered. The test need only be in L², not
bounded nor continuous. -/
theorem integral_inner_toLp_eq_zero_of_pointwise_centering
    (ν : Measure A) [IsProbabilityMeasure ν] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (F : A → D → E) (hF : Measurable (Function.uncurry F)) (hLp : ∀ a, MemLp (F a) 2 ρ)
    {M : ℝ} (hBound : ∀ a, ∀ᵐ x ∂ρ, ‖F a x‖ ≤ M)
    (hCenter : ∀ x, (∫ a, F a x ∂ν) = 0) (k : Lp E 2 ρ) :
    (∫ a, ⟪(hLp a).toLp (F a), k⟫_ℝ ∂ν) = 0 ∧
    Integrable (fun a => ⟪(hLp a).toLp (F a), k⟫_ℝ) ν := by
  let g (a : A) (x : D) := ⟪k x, F a x⟫_ℝ
  have hg : AEStronglyMeasurable (Function.uncurry g) (ν.prod ρ) :=
    ((Lp.aestronglyMeasurable k).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).inner
      hF.aestronglyMeasurable
  have hki : Integrable (fun x => ‖k x‖) ρ := by
    have hk' : MemLp (fun x => k x) 1 ρ := (Lp.memLp k).mono_exponent (by norm_num)
    exact (memLp_one_iff_integrable.mp hk').norm
  have hkP : Integrable (fun ax : A × D => ‖k ax.2‖) (ν.prod ρ) := by
    have H : Integrable (fun x => ‖k x‖) ((ν.prod ρ).map Prod.snd) := by
      rw [measurePreserving_snd.map_eq]
      exact hki
    exact H.comp_measurable measurable_snd
  have ha : ∀ᵐ ax ∂ν.prod ρ, ‖F ax.1 ax.2‖ ≤ M := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun ax => ‖F ax.1 ax.2‖ ≤ M) ?_).2
    · exact Eventually.of_forall hBound
    · exact measurableSet_le hF.norm measurable_const
  have hGi : Integrable (Function.uncurry g) (ν.prod ρ) := by
    apply (hkP.const_mul M).mono' hg
    filter_upwards [ha] with ax hax
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hax (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hInt (a : A) : ⟪(hLp a).toLp (F a), k⟫_ℝ = ∫ x, g a x ∂ρ := by
    rw [real_inner_comm, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hLp a).coeFn_toLp] with x hx
    simp only [g, hx]
  have hRow : ∀ᵐ x ∂ρ, Integrable (fun a => F a x) ν := by
    have ha' : ∀ᵐ x ∂ρ, ∀ᵐ a ∂ν, ‖F a x‖ ≤ M :=
      ((Measure.ae_ae_comm (p := fun a x => ‖F a x‖ ≤ M)
        (measurableSet_le hF.norm measurable_const)).1 (Eventually.of_forall hBound))
    filter_upwards [ha'] with x hx
    exact Integrable.of_bound (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable M hx
  have hZero : ∀ᵐ x ∂ρ, (∫ a, g a x ∂ν) = 0 := by
    filter_upwards [hRow] with x hx
    rw [show (∫ a, g a x ∂ν) = ⟪k x, (∫ a, F a x ∂ν)⟫_ℝ from integral_inner hx _,
      hCenter x, inner_zero_right]
  simp_rw [hInt]
  constructor
  · rw [integral_integral_swap hGi, integral_congr_ae hZero, integral_zero]
  · exact hGi.integral_prod_left

end Fubini
end CompositionalNetwork
