import CompositionalNetwork.CLT.WeightedResponseKernel

/-! Joint continuity of the actual two-label kernel from strongly
continuous uniform readout: operator-norm continuity of canonical label
evaluation is neither needed nor assumed. -/
namespace CompositionalNetwork
open MeasureTheory Filter Topology

variable {A B E H : Type*}
  [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Uniform op norm plus continuity of every fixed-input test makes the
variable-argument readout jointly continuous. -/
theorem continuous_boundedStrongReadout_uncurry
    (R : A → E →L[ℝ] H) {M : ℝ}
    (hR : ∀ v, Continuous (fun a => R a v))
    (hM : ∀ a, ‖R a‖ ≤ M) :
    Continuous (fun av : A × E => R av.1 av.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let g (y : A × E) := M*‖y.2-x.2‖ + ‖R y.1 x.2-R x.1 x.2‖
  have hg : Continuous g :=
    (continuous_const.mul (continuous_snd.sub continuous_const).norm).add
      (((hR x.2).comp continuous_fst).sub continuous_const).norm
  have hg₀ : g x = 0 := by simp [g]
  have hLim := hg.continuousAt (x:=x)
  rw [ContinuousAt,hg₀] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => norm_nonneg _)
  intro y
  have hB : ‖R y.1 y.2-R y.1 x.2‖ ≤ M*‖y.2-x.2‖ := by
    rw [← map_sub]
    exact ((R y.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM y.1) (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub (R y.1 y.2) (R y.1 x.2) (R x.1 x.2)).trans
    (add_le_add hB le_rfl)

variable [MeasurableSpace A] [CompleteSpace H]

/-- The doubly centered weighted kernel is jointly continuous in both
literal sampled labels, allowing the real diagonal evaluation. -/
theorem continuous_twoCenteredWeightedKernel_uncurry
    (μ : Measure A) [IsProbabilityMeasure μ] (R : A → E →L[ℝ] H) (M : ℝ)
    (hR : ∀ v, AEStronglyMeasurable (fun a => R a v) μ)
    (hM : ∀ a, ‖R a‖ ≤ M) (w : B → E)
    (hC : ∀ v, Continuous (fun a => R a v)) (hw : Continuous w) :
    Continuous (Function.uncurry (twoCenteredWeightedKernel μ R M hR hM w)) := by
  have h : Continuous (fun ab : A × B => R ab.1 (w ab.2)) :=
    (continuous_boundedStrongReadout_uncurry R hC hM).comp
      (continuous_fst.prodMk (hw.comp continuous_snd))
  have h' : Continuous (fun ab : A × B => averagedWeightedReadout μ R M hR hM (w ab.2)) :=
    (averagedWeightedReadout μ R M hR hM).continuous.comp (hw.comp continuous_snd)
  simpa only [Function.uncurry,twoCenteredWeightedKernel,ContinuousLinearMap.sub_apply] using h.sub h'

end CompositionalNetwork
