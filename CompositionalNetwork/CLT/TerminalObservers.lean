import CompositionalNetwork.CLT.SamplingPhysicalRectangle

/-! Terminal-depth and training-loss observations used after asymptotic linearization. -/
namespace CompositionalNetwork
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-- Restrict a continuous physical rectangle field to its terminal-depth edge. -/
def cltTerminalDepth {T : ℝ} {H : Type*} [TopologicalSpace H]
    (f : C((Icc (0 : ℝ) T) × Depth, H)) : C(Icc (0 : ℝ) T,H) :=
  f.comp ⟨fun t => (t, (1 : Depth)), continuous_id.prodMk continuous_const⟩

@[simp] theorem cltTerminalDepth_apply {T : ℝ} {H : Type*} [TopologicalSpace H]
    (f : C((Icc (0 : ℝ) T) × Depth,H)) (t : Icc (0 : ℝ) T) :
    cltTerminalDepth f t = f (t,1) := rfl

theorem continuous_cltTerminalDepth {T : ℝ} {H : Type*} [TopologicalSpace H] :
    Continuous (cltTerminalDepth (T:=T) (H:=H)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- The linear fluctuation observable for squared loss, after lifting the
forward field into the residual's Hilbert space. -/
noncomputable def cltLossObserver {T : ℝ} {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lift : H →L[ℝ] E) (residual : C(Icc (0 : ℝ) T,E))
    (g : C(Icc (0 : ℝ) T,H)) : C(Icc (0 : ℝ) T,ℝ) :=
  ⟨fun t => ⟪residual t, lift (g t)⟫_ℝ,
    residual.continuous.inner (lift.continuous.comp g.continuous)⟩

theorem continuous_cltLossObserver {T : ℝ} {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lift : H →L[ℝ] E) (residual : C(Icc (0 : ℝ) T,E)) :
    Continuous (cltLossObserver lift residual) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (residual.continuous.comp continuous_snd).inner
    (lift.continuous.comp continuous_eval)

theorem clt_squared_loss_exact_expansion {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r g : E) {a : ℝ} (ha : a ≠ 0) :
    a * (‖r + a⁻¹ • g‖ ^ 2 / 2 - ‖r‖ ^ 2 / 2) =
      ⟪r, g⟫_ℝ + ‖g‖ ^ 2 / (2 * a) := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring


/-- Continuous mapping for the terminal-depth edge of (51). -/
theorem cltTerminalDepth_weak_convergence {T : ℝ} {H : Type*} [TopologicalSpace H]
    [MeasurableSpace C((Icc (0 : ℝ) T) × Depth,H)]
    [OpensMeasurableSpace C((Icc (0 : ℝ) T) × Depth,H)]
    [MeasurableSpace C(Icc (0 : ℝ) T,H)] [BorelSpace C(Icc (0 : ℝ) T,H)]
    {Q : ℕ → ProbabilityMeasure C((Icc (0 : ℝ) T) × Depth,H)}
    {R : ProbabilityMeasure C((Icc (0 : ℝ) T) × Depth,H)}
    (h : Tendsto Q atTop (𝓝 R)) :
    Tendsto
      (fun n => (Q n).map continuous_cltTerminalDepth.measurable.aemeasurable) atTop
      (𝓝 (R.map continuous_cltTerminalDepth.measurable.aemeasurable)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q R h continuous_cltTerminalDepth

/-- Continuous mapping for the leading training-loss term; the quadratic
error in the exact expansion is handled separately. -/
theorem cltLossObserver_weak_convergence {T : ℝ} {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace C(Icc (0 : ℝ) T,H)] [OpensMeasurableSpace C(Icc (0 : ℝ) T,H)]
    [MeasurableSpace C(Icc (0 : ℝ) T,ℝ)] [BorelSpace C(Icc (0 : ℝ) T,ℝ)]
    (lift : H →L[ℝ] E) (residual : C(Icc (0 : ℝ) T,E))
    {Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T,H)}
    {R : ProbabilityMeasure C(Icc (0 : ℝ) T,H)}
    (h : Tendsto Q atTop (𝓝 R)) :
    Tendsto
      (fun n => (Q n).map (continuous_cltLossObserver lift residual).measurable.aemeasurable) atTop
      (𝓝 (R.map (continuous_cltLossObserver lift residual).measurable.aemeasurable)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q R h
    (continuous_cltLossObserver lift residual)

end CompositionalNetwork
