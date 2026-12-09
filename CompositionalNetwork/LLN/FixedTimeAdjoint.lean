module

public import CompositionalNetwork.FiniteBounds
public import CompositionalNetwork.LLN.AdjointEulerDefect
public import CompositionalNetwork.LLN.AuxiliaryAdjoint
public import CompositionalNetwork.LLN.SamplingMoments

@[expose] public section

/-!
# Intermediate adjoint estimate from the actual averaged depth equation

The local moment bounds and the backward quadrature are derived from
bounded sampled Jacobians and the solved continuum adjoint. The
terminal is deterministic: conditional centering does not use the
ordinary finite adjoint terminal.
-/

namespace CompositionalNetwork
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
local notation "Z" => EuclideanSpace ℝ d

omit [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
  [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
  [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)] in
private theorem bounded_adjointMoment {X : Ω → Z}
    (hX : AEStronglyMeasurable X μ) {R : ℝ} (hR : ∀ ω, ‖X ω‖ ≤ R) :
    Integrable X μ ∧ Integrable (fun ω => ‖X ω‖ ^ 2) μ ∧
      (∫ ω, ‖X ω‖ ^ 2 ∂μ) ≤ R ^ 2 := by
  have hSq (ω : Ω) : ‖X ω‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR ω) 2
  have h2 : Integrable (fun ω => ‖X ω‖ ^ 2) μ := by
    apply Integrable.of_bound (hX.norm.pow 2) (R ^ 2)
    filter_upwards [] with ω
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X ω‖)] using hSq ω
  refine ⟨Integrable.of_bound hX R (Filter.Eventually.of_forall hR), h2, ?_⟩
  simpa using integral_mono_ae h2 (integrable_const (R ^ 2)) (Filter.Eventually.of_forall hSq)

@[simp] theorem llnDepthGrid_last (L : ℕ+) : llnDepthGrid L (Fin.last L) = 1 := by
  unfold llnDepthGrid
  rw [Fin.val_last, div_self]
  exact_mod_cast Nat.ne_of_gt L.pos

/-- At a fixed time/input, (28) has its claimed mean square error at
every endpoint. Euler consistency and moments are consequences, not
separate tail assumptions. -/
theorem intermediateAdjoint_secondMoment_le_of_averagedDepth
    (L : ℕ+) {J : Fin L → Ω → (Z →L[ℝ] Z)}
    (hJ : ∀ i, Measurable (J i)) (hInd : iIndepFun J μ)
    (A : ℝ → Z →L[ℝ] Z) (p : ℝ → Z) (terminal : Z) (hTerminal : p 1 = terminal)
    {C D K M : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hOp : ∀ i ω, ‖J i ω‖ ≤ C)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ‖A s‖ ≤ C)
    (hALip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖A r - A s‖ ≤ D * |r - s|)
    (hpLip : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖p r - p s‖ ≤ K * |r - s|)
    (hpB : ∀ s ∈ Icc (0 : ℝ) 1, ‖p s‖ ≤ M)
    (hMean : ∀ (i : Fin L) u, (∫ ω, (J i ω).adjoint u ∂μ) = A (llnDepthGrid L i.castSucc) u)
    (hODE : ∀ i : Fin L, p (llnDepthGrid L i.castSucc) - p (llnDepthGrid L i.succ) =
      ∫ r in llnDepthGrid L i.castSucc..llnDepthGrid L i.succ, A r (p r))
    (j : Fin (L.val + 1)) :
    (∫ ω, ‖backwardState L (fun i => J i ω) terminal j - p (llnDepthGrid L j)‖ ^ 2 ∂μ) ≤
      (3 * (C * M) ^ 2 + 4 * (2 * C * K + D * M) ^ 2) *
        Real.exp (2 * C + 3 * C ^ 2 + 1) / (L.val : ℝ) := by
  let ref (i : Fin (L.val + 1)) := p (llnDepthGrid L i)
  let blk (u : Z) (T : Z →L[ℝ] Z) := T.adjoint u
  have hBlk : Measurable (Function.uncurry blk) := by
    have H : Continuous (Function.uncurry blk) :=
      (ContinuousLinearMap.adjoint.continuous.comp continuous_snd).clm_apply continuous_fst
    exact H.measurable
  have hState (i : Fin (L.val + 1)) :
      Measurable (fun ω => backwardState L (fun k => J k ω) terminal i) := by
    have G := measurable_forwardState_of_layers L hBlk (fun k => hJ k.rev) terminal i.rev
    have he (ω : Ω) : backwardState L (fun k => J k ω) terminal i =
        forwardState L blk (fun k => J k.rev ω) terminal i.rev := by
      have H := backwardState_rev_eq_forwardState L (fun k => J k ω) terminal i.rev
      simpa only [Fin.rev_rev, blk] using H
    rw [funext he]
    exact G
  have hE (i : Fin (L.val + 1)) :=
    bounded_adjointMoment (μ := μ) ((hState i).sub measurable_const).aestronglyMeasurable
      (fun ω => (norm_sub_le (backwardState L (fun k => J k ω) terminal i) (ref i)).trans
        (add_le_add (norm_backwardState_le_exp L hC _ (fun k => hOp k ω) terminal i)
          (hpB _ (llnDepthGrid_mem_unitInterval L i))))
  have hSample (i : Fin L) :=
    bounded_adjointMoment (μ := μ)
      (show AEStronglyMeasurable (fun ω => blk (ref i.succ) (J i ω)) μ from by
        let g : Ω → Z × (Z →L[ℝ] Z) := fun ω => (ref i.succ, J i ω)
        have hg : Measurable g := measurable_const.prodMk (hJ i)
        have hBg : Measurable ((Function.uncurry blk) ∘ g) := hBlk.comp hg
        exact hBg.aestronglyMeasurable)
      (fun ω => ((J i ω).adjoint.le_opNorm (ref i.succ)).trans (by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul (hOp i ω) (hpB _ (llnDepthGrid_mem_unitInterval L i.succ))
          (norm_nonneg _) hC))
  have hNoise (i : Fin L) :=
    integral_norm_scaled_sub_mean_sq_le (hSample i).1 (hSample i).2.1 ((L.val : ℝ)⁻¹)
  have hDefect (i : Fin L) :
      ‖(L.val : ℝ)⁻¹ • (∫ ω, (J i ω).adjoint (ref i.succ) ∂μ) -
        (ref i.castSucc - ref i.succ)‖ ≤ (2 * C * K + D * M) * ((L.val : ℝ)⁻¹) ^ 2 := by
    rw [hMean]
    exact norm_backwardEuler_defect_le L A p hC hD hK hM hA hALip hpLip hpB hODE i
  have hRefLast : ref (Fin.last L) = terminal := by simpa only [ref, llnDepthGrid_last] using hTerminal
  have hB : 0 ≤ 2 * C * K + D * M := by positivity
  apply auxiliaryAdjoint_secondMoment_le_of_localBounds L hJ hInd terminal ref hRefLast
    hC hB (sq_nonneg _) hOp
    (fun i => (hE i).1) (fun i => (hE i).2.1) (fun i => (hSample i).1)
    (fun i => (hNoise i).1) ?_ hDefect j
  intro i
  exact (hNoise i).2.trans (by
    rw [mul_comm ((L.val : ℝ)⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_right (hSample i).2.2 (sq_nonneg _))

end CompositionalNetwork
