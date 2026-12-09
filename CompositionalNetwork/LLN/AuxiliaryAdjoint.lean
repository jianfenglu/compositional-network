module

public import CompositionalNetwork.LLN.AuxiliaryForward

@[expose] public section

/-!
# Reversed auxiliary adjoint errors (Appendix B.3)

The intermediate adjoint (28) uses the deterministic continuum terminal
and deterministic continuum-state inputs. Reading its recurrence in the
opposite order implements strict-suffix conditioning using the already
checked strict-prefix receiver. No independence is asserted for an
adjoint with the random finite terminal.
-/

namespace CompositionalNetwork

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The existing backward recurrence is literally a forward residual
recurrence over reversed layer indices with adjoint residual blocks. -/
theorem backwardState_rev_eq_forwardState
    (L : ℕ+) (J : Fin L → E →L[ℝ] E) (terminal : E)
    (i : Fin (L.val + 1)) :
    backwardState L J terminal i.rev =
      forwardState L (fun (p : E) (A : E →L[ℝ] E) => A.adjoint p) (fun k => J k.rev) terminal i := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.rev_zero, backwardState_last, forwardState_zero]
  | succ i hi =>
    rw [Fin.rev_succ, backwardState_castSucc, forwardState_succ, ← Fin.rev_castSucc, hi]
    simp [map_add, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply]

end Reverse

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d]
variable [MeasurableSpace (EuclideanSpace ℝ d)] [BorelSpace (EuclideanSpace ℝ d)]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

local notation "Z" => EuclideanSpace ℝ d

variable [MeasurableSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]
variable [BorelSpace (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d)]

set_option maxHeartbeats 500000 in
/-- The auxiliary adjoint depends only on the strictly later sampled
Jacobians at the input to each backward cell. Using the deterministic
terminal, the LLN follows from the literal reversed recurrence and
independence of those sampled Jacobians across layers. Local moment
and consistency inputs have the signs and index choices in (137)–(139). -/
theorem auxiliaryAdjoint_secondMoment_le_of_localBounds
    (L : ℕ+) {J : Fin L → Ω → (Z →L[ℝ] Z)}
    (hJ : ∀ i, Measurable (J i)) (hInd : iIndepFun J μ)
    (terminal : Z) (p : Fin (L.val + 1) → Z) (hTerminal : p (Fin.last L) = terminal)
    {C B V : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hOp : ∀ i ω, ‖J i ω‖ ≤ C)
    (hE : ∀ j, Integrable (fun ω => backwardState L (fun k => J k ω) terminal j - p j) μ)
    (hEsq : ∀ j, Integrable
      (fun ω => ‖backwardState L (fun k => J k ω) terminal j - p j‖ ^ 2) μ)
    (hX : ∀ i : Fin L, Integrable (fun ω => (J i ω).adjoint (p i.succ)) μ)
    (hJsq : ∀ i : Fin L, Integrable (fun ω =>
      ‖(L.val : ℝ)⁻¹ • ((J i ω).adjoint (p i.succ) -
        ∫ w, (J i w).adjoint (p i.succ) ∂μ)‖ ^ 2) μ)
    (hNoise : ∀ i : Fin L, (∫ ω,
      ‖(L.val : ℝ)⁻¹ • ((J i ω).adjoint (p i.succ) -
        ∫ w, (J i w).adjoint (p i.succ) ∂μ)‖ ^ 2 ∂μ) ≤ V * ((L.val : ℝ)⁻¹) ^ 2)
    (hDefect : ∀ i : Fin L, ‖(L.val : ℝ)⁻¹ •
      (∫ w, (J i w).adjoint (p i.succ) ∂μ) - (p i.castSucc - p i.succ)‖ ≤
        B * ((L.val : ℝ)⁻¹) ^ 2)
    (j : Fin (L.val + 1)) :
    (∫ ω, ‖backwardState L (fun k => J k ω) terminal j - p j‖ ^ 2 ∂μ) ≤
      (3 * V + 4 * B ^ 2) * Real.exp (2 * C + 3 * C ^ 2 + 1) / (L.val : ℝ) := by
  let K (i : Fin L) (ω : Ω) : (Z →L[ℝ] Z) := J i.rev ω
  let q (i : Fin (L.val + 1)) := p i.rev
  have hK (i : Fin L) : Measurable (K i) := hJ i.rev
  have hIndK : iIndepFun K μ := hInd.precomp Fin.rev_injective
  have hInit : q 0 = terminal := by simpa [q] using hTerminal
  have hblock : Measurable (Function.uncurry (fun (z : Z) (A : (Z →L[ℝ] Z)) => A.adjoint z)) := by
    apply Continuous.measurable
    exact (ContinuousLinearMap.adjoint.continuous.comp continuous_snd).clm_apply continuous_fst
  let A (ω : Ω) (i : Fin L) : (Z →L[ℝ] Z) := K i ω
  let z (ω : Ω) := forwardState L (fun (u : Z) (T : (Z →L[ℝ] Z)) => T.adjoint u) (A ω) terminal
  have hRev (i : Fin (L.val + 1)) (ω : Ω) :
      z ω i = backwardState L (fun k => J k ω) terminal i.rev :=
    (backwardState_rev_eq_forwardState L (fun k => J k ω) terminal i).symm
  -- Clip operators above C to zero, making the norm bound global on
  -- the label space while preserving every actual realized label.
  let T (D : (Z →L[ℝ] Z)) := if ‖D‖ ≤ C then D else 0
  have hT : Measurable T := measurable_id.piecewise
    (measurableSet_le measurable_norm measurable_const) measurable_const
  let U (i : Fin L) (ω : Ω) := T (K i ω)
  have hU (i : Fin L) : U i = K i := by
    funext ω
    exact if_pos (hOp i.rev ω)
  have hFn : Measurable (Function.uncurry (fun (u : Z) (D : (Z →L[ℝ] Z)) => (T D).adjoint u)) := by
    let unclip : Z × (Z →L[ℝ] Z) → Z × (Z →L[ℝ] Z) := fun v => (v.1, T v.2)
    have huclip : Measurable unclip := measurable_fst.prodMk (hT.comp measurable_snd)
    have hhclip : Measurable ((Function.uncurry (fun (z : Z) (D : (Z →L[ℝ] Z)) => D.adjoint z)) ∘ unclip) :=
      hblock.comp huclip
    simpa only [unclip, Function.comp_apply, Function.uncurry_apply_pair] using hhclip
  have hLip (D : (Z →L[ℝ] Z)) (x y : Z) : ‖(T D).adjoint x - (T D).adjoint y‖ ≤ C * ‖x - y‖ := by
    rw [← map_sub]
    have hBound : ‖T D‖ ≤ C := by
      dsimp only [T]
      split
      · assumption
      · simpa using hC
    exact ((T D).adjoint.le_opNorm (x - y)).trans (by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_right hBound (norm_nonneg _))
  have hSame (ω : Ω) :
      forwardState L (fun (u : Z) (D : (Z →L[ℝ] Z)) => (T D).adjoint u) (A ω) terminal = z ω := by
    funext i
    induction i using Fin.induction with
    | zero => simp [z]
    | succ i hi =>
      rw [forwardState_succ]
      change _ = forwardState L _ (A ω) terminal i.succ
      rw [forwardState_succ, hi]
      have hsame : T (A ω i) = A ω i := congrFun (hU i) ω
      rw [hsame]
  have hzEq (i : Fin (L.val + 1)) (ω : Ω) :
      forwardState L (fun (u : Z) (D : (Z →L[ℝ] Z)) => (T D).adjoint u) (A ω) terminal i =
        backwardState L (fun k => J k ω) terminal i.rev := by
    rw [hSame, hRev]
  have hCell (i : Fin L) (ω : Ω) :
      (T (K i ω)).adjoint (q i.castSucc) = (J i.rev ω).adjoint (p i.rev.succ) := by
    rw [show T (K i ω) = K i ω from congrFun (hU i) ω]
    simp only [K, q, Fin.rev_castSucc]
  have out := auxiliaryForward_secondMoment_le_of_localBounds L hFn hK hIndK 0 terminal q hInit
    hC hB hV hLip
    (fun i => by simpa only [hzEq, A, q] using hE i.rev)
    (fun i => by simpa only [hzEq, A, q] using hEsq i.rev)
    (fun i => by simpa only [hCell] using hX i.rev)
    (fun i => by simpa only [hCell] using hJsq i.rev)
    (fun i => by simpa only [hCell] using hNoise i.rev)
    (fun i => by
      simp only [hCell]
      simpa only [q, Fin.rev_succ, Fin.rev_castSucc] using hDefect i.rev)
    j.rev
  simpa only [hzEq, A, q, Fin.rev_rev] using out

end CompositionalNetwork
