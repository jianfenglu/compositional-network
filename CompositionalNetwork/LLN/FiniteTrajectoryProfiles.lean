module

public import CompositionalNetwork.LLN.ParameterCouplingVelocity
public import CompositionalNetwork.FiniteLoss
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Joint data/initialization continuity of the exact finite profiles
A fixed-time finite or auxiliary layer parameter vector can itself
depend continuously on the initial random label. The corresponding
network state and staggered adjoint inherit this joint dependence.
-/

@[expose] public section

open scoped NNReal

namespace CompositionalNetwork

variable {D Z Θ : Type*} [TopologicalSpace D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

omit [CompleteSpace Z] in
/-- Joint continuity of the finite state through an arbitrary
continuous observation of all layer parameters and its input state. -/
theorem continuous_forwardState_composed
    (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (h : ContinuumResidualRegularity φ K)
    {θ : D → Fin L → Θ} {x : D → Z} (hθ : Continuous θ) (hx : Continuous x)
    (i : Fin (L.val + 1)) :
    Continuous (fun d => forwardState L φ (θ d) (x d) i) := by
  induction i using Fin.induction with
  | zero => simpa only [forwardState_zero] using hx
  | succ j ih =>
    exact ih.add (continuous_const.smul (h.smooth.continuous.comp
      (ih.prodMk ((continuous_apply j).comp hθ))))

omit [CompleteSpace Z] in
/-- Joint continuity of the actual state Jacobian, as an operator,
from joint C² regularity of the residual block. -/
theorem continuous_continuumStatePartial
    {φ : Z → Θ → Z} (h : ContDiff ℝ 2 (Function.uncurry φ)) :
    Continuous (Function.uncurry (continuumStatePartial φ)) := by
  have hSw : ContDiff ℝ 2 (Function.uncurry (fun (za : Z × Θ) (z : Z) => φ z za.2)) :=
    h.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact (hSw.fderiv (n := 0) (g := Prod.fst) contDiff_fst (by decide)).continuous

/-- Same-label dependence of the exact finite adjoint, including its
true random terminal residual and its incoming-state Jacobian. -/
theorem continuous_networkAdjoint_composed
    (L : ℕ+) {φ : Z → Θ → Z} {K : ℝ≥0} (h : ContinuumResidualRegularity φ K)
    (hd : ∀ a, Differentiable ℝ (fun z => φ z a))
    {θ : D → Fin L → Θ} {x y : D → Z} (hθ : Continuous θ) (hx : Continuous x) (hy : Continuous y)
    (i : Fin (L.val + 1)) :
    Continuous (fun d => networkAdjoint L φ hd (θ d) (x d) (y d) i) := by
  have hz (j : Fin (L.val + 1)) :
      Continuous (fun d => forwardState L φ (θ d) (x d) j) :=
    continuous_forwardState_composed L h hθ hx j
  induction i using Fin.reverseInduction with
  | last =>
    simpa only [networkAdjoint_last, networkOutput] using (hz (Fin.last L)).sub hy
  | cast j ih =>
    simp only [networkAdjoint_castSucc]
    have hJ : Continuous (fun d => continuumStatePartial φ (forwardState L φ (θ d) (x d) j.castSucc)
        (θ d j)) :=
      (continuous_continuumStatePartial h.smooth).comp
        ((hz j.castSucc).prodMk ((continuous_apply j).comp hθ))
    exact (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Z) (F := Z)).continuous).comp
      (continuous_const.add (continuous_const.smul hJ))).clm_apply ih

end CompositionalNetwork
