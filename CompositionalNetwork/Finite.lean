module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.PNat.Defs

/-!
# Finite residual network at fixed parameters

Section 2.1 of the pinned manuscript. For training time `t`, use the parameter
vector `θ i = θᵢ(t)`. Layers have type `Fin L`, while states include both
endpoints and have type `Fin (L.val + 1)`. The state can be any real Hilbert
space for the adjoint and any real normed space for the forward recursion.
-/

@[expose] public section

namespace CompositionalNetwork

variable {Z Θ : Type*} [NormedAddCommGroup Z]

section Forward

variable [NormedSpace ℝ Z] (L : ℕ+) (φ : Z → Θ → Z) (θ : Fin L → Θ)

/-- Forward states in (1), with `z₀ = V x` for the network on input `x`. -/
noncomputable def forwardState (z₀ : Z) : Fin (L.val + 1) → Z :=
  Fin.induction (motive := fun _ => Z) z₀
    (fun i z => z + (L.val : ℝ)⁻¹ • φ z (θ i))

@[simp] theorem forwardState_zero (z₀ : Z) : forwardState L φ θ z₀ 0 = z₀ := rfl

/-- One layer of (1). The same `i` selects the incoming state and parameter. -/
theorem forwardState_succ (z₀ : Z) (i : Fin L) :
    forwardState L φ θ z₀ i.succ = forwardState L φ θ z₀ i.castSucc +
      (L.val : ℝ)⁻¹ • φ (forwardState L φ θ z₀ i.castSucc) (θ i) := rfl

/-- Terminal output of (1). -/
noncomputable def networkOutput (z₀ : Z) : Z :=
  forwardState L φ θ z₀ (Fin.last L)

end Forward

/-- Contribution of one data pair to the squared loss (2), including its factor ½. -/
noncomputable def sampleLoss (output y : Z) : ℝ := ‖output - y‖ ^ 2 / 2

section Adjoint

variable [InnerProductSpace ℝ Z] [CompleteSpace Z] (L : ℕ+)

/-- Backward recursion of (3), allowing the arbitrary Jacobians and terminal
value needed in Appendix B.2. -/
noncomputable def backwardState (J : Fin L → Z →L[ℝ] Z) (terminal : Z) :
    Fin (L.val + 1) → Z :=
  Fin.reverseInduction (motive := fun _ => Z) terminal fun i p =>
    (ContinuousLinearMap.adjoint
      (ContinuousLinearMap.id ℝ Z + (L.val : ℝ)⁻¹ • J i)) p

@[simp] theorem backwardState_last (J : Fin L → Z →L[ℝ] Z) (terminal : Z) :
    backwardState L J terminal (Fin.last L) = terminal := by
  simp only [backwardState, Fin.reverseInduction_last]

theorem backwardState_castSucc (J : Fin L → Z →L[ℝ] Z) (terminal : Z) (i : Fin L) :
    backwardState L J terminal i.castSucc =
      (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ Z + (L.val : ℝ)⁻¹ • J i))
        (backwardState L J terminal i.succ) := by
  simp only [backwardState, Fin.reverseInduction_castSucc]

/-- Adjoint for one data pair in (3). The derivative is in the state variable
at the incoming state, with that layer's parameter held fixed. Statewise
differentiability ensures the Fréchet derivative exists at every such state. -/
noncomputable def networkAdjoint (φ : Z → Θ → Z)
    (_hdiff : ∀ a, Differentiable ℝ (fun z => φ z a)) (θ : Fin L → Θ) (z₀ y : Z) :
    Fin (L.val + 1) → Z :=
  backwardState L (fun i =>
    fderiv ℝ (fun z => φ z (θ i)) (forwardState L φ θ z₀ i.castSucc))
    (networkOutput L φ θ z₀ - y)

@[simp] theorem networkAdjoint_last (φ : Z → Θ → Z)
    (hdiff : ∀ a, Differentiable ℝ (fun z => φ z a)) (θ : Fin L → Θ) (z₀ y : Z) :
    networkAdjoint L φ hdiff θ z₀ y (Fin.last L) = networkOutput L φ θ z₀ - y :=
  backwardState_last _ _ _

/-- The incoming adjoint uses the outgoing adjoint of the same layer. -/
theorem networkAdjoint_castSucc (φ : Z → Θ → Z)
    (hdiff : ∀ a, Differentiable ℝ (fun z => φ z a)) (θ : Fin L → Θ) (z₀ y : Z) (i : Fin L) :
    networkAdjoint L φ hdiff θ z₀ y i.castSucc =
      (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ Z +
        (L.val : ℝ)⁻¹ • fderiv ℝ (fun z => φ z (θ i)) (forwardState L φ θ z₀ i.castSucc)))
        (networkAdjoint L φ hdiff θ z₀ y i.succ) :=
  backwardState_castSucc _ _ _ _

end Adjoint

end CompositionalNetwork
