module

public import CompositionalNetwork.CLT.RectangularAdjointAction
public import CompositionalNetwork.CLT.NonlinearTaylorRemainder

/-! Exact product decomposition for the physical adjoint and parameter
equations, with no cubic product of random fluctuations. -/

public section
namespace CompositionalNetwork.CLT

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Group the mixed product with the *first-order* Jacobian difference.
This is the decomposition that avoids any sixth-moment hypothesis. -/
theorem transposeTaylorRemainder_eq (J J' D : E →L[ℝ] F) (p p' h : F) (δ : ℝ) :
    J'.adjoint (p' + δ • h) - J.adjoint p - δ • (J.adjoint h + D.adjoint p) =
      (J' - J - δ • D).adjoint p + (J' - J).adjoint (δ • h) + J'.adjoint (p' - p) := by
  simp only [map_add, map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_add, smul_sub]
  abel

private theorem norm_adjoint_apply_le (J : E →L[ℝ] F) (p : F) :
    ‖J.adjoint p‖ ≤ ‖J‖ * ‖p‖ := by
  simpa only [ContinuousLinearMap.adjoint.norm_map] using ContinuousLinearMap.le_opNorm J.adjoint p

/-- A deterministic no-sixth-moment bound shared by (269) and (277).
The three terms respectively pay for the second-order Taylor remainder
times the bounded adjoint, the first-order change times the fluctuation,
and the true strict-suffix adjoint index shift. -/
theorem norm_transposeTaylorRemainder_le
    (J J' D : E →L[ℝ] F) (p p' h : F) {δ W M B u K S : ℝ}
    (hδ : 0 ≤ δ) (hW : 0 ≤ W) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hP : ‖p‖ ≤ M) (hPstep : ‖p' - p‖ ≤ S * δ ^ 2)
    (hJ : ‖J'‖ ≤ K) (hJfirst : ‖J' - J‖ ≤ B * δ * u)
    (hJsecond : ‖J' - J - δ • D‖ ≤ W * δ ^ 2 * u ^ 2) :
    ‖J'.adjoint (p' + δ • h) - J.adjoint p - δ • (J.adjoint h + D.adjoint p)‖
      ≤ δ ^ 2 * (W * M * u ^ 2 + B * ((u ^ 2 + ‖h‖ ^ 2) / 2) + K * S) := by
  rw [transposeTaylorRemainder_eq]
  have h₁ : ‖(J' - J - δ • D).adjoint p‖ ≤ W * δ ^ 2 * u ^ 2 * M :=
    (norm_adjoint_apply_le _ _).trans (mul_le_mul hJsecond hP (norm_nonneg _) (by positivity))
  have h₂ : ‖(J' - J).adjoint (δ • h)‖ ≤ B * δ ^ 2 * (u * ‖h‖) := by
    refine (norm_adjoint_apply_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    calc
      _ ≤ (B * δ * u) * (δ * ‖h‖) := mul_le_mul_of_nonneg_right hJfirst (by positivity)
      _ = _ := by ring
  have h₃ : ‖J'.adjoint (p' - p)‖ ≤ K * (S * δ ^ 2) :=
    (norm_adjoint_apply_le _ _).trans (mul_le_mul hJ hPstep (norm_nonneg _) hK)
  have hy : u * ‖h‖ ≤ (u ^ 2 + ‖h‖ ^ 2) / 2 := by nlinarith [sq_nonneg (u - ‖h‖)]
  calc
    _ ≤ (‖(J' - J - δ • D).adjoint p‖ + ‖(J' - J).adjoint (δ • h)‖) +
      ‖J'.adjoint (p' - p)‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (W * δ ^ 2 * u ^ 2 * M + B * δ ^ 2 * (u * ‖h‖)) + K * (S * δ ^ 2) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ ≤ (W * δ ^ 2 * u ^ 2 * M + B * δ ^ 2 * ((u ^ 2 + ‖h‖ ^ 2) / 2)) + K * (S * δ ^ 2) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (by positivity))) le_rfl
    _ = _ := by ring

end CompositionalNetwork.CLT
