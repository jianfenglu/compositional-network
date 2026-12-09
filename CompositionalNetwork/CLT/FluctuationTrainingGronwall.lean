import CompositionalNetwork.DepthFlow
import Mathlib.Analysis.ODE.Gronwall

/-! Training-time control for the pathwise layer-maximum fluctuation. -/
namespace CompositionalNetwork
open Set

/-- A uniform envelope for the exact integrated ODE. No time regularity
of the right hand side apart from its appearance as the derivative is used. -/
theorem fluctuationTraining_bound_of_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (f f' : ℝ → E)
    (h0 : f 0 = 0) (hD : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hRate : ∀ t ∈ Icc (0:ℝ) T, ‖f' t‖ ≤ A*(‖f t‖+B)) :
    ∀ t ∈ Icc (0:ℝ) T, ‖f t‖ ≤ B*Real.exp ((A+1)*T) := by
  let K := A+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : ∀ t ∈ Ico (0:ℝ) T, ‖f' t‖ ≤ K*‖f t‖+K*B := by
    intro t ht
    have hr := hRate t (Ico_subset_Icc_self ht)
    apply hr.trans
    dsimp only [K]
    nlinarith only [norm_nonneg (f t),hB]
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (HasDerivWithinAt.continuousOn hD)
    (fun u hu => depth_hasDerivWithinAt_Ici hu (hD u (Ico_subset_Icc_self hu)))
    (show ‖f 0‖≤0 by rw [h0,norm_zero]) hR t ht
  rw [gronwallBound_of_K_ne_0 hK.ne'] at h
  dsimp only at h
  have hh : ‖f t‖ ≤ B*(Real.exp (K*t)-1) := by
    simpa [mul_comm K B,hK.ne'] using h
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ zero_le_one).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le))) hB)

end CompositionalNetwork
