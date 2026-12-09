import CompositionalNetwork.CLT.NativeTrainingGridComparison
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Exact (279) arithmetic for subtracting the pointwise canonical
parameter-response derivative from the original finite trained one. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory

variable {G H Θ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- The outgoing adjoint displacement is explicit, and is not included in
the parameter error as if it were another probability moment. -/
theorem nativeParameterError_hasDerivWithinAt
    (T t : ℝ) (q qhat : ℝ → Θ)
    (A : Θ →L[ℝ] Θ) (F : G × H →L[ℝ] Θ)
    (g ghat : G) (h hhatOut hhatIn : H) (R : Θ)
    (hQ : HasDerivWithinAt q (A (q t)+F (g,h)+R) (Icc 0 T) t)
    (hQh : HasDerivWithinAt qhat (A (qhat t)+F (ghat,hhatIn)) (Icc 0 T) t) :
    HasDerivWithinAt (fun u => q u-qhat u)
      (A (q t-qhat t)+F (g-ghat,h-hhatOut)+F (0,hhatOut-hhatIn)+R) (Icc 0 T) t := by
  have hh := hQ.sub hQh
  have hF : (g-ghat,h-hhatOut)+(0,hhatOut-hhatIn) = (g,h)-(ghat,hhatIn) := by
    apply Prod.ext
    · simp
    · simp
  have hR : A (q t-qhat t)+F (g-ghat,h-hhatOut)+F (0,hhatOut-hhatIn)+R =
      (A (q t)+F (g,h)+R)-(A (qhat t)+F (ghat,hhatIn)) := by
    rw [add_assoc (A (q t-qhat t)), ← map_add, hF, map_sub, map_sub]
    abel
  exact hR.symm ▸ hh

end CompositionalNetwork.CLT
