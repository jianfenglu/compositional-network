import CompositionalNetwork.CLT.GenericResponseParameterDepth
import CompositionalNetwork.CLT.SamePathResponseReadout
import CompositionalNetwork.CLT.InitialDepthWindowDisintegration

/-! The literal physical response's label geometry (251), followed by the
own-marginal C/D readout geometry (254)/(257e). -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal NNReal Interval

theorem norm_clmAction_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →L[ℝ] F) (g h : E) :
    ‖A g-B h‖ ≤ ‖A‖*‖g-h‖+‖A-B‖*‖h‖ := by
  have he : A g-B h = A (g-h)+(A-B) h := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) ((A-B).le_opNorm _))


variable {T : ℝ} {Z P Q Θ : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [CompleteSpace Θ]
variable {m : CoupledResponseCoefficients T Z P Q}
  (hT : 0 ≤ T) (l : PointwiseParameterCoefficients (ResponseDepth × Θ) Θ m)

/-- Canonical parameter solution has separate depth and label slopes, as in
(251), once the physical A–F geometry has been supplied. -/
theorem PointwiseParameterCoefficients.profile_label_depthLipschitz
    (g0 : ResponsePath T (ResponseStates Z P))
    (BM DM BF DF : ℝ≥0)
    (F : Icc (0 : ℝ) T → ResponseDepth × Θ →
      (Z × P) →L[ℝ] Θ)
    (hM : ∀ t q, ‖l.mt q t‖ ≤ (BM : ℝ))
    (hML : ∀ t, LipschitzWith DM (fun q => l.mt q t))
    (hF : ∀ t q, ‖F t q‖ ≤ (BF : ℝ)) (hFL : ∀ t, LipschitzWith DF (F t))
    (hFe : ∀ t (q : ResponseDepth × Θ) (v : ResponseStates (Z) (P)),
      l.f t v q = F t q (v.1 q.1, v.2 q.1))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hG : ∀ t s, ‖(g0 t).1 s‖ ≤ R)
    (hH : ∀ t s, ‖(g0 t).2 s‖ ≤ R)
    (hQ : ∀ t q, ‖l.profile hT g0 t q‖ ≤ R)
    (hGd : ∀ t (r s : ResponseDepth), ‖(g0 t).1 s-(g0 t).1 r‖ ≤
      S*|(s : ℝ)-(r : ℝ)|)
    (hHd : ∀ t (r s : ResponseDepth), ‖(g0 t).2 s-(g0 t).2 r‖ ≤
      S*|(s : ℝ)-(r : ℝ)|) :
    let E := Real.exp (((BM : ℝ)+1)*T)-1
    ∀ t (r s : ResponseDepth) (a b : Θ),
      ‖l.profile hT g0 t (s,b)-l.profile hT g0 t (r,a)‖ ≤
        E*((BF : ℝ)*S+((DM : ℝ)+(DF : ℝ))*R)*|(s : ℝ)-(r : ℝ)| +
        E*((DM : ℝ)+(DF : ℝ))*R*dist a b := by
  let g (t : Icc (0 : ℝ) T) (s : ResponseDepth) := ((g0 t).1 s, (g0 t).2 s)
  dsimp only
  intro t r s a b
  let D := |(s : ℝ)-(r : ℝ)|
  let d := dist a b
  have hD : 0 ≤ D := abs_nonneg _
  have hd : 0 ≤ d := dist_nonneg
  have hx : dist (s,b) (r,a) ≤ D+d := by
    change max (dist s r) (dist b a) ≤ D+d
    have hs : dist s r = D := Real.dist_eq (s : ℝ) (r : ℝ)
    rw [hs, dist_comm b a]
    exact max_le (le_add_of_nonneg_right hd) (le_add_of_nonneg_left hD)
  have hMd (u : Icc (0 : ℝ) T) :
      ‖l.mt (s,b) u-l.mt (r,a) u‖ ≤ (DM : ℝ)*(D+d) := by
    have hL := (hML u).dist_le_mul (s,b) (r,a)
    rw [dist_eq_norm (l.mt (s,b) u) (l.mt (r,a) u)] at hL
    exact hL.trans (mul_le_mul_of_nonneg_left hx DM.coe_nonneg)
  have hFd (u : Icc (0 : ℝ) T) :
      ‖l.f u (g0 u) (s,b)-l.f u (g0 u) (r,a)‖ ≤
        (BF : ℝ)*(S*D)+(DF : ℝ)*(D+d)*R := by
    rw [hFe,hFe]
    refine (norm_clmAction_sub_le _ _ _ _).trans (add_le_add ?_ ?_)
    · have h : ‖g u s-g u r‖ ≤ S*D := max_le (hGd u r s) (hHd u r s)
      exact mul_le_mul (hF u (s,b)) h (norm_nonneg _) BF.coe_nonneg
    · have hL := (hFL u).dist_le_mul (s,b) (r,a)
      rw [dist_eq_norm (F u (s,b)) (F u (r,a))] at hL
      have h : ‖g u r‖ ≤ R := max_le (hG u r) (hH u r)
      exact mul_le_mul (hL.trans (mul_le_mul_of_nonneg_left hx DF.coe_nonneg)) h
        (norm_nonneg _) (by positivity)
  have H := l.profile_label_differenceBound hT g0 (s,b) (r,a) (BM : ℝ)
    ((DM : ℝ)*(D+d)) ((BF : ℝ)*(S*D)+(DF : ℝ)*(D+d)*R) R BM.coe_nonneg
    (by positivity) (by positivity) hR (fun u => hM u (s,b)) hMd hFd (fun u => hQ u (r,a)) t
  refine H.trans_eq ?_
  dsimp [D,d]
  ring

end CompositionalNetwork.CLT
