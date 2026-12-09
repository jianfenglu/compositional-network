import CompositionalNetwork.CLT.PointwiseResponse
import CompositionalNetwork.ContinuumMoment

namespace CompositionalNetwork.CLT
open Set MeasureTheory

variable {T : ℝ} {A E Z P Q : Type*} [TopologicalSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  {m : CoupledResponseCoefficients T Z P Q}

set_option maxHeartbeats 450000 in
omit [CompleteSpace Z] [CompleteSpace P] [CompleteSpace Q] in
theorem PointwiseParameterCoefficients.profile_label_differenceBound
    (l : PointwiseParameterCoefficients A E m) (hT : 0 ≤ T)
    (g : ResponsePath T (ResponseStates Z P)) (x y : A)
    (BM DM DF R : ℝ) (hBM : 0 ≤ BM) (hDM : 0 ≤ DM) (hDF : 0 ≤ DF) (hR : 0 ≤ R)
    (hM : ∀ t, ‖l.mt x t‖ ≤ BM)
    (hMd : ∀ t, ‖l.mt x t-l.mt y t‖ ≤ DM)
    (hF : ∀ t, ‖l.f t (g t) x-l.f t (g t) y‖ ≤ DF)
    (hQ : ∀ t, ‖l.profile hT g t y‖ ≤ R) :
    ∀ t, ‖l.profile hT g t x-l.profile hT g t y‖ ≤
      (DM*R+DF)*(Real.exp ((BM+1)*T)-1) := by
  let c := continuumTimeClamp hT
  let q (a : A) (u : ℝ) := l.profile hT g (c u) a
  let qd (a : A) (u : ℝ) :=
    l.mt a (c u) (q a u) + l.f (c u) (g (c u)) a
  let v (u : ℝ) := q x u - q y u
  let vd (u : ℝ) := qd x u - qd y u
  let C := BM+1
  let e := DM*R+DF
  have hC : 0 < C := by dsimp [C]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hh (a : A) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (q a) (qd a u) (Icc 0 T) u := by
    have hd := l.profile_hasDerivWithinAt hT g a (c u)
    have hu' : (c u : ℝ) = u := coe_continuumTimeClamp hT hu
    rw [hu'] at hd
    exact hd
  have hWithin (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt v (vd u) (Icc 0 T) u := (hh x u hu).sub (hh y u hu)
  have hCont : ContinuousOn v (Icc (0 : ℝ) T) :=
    fun u hu => (hWithin u hu).continuousWithinAt
  have hRight (u : ℝ) (hu : u ∈ Ico (0 : ℝ) T) :
      HasDerivWithinAt v (vd u) (Ici u) u :=
    (hWithin u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have hv0 : v 0 = 0 := by
    have hcz : c 0 = (⟨0,le_rfl,hT⟩ : Icc (0 : ℝ) T) :=
      Subtype.ext (coe_continuumTimeClamp hT ⟨le_rfl,hT⟩)
    dsimp [v,q]
    rw [hcz]
    change l.profile hT g ⟨0,le_rfl,hT⟩ x -
      l.profile hT g ⟨0,le_rfl,hT⟩ y = 0
    rw [l.profile_zero]
    simp
  have hBound (u : ℝ) (_ : u ∈ Ico (0 : ℝ) T) :
      ‖vd u‖ ≤ C*‖v u‖+C*e := by
    let Mx := l.mt x (c u)
    let My := l.mt y (c u)
    let Fx := l.f (c u) (g (c u)) x
    let Fy := l.f (c u) (g (c u)) y
    have hsplit : vd u = Mx (v u) + (Mx-My) (q y u) + (Fx-Fy) := by
      simp only [vd,qd,Mx,My,Fx,Fy,v,map_sub,ContinuousLinearMap.sub_apply]
      abel
    rw [hsplit]
    calc
      _ ≤ (‖Mx (v u)‖+‖(Mx-My) (q y u)‖)+‖Fx-Fy‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ BM*‖v u‖+DM*R+DF := by
        refine add_le_add (add_le_add ((Mx.le_opNorm _).trans ?_) (((Mx-My).le_opNorm _).trans ?_))
          (hF (c u))
        · exact mul_le_mul_of_nonneg_right (hM (c u)) (norm_nonneg _)
        · exact mul_le_mul (hMd (c u)) (hQ (c u)) (norm_nonneg _) hDM
      _ ≤ _ := by dsimp [C,e]; nlinarith only [norm_nonneg (v u), mul_nonneg hBM he]
  intro t
  have HG := norm_le_gronwallBound_of_norm_deriv_right_le hCont hRight
    (show ‖v 0‖ ≤ 0 from by rw [hv0,norm_zero]) hBound t t.property
  rw [gronwallBound_of_K_ne_0 hC.ne'] at HG
  rw [mul_comm C e, mul_div_cancel_right₀ e hC.ne'] at HG
  simp only [zero_mul, zero_add, sub_zero] at HG
  have Hexp : Real.exp (C*(t : ℝ)) ≤ Real.exp (C*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hC.le)
  have hCL : c (t : ℝ) = t := Subtype.ext (coe_continuumTimeClamp hT t.property)
  have H := HG.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right Hexp 1) he)
  simpa only [v,q,hCL,C,e] using H

end CompositionalNetwork.CLT
