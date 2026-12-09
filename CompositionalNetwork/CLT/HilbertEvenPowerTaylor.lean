import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A deterministic Hilbert norm even-power Taylor estimate. -/
namespace CompositionalNetwork
open Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The linear term is the only contribution of first order in the
increment; all remaining terms are quadratic in its norm. This will
be used against an independent centered fresh increment. -/
theorem hilbert_norm_evenPower_add_taylor_le (k : ℕ) (a x : H) :
    (‖a+x‖^2)^(k+2) ≤ (‖a‖^2)^(k+2) +
      ((k:ℝ)+2)*((‖a‖^2)^(k+1))*(2*⟪a,x⟫_ℝ) +
      (4*((k:ℝ)+2)*((k:ℝ)+1)+2*((k:ℝ)+2))*‖x‖^2 *
        ((‖a‖+‖x‖)^2)^(k+1) := by
  let A : ℝ := ‖a‖^2
  let B : ℝ := ‖x‖^2
  let c : ℝ := ⟪a,x⟫_ℝ
  let N : ℝ := ‖a‖+‖x‖
  let q (t : ℝ) := A+2*c*t+B*t^2
  let q' (t : ℝ) := 2*c+2*B*t
  let f (t : ℝ) := (q t)^(k+2)
  let f' (t : ℝ) := ((k:ℝ)+2)*(q t)^(k+1)*(q' t)
  let f'' (t : ℝ) := ((k:ℝ)+2)*((k:ℝ)+1)*(q t)^k*(q' t)^2 + ((k:ℝ)+2)*(q t)^(k+1)*(2*B)
  let R : ℝ := (4*((k:ℝ)+2)*((k:ℝ)+1)+2*((k:ℝ)+2))*B*(N^2)^(k+1)
  have hq (t : ℝ) : q t = ‖a+t•x‖^2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [q,A,B,c]
    ring
  have hq' (t : ℝ) : q' t = 2*⟪a+t•x,x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [q',c,B]
    ring
  have hd (t : ℝ) : HasDerivAt q (q' t) t := by
    have H := ((hasDerivAt_const t A).add ((hasDerivAt_id t).const_mul (2*c))).add
      (((hasDerivAt_id t).pow 2).const_mul B)
    convert H using 1
    norm_num [q']; ring
  have hdd (t : ℝ) : HasDerivAt q' (2*B) t := by
    convert ((hasDerivAt_const t (2*c)).add ((hasDerivAt_id t).const_mul (2*B))) using 1
    ring
  have hf (t : ℝ) : HasDerivAt f (f' t) t := by
    convert (hd t).pow (k+2) using 1
    · have hk : k+2-1=k+1 := by omega
      simp only [f', hk, Nat.cast_add, Nat.cast_ofNat]
  have hff (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have H := ((((hd t).pow (k+1)).const_mul ((k:ℝ)+2)).mul (hdd t))
    convert H using 1
    · simp only [f'', Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
      ring
  have hN (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖a+t•x‖ ≤ N := by
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  have hQ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |q t| ≤ N^2 := by
    rw [hq, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hN t ht) 2
  have hQ' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |q' t| ≤ 2*N*‖x‖ := by
    rw [hq',abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    have H := (abs_real_inner_le_norm (a+t•x) x).trans
      (mul_le_mul_of_nonneg_right (hN t ht) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by ring)
  have hR (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖f'' t‖ ≤ R := by
    dsimp only [f'',R]
    rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_pow,
      abs_of_nonneg (show 0 ≤ (k:ℝ)+2 by positivity), abs_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity),
      abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num), abs_of_nonneg (show 0 ≤ B by dsimp [B]; positivity)]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hQ t ht) k
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hQ t ht) (k+1)
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) (hQ' t ht) 2
    let R₁ := ((k:ℝ)+2)*((k:ℝ)+1)*(N^2)^k*(2*N*‖x‖)^2
    let R₂ := ((k:ℝ)+2)*(N^2)^(k+1)*(2*B)
    calc
      _ ≤ R₁ + R₂ := by
        dsimp only [R₁,R₂]
        gcongr
      _ = _ := by
        dsimp [R₁,R₂,B]
        rw [pow_succ (N^2) k]
        ring
  have hR₀ : 0 ≤ R := (norm_nonneg (f'' 0)).trans (hR 0 ⟨le_rfl,zero_le_one⟩)
  have hDiff' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖f' t-f' 0‖ ≤ R := by
    apply (norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := f'') (fun u _ => (hff u).hasDerivWithinAt)
      (fun u hu => hR u (Ico_subset_Icc_self hu)) t ht).trans
    rw [sub_zero]
    exact mul_le_of_le_one_right hR₀ ht.2
  let g (t : ℝ) := f t - f' 0*t
  have hg (t : ℝ) : HasDerivAt g (f' t - f' 0) t := by
    convert (hf t).sub ((hasDerivAt_id t).const_mul (f' 0)) using 1
    ring
  have hDiff : ‖g 1 - g 0‖ ≤ R := by
    simpa only [sub_zero,mul_one] using
      norm_image_sub_le_of_norm_deriv_le_segment'
        (f' := fun u => f' u - f' 0) (fun u _ => (hg u).hasDerivWithinAt)
        (fun u hu => hDiff' u (Ico_subset_Icc_self hu)) 1 ⟨zero_le_one,le_rfl⟩
  have he₀ : q 0 = A := by simp [q]
  have he₁ : q 1 = ‖a+x‖^2 := by simp [hq]
  have hq0 : q' 0 = 2*c := by simp [q']
  have H := (le_abs_self (g 1-g 0)).trans (by simpa only [Real.norm_eq_abs] using hDiff)
  dsimp only [g,f,f'] at H
  rw [he₀,he₁,hq0,mul_one,mul_zero,sub_zero] at H
  change _ ≤ _ + _ + R
  linarith

end CompositionalNetwork
