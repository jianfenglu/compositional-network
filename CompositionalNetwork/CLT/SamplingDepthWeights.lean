import CompositionalNetwork.CLT.ClippedMesh

/-! Exact squared depth weight budget (181). -/
namespace CompositionalNetwork
open Set Finset

theorem monotone_forcingWeight (L : ℕ+) (i : Fin L) : Monotone (forcingWeight L i) := by
  intro s r h
  unfold forcingWeight
  exact max_le_max_left _ (min_le_min_left _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_right h _) (Nat.cast_nonneg _)))

private theorem sum_adjacent_difference (c : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (c (i+1)-c i)) = c n-c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The weights add up to the normalized sampled depth even at grid ties. -/
theorem sum_forcingWeight_eq_depth_mul (L : ℕ+) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (∑ i : Fin L, forcingWeight L i s) = (L.val : ℝ)*s := by
  let c (i : ℕ) := min s ((i:ℝ)/(L.val:ℝ))
  have hL : 0 < (L.val : ℝ) := Nat.cast_pos.mpr L.pos
  have h₀ : c 0 = 0 := by simp [c, min_eq_right hs.1]
  have hN : c L.val = s := by simp [c, hL.ne', min_eq_left hs.2]
  have he : (L.val:ℝ)⁻¹*(∑ i : Fin L, forcingWeight L i s) = s := by
    rw [Finset.mul_sum]
    simp_rw [forcingWeight_mul_mesh_eq_clipped_length]
    change (∑ i : Fin L, (c (i.val+1)-c i.val)) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => c (i+1)-c i), sum_adjacent_difference, hN, h₀, sub_zero]
  have H := congrArg ((L.val:ℝ)*·) he
  simpa only [←mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] using H

/-- Exact squared coefficient budget for depth increments of (39).
The right side is linear, not quadratic, in the depth difference. -/
theorem sum_sq_forcingWeight_sub_le (L : ℕ+) {s r : ℝ} (hs : s ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) :
    (∑ i : Fin L, (forcingWeight L i s-forcingWeight L i r)^2) ≤ (L.val:ℝ)*|s-r| := by
  have hOrd (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (huv : u ≤ v) :
      (∑ i : Fin L, (forcingWeight L i v-forcingWeight L i u)^2) ≤ (L.val:ℝ)*(v-u) := by
    calc
      _ ≤ ∑ i : Fin L, (forcingWeight L i v-forcingWeight L i u) :=
        Finset.sum_le_sum fun i _ => by
          let d := forcingWeight L i v-forcingWeight L i u
          have hd : 0 ≤ d := sub_nonneg.mpr (monotone_forcingWeight L i huv)
          have hd' : d ≤ 1 := (sub_le_self _ (forcingWeight_nonneg L i u)).trans (forcingWeight_le_one _ _ _)
          change d^2 ≤ d
          nlinarith only [mul_nonneg hd (sub_nonneg.mpr hd')]
      _ = _ := by rw [Finset.sum_sub_distrib, sum_forcingWeight_eq_depth_mul L hv,
        sum_forcingWeight_eq_depth_mul L hu]; ring
  rcases le_total r s with hrs | hsr
  · rw [abs_of_nonneg (sub_nonneg.mpr hrs)]
    exact hOrd r s hr hs hrs
  · rw [abs_of_nonpos (sub_nonpos.mpr hsr), neg_sub]
    apply le_trans ?_ (hOrd s r hs hr hsr)
    apply Finset.sum_le_sum
    intro i _
    exact le_of_eq (by ring)

end CompositionalNetwork
