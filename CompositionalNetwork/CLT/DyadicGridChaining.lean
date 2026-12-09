import CompositionalNetwork.CLT.DyadicGridGeometry
import Mathlib.Topology.ContinuousMap.Compact

/-! Uniform path modulus from the nested square-grid edge constraints. -/
namespace CompositionalNetwork

open Filter Set

/-- The normalized two-dimensional parameter rectangle for the fluctuation field. -/
abbrev SamplingSquare := unitInterval × unitInterval

/-- Product grid of exact dyadic points including all boundary points. -/
def samplingGrid (n : ℕ) := Fin ((2:ℕ)^n+1) × Fin ((2:ℕ)^n+1)

/-- Embed an integer pair as a point on the square grid. -/
noncomputable def samplingGridPoint (n : ℕ) (i : samplingGrid n) : SamplingSquare :=
  (dyadicGridPoint n i.1, dyadicGridPoint n i.2)

/-- Round the two parameters towards the lower left of their dyadic cell. -/
noncomputable def samplingRound (n : ℕ) (x : SamplingSquare) : SamplingSquare :=
  samplingGridPoint n (dyadicRoundIndex n x.1, dyadicRoundIndex n x.2)

theorem dist_samplingRound_le_mesh (n : ℕ) (x : SamplingSquare) :
    dist (samplingRound n x) x ≤ ((2:ℝ)^n)⁻¹ := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  all_goals
    rw [dist_comm]
    change |(_ : ℝ) - (dyadicRound n _ : ℝ)| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (dyadicRound_le n _))]
    exact (sub_dyadicRound_lt_mesh n _).le

theorem samplingRound_tendsto (n : ℕ) (x : SamplingSquare) :
    Tendsto (fun k : ℕ => samplingRound (n+k) x) atTop (nhds x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => dist_samplingRound_le_mesh (n+k) x) ?_
  simp only [pow_add, mul_inv_rev]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul
      (tendsto_const_nhds (x := ((2:ℝ)^n)⁻¹))
  simpa only [inv_pow, zero_mul] using h

theorem dist_samplingRound_pair_le_mesh (n : ℕ) (x y : SamplingSquare)
    (h : dist x y ≤ ((2:ℝ)^n)⁻¹) :
    dist (samplingRound n x) (samplingRound n y) ≤ ((2:ℝ)^n)⁻¹ := by
  rw [Prod.dist_eq, max_le_iff] at h ⊢
  exact ⟨dist_dyadicRound_pair_le_mesh n _ _ h.1, dist_dyadicRound_pair_le_mesh n _ _ h.2⟩

theorem dist_samplingRound_succ_le_mesh (n : ℕ) (x : SamplingSquare) :
    dist (samplingRound (n+1) x) (samplingRound n x) ≤ ((2:ℝ)^(n+1))⁻¹ := by
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨dist_dyadicRound_succ_le_mesh n _, dist_dyadicRound_succ_le_mesh n _⟩

theorem samplingRound_eq_next_grid (n : ℕ) (x : SamplingSquare) :
    samplingRound n x = samplingGridPoint (n+1)
      (dyadicGridDouble n (dyadicRoundIndex n x.1), dyadicGridDouble n (dyadicRoundIndex n x.2)) := by
  exact Prod.ext (dyadicGridPoint_double n _).symm (dyadicGridPoint_double n _).symm

variable {H : Type*} [PseudoMetricSpace H]

/-- The deterministic chaining bound. Its hypotheses range over only neighboring
pairs of grid points, at all square-grid levels. -/
theorem dist_le_of_samplingGrid_edges {f : SamplingSquare → H} (hf : Continuous f)
    {A r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (he : ∀ n (i j : samplingGrid n),
      dist (samplingGridPoint n i) (samplingGridPoint n j) ≤ ((2:ℝ)^n)⁻¹ →
      dist (f (samplingGridPoint n i)) (f (samplingGridPoint n j)) ≤ A*r^n)
    (n : ℕ) (x y : SamplingSquare) (hxy : dist x y ≤ ((2:ℝ)^n)⁻¹) :
    dist (f x) (f y) ≤ A*r^n+2*(A*r^(n+1)*(1-r)⁻¹) := by
  have ht (z : SamplingSquare) :
      dist (f (samplingRound n z)) (f z) ≤ A*r^(n+1)*(1-r)⁻¹ := by
    have hsum := (summable_geometric_of_lt_one hr₀ hr₁).mul_left (A*r^(n+1))
    have hstep (k : ℕ) : dist (f (samplingRound (n+k) z)) (f (samplingRound (n+k.succ) z))
        ≤ (A*r^(n+1))*r^k := by
      rw [dist_comm, Nat.add_succ]
      have hg := dist_samplingRound_succ_le_mesh (n+k) z
      rw [samplingRound_eq_next_grid (n+k) z] at hg ⊢
      have hh := he (n+k+1) _ _ hg
      calc
        _ ≤ A*r^(n+k+1) := hh
        _ = _ := by rw [show n+k+1 = n+1+k by omega, pow_add r (n+1) k, ← mul_assoc]
    have hlim := (hf.tendsto z).comp (samplingRound_tendsto n z)
    have h := dist_le_tsum_of_dist_le_of_tendsto₀ _ hstep hsum hlim
    rwa [Nat.add_zero, tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁] at h
  have hmid : dist (f (samplingRound n x)) (f (samplingRound n y)) ≤ A*r^n :=
    he n _ _ (dist_samplingRound_pair_le_mesh n x y hxy)
  have hx := ht x
  have hy := ht y
  rw [dist_comm] at hx
  linarith only [hx,hy,hmid, dist_triangle (f x) (f (samplingRound n x)) (f y),
    dist_triangle (f (samplingRound n x)) (f (samplingRound n y)) (f y)]

end CompositionalNetwork
