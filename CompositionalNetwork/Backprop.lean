module

public import CompositionalNetwork.FiniteLoss
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Differentiating the sample loss with respect to one layer -/

public section
open InnerProductSpace
open scoped RealInnerProductSpace
namespace CompositionalNetwork

variable {Z Θ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- The squared loss seeds the backward recursion with output minus label. -/
theorem hasGradientAt_sampleLoss (z y : Z) :
    HasGradientAt (fun w => sampleLoss w y) (z - y) z := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have h := (((hasFDerivAt_id z).sub_const y).norm_sq).const_smul (2 : ℝ)⁻¹
  convert h using 1
  · ext w
    simp [sampleLoss, div_eq_inv_mul]
  · ext v
    simp [two_smul]
    ring

omit [CompleteSpace Z] [CompleteSpace Θ] in
/-- Directional chain rule for a block with independently varying state and parameter. -/
private theorem block_derivative_apply (φ : Z → Θ → Z) (hφ : Differentiable ℝ (Function.uncurry φ))
    (f : Θ → Z) (g : Θ → Θ) (a v : Θ) (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) :
    fderiv ℝ (fun b => φ (f b) (g b)) a v =
      fderiv ℝ (fun w => φ w (g a)) (f a) (fderiv ℝ f a v) +
      fderiv ℝ (φ (f a)) (g a) (fderiv ℝ g a v) := by
  let D := fderiv ℝ (Function.uncurry φ) (f a, g a)
  have h := (hφ (f a, g a)).hasFDerivAt
  have hz := (h.comp (f a) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (f a) (g a))).fderiv
  have ha := (h.comp (g a) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (f a) (g a))).fderiv
  have hfg := (h.comp a (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv
  change fderiv ℝ (Function.uncurry φ ∘ fun b => (f b, g b)) a v = _
  rw [hfg]
  change D (fderiv ℝ f a v, fderiv ℝ g a v) =
    fderiv ℝ (Function.uncurry φ ∘ fun w => (w, g a)) (f a) _ +
    fderiv ℝ (Function.uncurry φ ∘ fun b => (f a, b)) (g a) _
  rw [hz, ha]
  simpa using map_add D (fderiv ℝ f a v, 0) (0, fderiv ℝ g a v)

private theorem sum_layer_increments {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (g k.succ - g k.castSucc) = g (Fin.last n) - g 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

/-- Per-datum form of (4). Vary only parameter `j`, keeping all other blocks fixed. -/
theorem hasGradientAt_layerSampleLoss (L : ℕ+) (φ : Z → Θ → Z)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (θ : Fin L → Θ) (x y : Z) (j : Fin L) :
    HasGradientAt (fun a => sampleLoss (networkOutput L φ (Function.update θ j a) x) y)
      ((L.val : ℝ)⁻¹ • ContinuousLinearMap.adjoint
        (fderiv ℝ (φ (forwardState L φ θ x j.castSucc)) (θ j))
        (networkAdjoint L φ (fun a => hφ.differentiable_one.comp
          (differentiable_id.prodMk (differentiable_const (c := a)))) θ x y j.succ)) (θ j) := by
  let h := (L.val : ℝ)⁻¹
  let S (k : Fin (L.val + 1)) (a : Θ) := forwardState L φ (Function.update θ j a) x k
  let U (k : Fin L) (a : Θ) := Function.update θ j a k
  have hU (k : Fin L) : ContDiff ℝ 1 (U k) := by
    by_cases hk : k = j
    · simpa [U, hk] using (contDiff_id : ContDiff ℝ 1 (id : Θ → Θ))
    · simpa [U, Function.update_of_ne hk] using (contDiff_const (c := θ k) : ContDiff ℝ 1 _)
  have hS (k) : DifferentiableAt ℝ (S k) (θ j) :=
    (contDiff_forwardState L hφ (contDiff_const (c := x)) hU k).differentiable_one _
  have hbase (k) : S k (θ j) = forwardState L φ θ x k := by simp [S]
  have hdZ (a : Θ) : Differentiable ℝ (fun w => φ w a) :=
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c := a)))
  let p := networkAdjoint L φ hdZ θ x y
  let B (k : Fin L) := fderiv ℝ (φ (forwardState L φ θ x k.castSucc)) (θ k)
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have ht := (hasGradientAt_sampleLoss (S (Fin.last L) (θ j)) y).hasFDerivAt.comp
    (θ j) (hS (Fin.last L)).hasFDerivAt
  apply ht.congr_fderiv
  ext v
  -- Pair the forward tangent in direction v with the backward adjoint.
  let t (k) := fderiv ℝ (S k) (θ j) v
  let pairing (k) := ⟪p k, t k⟫_ℝ
  have tinc (k : Fin L) :
      t k.succ = (ContinuousLinearMap.id ℝ Z + h •
        fderiv ℝ (fun w => φ w (θ k)) (forwardState L φ θ x k.castSucc)) (t k.castSucc) +
        h • B k (fderiv ℝ (U k) (θ j) v) := by
    have hu := (hU k).differentiable_one (θ j)
    have hb' : DifferentiableAt ℝ (fun a => φ (S k.castSucc a) (U k a)) (θ j) :=
      (hφ.differentiable_one _).comp _ ((hS k.castSucc).prodMk hu)
    have hs := ((hS k.castSucc).hasFDerivAt.add (hb'.hasFDerivAt.const_smul h)).fderiv
    change fderiv ℝ (S k.castSucc + h • (fun a => φ (S k.castSucc a) (U k a))) (θ j) v = _
    rw [hs]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      block_derivative_apply φ hφ.differentiable_one _ _ _ _ (hS k.castSucc) hu, smul_add,
      hbase, ContinuousLinearMap.id_apply, ← add_assoc]
    simp [t, U, B]
  have hp (k : Fin L) : pairing k.succ - pairing k.castSucc =
      if k = j then h * ⟪ContinuousLinearMap.adjoint (B j) (p j.succ), v⟫_ℝ else 0 := by
    dsimp only [pairing]
    rw [tinc, inner_add_right, real_inner_smul_right]
    have hback := networkAdjoint_castSucc L φ hdZ θ x y k
    change p k.castSucc = _ at hback
    rw [hback, ContinuousLinearMap.adjoint_inner_left]
    by_cases hk : k = j
    · subst k
      simp [U, B, h, p, ContinuousLinearMap.adjoint_inner_left]
    · simp [hk, U, h, p]
  -- All increments vanish except at the perturbed layer.
  have htel := sum_layer_increments pairing
  simp_rw [hp] at htel
  have ht0 : t 0 = 0 := by simp [t, S]
  have hlast : p (Fin.last L) = networkOutput L φ θ x - y := networkAdjoint_last _ _ _ _ _ _
  simpa [pairing, ht0, hlast, t, hbase, networkOutput, B, p, h, real_inner_smul_left, inner_sub_left]
    using htel.symm

end CompositionalNetwork
