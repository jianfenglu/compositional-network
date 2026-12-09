import CompositionalNetwork.CLT.Proposition43
import CompositionalNetwork.CLT.SamplingPhysicalRectangle
import CompositionalNetwork.CLT.NativeForcingDepthBounds

/-! Currying of the original §4.1 physical forcing into exactly the input
type of the verified §4.2 response, with its deterministic C.11 size ledger. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory
open scoped ENNReal NNReal

variable {X Z Θ : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable {T : ℝ} {ρ : Measure (X × Z)}

/-- Split the actual same-label joint path into its two physical response
inputs. No new copies of the sampling law are introduced. -/
noncomputable def physicalForcingOfSamplingPath
    (w : C((Icc (0 : ℝ) T) × Depth, SamplingProfileSpace ρ)) :
    PhysicalResponseModel.PhysicalForcing T ρ := by
  let cG : SamplingProfileSpace ρ → ForwardDataHilbert ρ := fun v => (WithLp.ofLp v).1
  let cH : SamplingProfileSpace ρ → AdjointDataHilbert ρ := fun v => (WithLp.ofLp v).2
  have hg : Continuous cG := continuous_fst.comp (WithLp.prod_continuous_ofLp ..)
  have hh : Continuous cH := continuous_snd.comp (WithLp.prod_continuous_ofLp ..)
  let G (t : Icc (0 : ℝ) T) : DepthResponse (ForwardDataHilbert ρ) :=
    ⟨fun s => cG (w (t,s)), hg.comp (w.continuous.comp (continuous_const.prodMk continuous_id))⟩
  let H (t : Icc (0 : ℝ) T) : DepthResponse (AdjointDataHilbert ρ) :=
    ⟨fun s => cH (w (t,s)), hh.comp (w.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _
    (hg.comp w.continuous)
  have hH : Continuous H := ContinuousMap.continuous_of_continuous_uncurry _
    (hh.comp w.continuous)
  exact ⟨fun t => (G t,H t), hG.prodMk hH⟩

omit [CompleteSpace Z] [MeasurableSpace Θ] [BorelSpace Θ] in
/-- The literal native W_L in the response spaces is O(sqrt L) in both sup
norm and depth slopes. The result is pointwise in every initialization. -/
theorem physicalInitializedSamplingForcing_bounds
    (hT : 0 ≤ T) (L : ℕ+)
    (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : Continuous (fun x : (Icc (0 : ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2))
    (B : ℝ) (hB : 0 ≤ B) (hFB : ∀ t s a, ‖F t s a‖ ≤ B) (a : Fin L → Θ) :
    let w := physicalForcingOfSamplingPath (initializedPhysicalSamplingPath hT L F hF a)
    let R := Real.sqrt (L.val : ℝ)*B
    ‖w‖ ≤ R ∧
    (∀ t (r s : Depth), ‖(w t).1 s - (w t).1 r‖ ≤ R*|(s : ℝ)-(r : ℝ)|) ∧
    (∀ t (r s : Depth), ‖(w t).2 s - (w t).2 r‖ ≤ R*|(s : ℝ)-(r : ℝ)|) := by
  let W := initializedPhysicalSamplingPath hT L F hF a
  let w := physicalForcingOfSamplingPath W
  let R := Real.sqrt (L.val : ℝ)*B
  have hR : 0 ≤ R := by positivity
  have hraw (t : Icc (0 : ℝ) T) := finiteSamplingField_depthBounds_native L
    (fun t i => F t (layerDepth L i)) (fun i (b : Fin L → Θ) => b i) t a B hB
    (fun i => hFB t (layerDepth L i) (a i))
  have h₀ (t : Icc (0 : ℝ) T) (s : Depth) : ‖W (t,s)‖ ≤ R := by
    rw [initializedPhysicalSamplingPath_apply]
    exact (hraw t).1 s s.property
  have h₁ (t : Icc (0 : ℝ) T) (r s : Depth) :
      ‖W (t,s)-W (t,r)‖ ≤ R*|(s : ℝ)-(r : ℝ)| := by
    rw [initializedPhysicalSamplingPath_apply, initializedPhysicalSamplingPath_apply]
    exact (hraw t).2 r r.property s s.property
  change ‖w‖ ≤ R ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · apply (ContinuousMap.norm_le _ hR).mpr
    intro t
    change max ‖(w t).1‖ ‖(w t).2‖ ≤ R
    apply max_le
    · apply (ContinuousMap.norm_le _ hR).mpr
      intro s
      exact (WithLp.norm_fst_le _ (W (t,s))).trans (h₀ t s)
    · apply (ContinuousMap.norm_le _ hR).mpr
      intro s
      exact (WithLp.norm_snd_le _ (W (t,s))).trans (h₀ t s)
  · intro t r s
    exact (WithLp.norm_fst_le _ (W (t,s)-W (t,r))).trans (h₁ t r s)
  · intro t r s
    exact (WithLp.norm_snd_le _ (W (t,s)-W (t,r))).trans (h₁ t r s)

end CompositionalNetwork.CLT
