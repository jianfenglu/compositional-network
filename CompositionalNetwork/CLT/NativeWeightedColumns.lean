import CompositionalNetwork.CLT.WeightedSingleLabelPath
import CompositionalNetwork.CLT.WeightedPhysicalResponseReadout
import CompositionalNetwork.CLT.ActualWeightedJointSource

/-! The actual single-label physical forcing columns of (228). -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open PhysicalResponseModel
open scoped ENNReal NNReal

private noncomputable def joinWeightedPaths
    {T : ℝ} (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    (ResponsePath T A × ResponsePath T B) →L[ℝ] ResponsePath T (A×B) := by
  let L : (ResponsePath T A × ResponsePath T B) →ₗ[ℝ] ResponsePath T (A×B) :=
    { toFun := fun w => ⟨fun t => (w.1 t,w.2 t),w.1.continuous.prodMk w.2.continuous⟩
      map_add' := fun u v => by ext t <;> rfl
      map_smul' := fun c u => by ext t <;> rfl }
  refine L.mkContinuous 1 (fun w => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_)
  change ‖(w.1 t,w.2 t)‖ ≤ 1*‖w‖
  rw [Prod.norm_def,one_mul]
  exact max_le ((ContinuousMap.norm_coe_le_norm w.1 t).trans (norm_fst_le w))
    ((ContinuousMap.norm_coe_le_norm w.2 t).trans (norm_snd_le w))

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]

variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] {φ : Z → Θ → Z}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}

set_option maxSynthPendingDepth 3 in
/-- The physical recurrence sees two components of the very same
one-label replay. The column is bounded and centered in its original
one-depth law, as a Bochner-valued full-time forcing, not just at t. -/
theorem nativeWeightedColumns_of_physicalModel
    (hT : 0 ≤ T) (hρ : IsCompact ρ.support) {V : X →L[ℝ] Z} {K : ℝ≥0}
    (hReg : ContinuumResidualRegularity φ K) (hMom : InitialPathMoment μ₀)
    {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
    (hsol : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p) :
    ∃ (F : Icc (0:ℝ) T → Depth → Θ → SamplingProfileSpace ρ) (M : ℝ)
       (w : ∀ L : ℕ+, Fin L → Θ → PhysicalForcing T ρ),
      0 ≤ M ∧
      Continuous (fun x : (Icc (0:ℝ) T × Depth) × Θ => F x.1.1 x.1.2 x.2) ∧
      (∀ (t : Icc (0:ℝ) T) s a, ∃
        (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
        (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
        F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP) ∧
      (∀ L j, Continuous (w L j) ∧ (∀ b, ‖w L j b‖ ≤ M) ∧
        Integrable (w L j) (depthMarginal μ₀ (layerDepth L j)) ∧
        (∫ b, w L j b ∂depthMarginal μ₀ (layerDepth L j)) = 0) ∧
      (∀ (L : ℕ+) (j : Fin L) (a : Θ) (t : Icc (0:ℝ) T) (s : Depth),
        ((w L j a) t).1 s = forcingWeight L j s • (F t (layerDepth L j) a).fst ∧
        ((w L j a) t).2 s = forcingWeight L j s • (F t (layerDepth L j) a).snd) := by
  obtain ⟨F,M,hM,hF,hFc,hFB,hF₀⟩ := exists_centeredJointSamplingProfile_of_actualCharacteristic
    hT hρ hReg hsol m.G m.characteristic_zero m.characteristic_deriv hMom
  let U := ForwardDataHilbert ρ
  let W := AdjointDataHilbert ρ
  let fs := WithLp.fstL 2 ℝ U W
  let ps := WithLp.sndL 2 ℝ U W
  let ex (s : Depth) (t : Icc (0:ℝ) T) (b : Θ) := fs (F t s b)
  let ep (s : Depth) (t : Icc (0:ℝ) T) (b : Θ) := ps (F t s b)
  have hec (s : Depth) : Continuous (fun q : Θ × Icc (0:ℝ) T => F q.2 s q.1) := by
    have hm : Continuous (fun q : Θ × Icc (0:ℝ) T => ((q.2,s),q.1)) :=
      (continuous_snd.prodMk continuous_const).prodMk continuous_fst
    simpa only [Function.comp_apply] using hFc.comp hm
  have hx (s : Depth) : Continuous (fun q : Θ × Icc (0:ℝ) T => ex s q.2 q.1) :=
    fs.continuous.comp (hec s)
  have hp (s : Depth) : Continuous (fun q : Θ × Icc (0:ℝ) T => ep s q.2 q.1) :=
    ps.continuous.comp (hec s)
  have hPx (s : Depth) (t : Icc (0:ℝ) T) : Integrable (F t s) (depthMarginal μ₀ s) := by
    apply Integrable.of_bound _ M (Eventually.of_forall (hFB t s))
    have ht : Continuous (fun a : Θ => (a,t)) := continuous_id.prodMk continuous_const
    have hct : Continuous (F t s) := by simpa only [Function.comp_apply] using (hec s).comp ht
    exact hct.aestronglyMeasurable
  have hx₀ (s : Depth) (t : Icc (0:ℝ) T) : (∫ b, ex s t b ∂depthMarginal μ₀ s) = 0 := by
    dsimp only [ex]
    rw [fs.integral_comp_comm (hPx s t),hF₀ t s,map_zero]
  have hp₀ (s : Depth) (t : Icc (0:ℝ) T) : (∫ b, ep s t b ∂depthMarginal μ₀ s) = 0 := by
    dsimp only [ep]
    rw [ps.integral_comp_comm (hPx s t),hF₀ t s,map_zero]
  let Xw (L : ℕ+) (j : Fin L) (b : Θ) := weightedLabelPathLift L j
    (weightedLabelTimePath (ex (layerDepth L j)) (hx (layerDepth L j)) b)
  let Pw (L : ℕ+) (j : Fin L) (b : Θ) := weightedLabelPathLift L j
    (weightedLabelTimePath (ep (layerDepth L j)) (hp (layerDepth L j)) b)
  let Join := joinWeightedPaths (T:=T) (DepthResponse U) (DepthResponse W)
  let w (L : ℕ+) (j : Fin L) (b : Θ) : PhysicalForcing T ρ := Join (Xw L j b,Pw L j b)
  refine ⟨F,M,w,hM,hFc,hF,?_,?_⟩
  · intro L j
    let s := layerDepth L j
    obtain ⟨cx,bx,ix,zx⟩ := weightedSingleLabelPath_receipt L j (depthMarginal μ₀ s)
      (ex s) (hx s) hM (fun t a => (WithLp.norm_fst_le U (F t s a)).trans (hFB t s a)) (hx₀ s)
    obtain ⟨cp,bp,ip,zp⟩ := weightedSingleLabelPath_receipt L j (depthMarginal μ₀ s)
      (ep s) (hp s) hM (fun t a => (WithLp.norm_snd_le U (F t s a)).trans (hFB t s a)) (hp₀ s)
    have hwc : Continuous (w L j) := Join.continuous.comp (cx.prodMk cp)
    have hwb (a : Θ) : ‖w L j a‖ ≤ M := by
      apply (ContinuousMap.norm_le _ hM).mpr
      intro t
      change ‖(Xw L j a t,Pw L j a t)‖ ≤ M
      rw [Prod.norm_def]
      exact max_le ((ContinuousMap.norm_coe_le_norm _ _).trans (bx a))
        ((ContinuousMap.norm_coe_le_norm _ _).trans (bp a))
    have hPair : Integrable (fun a : Θ => (Xw L j a,Pw L j a)) (depthMarginal μ₀ s) :=
      ix.prodMk ip
    have hi : Integrable (w L j) (depthMarginal μ₀ s) := Join.integrable_comp hPair
    refine ⟨hwc,hwb,hi,?_⟩
    calc
      (∫ a, w L j a ∂depthMarginal μ₀ s) =
          Join (∫ a, (Xw L j a,Pw L j a) ∂depthMarginal μ₀ s) :=
        Join.integral_comp_comm hPair
      _ = 0 := by rw [integral_pair ix ip,zx,zp]; exact map_zero Join
  · intro L j a t s
    exact ⟨weightedLabelPathLift_apply L j _ t s,weightedLabelPathLift_apply L j _ t s⟩

end CompositionalNetwork.CLT
