import CompositionalNetwork.CLT.NativeTrainingHilbertData
import CompositionalNetwork.CLT.NativeTrainingSameAuxiliary
import CompositionalNetwork.CLT.NativeTrainingForwardClass
import CompositionalNetwork.CLT.ActualRemainderDerivative
import CompositionalNetwork.CLT.NativeCellIntegrability
import CompositionalNetwork.CLT.NativeGridLinearization
import CompositionalNetwork.CLT.ContinuumProfiles

/-! C.7 backward increment in the full data Hilbert space. The propagated
adjoint uses the true outgoing node; both Jacobian perturbation slots use
the actual incoming state and shared parameter label. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal Interval

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)

noncomputable def nativeTrainingAdjointClass
    (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) (i : Fin (L.val+1)) :
    AdjointDataHilbert ρ :=
  ((nativeGridFluctuation_memLp_of_compact hρ h hReg t L (N.trained L t a)
    (fun b => hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))) i 2).2).toLp _

set_option maxHeartbeats 1350000 in
theorem nativeTrainingAdjointClass_increment
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃)
    (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : ∀ (t : Icc (0 : ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP)
    (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) (j : Fin L)
    (J : AdjointDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ)
    (B : ForwardDataHilbert ρ →L[ℝ] AdjointDataHilbert ρ)
    (hJ : ∀ u, J u =ᵐ[ρ] fun xy =>
      (continuumStatePartial φ (z t (layerDepth L j) xy.1) (m.G t (layerDepth L j) (a j))).adjoint (u xy))
    (hB : ∀ u, B u =ᵐ[ρ] fun xy =>
      (stateStatePartial φ (z t (layerDepth L j) xy.1,m.G t (layerDepth L j) (a j)) (u xy.1)).adjoint
        (p t (layerDepth L j) xy.1 xy.2)) :
    let g := nativeTrainingForwardClass hρ h hReg N t L a
    let v := nativeTrainingAdjointClass hρ h hReg N t L a
    let Q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j
    let s := layerDepth L j
    let ψ := (F t s (a j)).snd
    let u := m.adjoint_parameter_matrix t (s,a j) Q
    let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
      hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
    ∃ R : AdjointDataHilbert ρ,
      v j.castSucc-v j.succ =
        (Real.sqrt (L.val : ℝ))⁻¹ • ψ +
          (L.val : ℝ)⁻¹ • (J (v j.succ)+B (g j.castSucc)+u) + R ∧
      R =ᵐ[ρ] fun xy =>
        adjointTaylorRemainderRaw φ (z t s)
          (forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc)
          (m.G t s (a j)) Q
          (fun xy => p t s xy.1 xy.2) (fun xy => p t (llnDepthGrid L j.succ) xy.1 xy.2)
          (fun xy => adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t) j.succ xy.1 xy.2)
          (Real.sqrt (L.val : ℝ))⁻¹ xy +
        scaledCellRemainder (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r xy.1 xy.2)
          (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ)) := by
  let g := nativeTrainingForwardClass hρ h hReg N t L a
  let v := nativeTrainingAdjointClass hρ h hReg N t L a
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
  let graw := forwardGridFluctuation L V φ (N.trained L t a) (z t)
  let vraw := adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t)
  let Q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j
  let s := layerDepth L j
  let ψ := (F t s (a j)).snd
  let u := m.adjoint_parameter_matrix t (s,a j) Q
  let d := (Real.sqrt (L.val : ℝ))⁻¹
  let b := (L.val : ℝ)⁻¹
  let dx := v j.castSucc-v j.succ
  let dy := d • ψ
  let dz := b • (J (v j.succ)+B (g j.castSucc)+u)
  let R := dx-dy-dz
  refine ⟨R,?_,?_⟩
  · change dx=dy+dz+R
    dsimp [R]; abel
  have hGa : g j.castSucc =ᵐ[ρ.map Prod.fst] graw j.castSucc :=
    MemLp.coeFn_toLp _
  have hGa' : (fun xy : X × Z => g j.castSucc xy.1) =ᵐ[ρ]
      (fun xy => graw j.castSucc xy.1) :=
    hGa.comp_tendsto (Measure.tendsto_ae_map measurable_fst.aemeasurable)
  have hVa (i : Fin (L.val+1)) : v i =ᵐ[ρ] fun xy => vraw i xy.1 xy.2 :=
    MemLp.coeFn_toLp _
  have hψ : ψ =ᵐ[ρ] adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s (a j) := by
    obtain ⟨hZ,hP,he⟩ := hF t s (a j)
    dsimp [ψ]; rw [he]; exact hP.coeFn_toLp
  have hK := m.adjoint_parameter_apply t s (a j) Q
  have haux : N.auxVector L t a j = m.G t s (a j) :=
    nativeFluctuationFamily_aux_eq_physicalModel hρ h K hReg m N t s (a j)
  filter_upwards [Lp.coeFn_sub (dx-dy) dz, Lp.coeFn_sub dx dy,
    Lp.coeFn_sub (v j.castSucc) (v j.succ), Lp.coeFn_smul d ψ,
    Lp.coeFn_smul b (J (v j.succ)+B (g j.castSucc)+u),
    Lp.coeFn_add (J (v j.succ)+B (g j.castSucc)) u, Lp.coeFn_add (J (v j.succ)) (B (g j.castSucc)),
    hVa j.castSucc, hVa j.succ, hGa', hψ, hJ (v j.succ), hB (g j.castSucc), hK] with xy
    hR hXY hX hY hZ hZu hJB hV₀ hV₁ hG₀ hψx hJx hBx hKx
  change (dx-dy-dz) xy = _
  rw [hR,Pi.sub_apply,hXY,Pi.sub_apply,hX,Pi.sub_apply,hY,Pi.smul_apply,
    hZ,Pi.smul_apply,hZu,Pi.add_apply,hJB,Pi.add_apply,hV₀,hV₁,hJx,hV₁,hBx,hG₀,hψx,hKx]
  have hc := (actualFluctuationCellIntegrable hReg h t t.property xy.1 xy.2 L j).2
  have H := adjointGridFluctuation_linearized hReg h t t.property L
    (N.trained L t a) (N.auxVector L t a) hDiff j xy.1 xy.2 hc
  dsimp only at H
  rw [haux] at H
  have he : fluctuationAdjointDrift φ (μ t) (z t) (p t) (llnDepthGrid L j.castSucc) xy.1 xy.2 =
      (averagedStateJacobian φ (μ t) s (z t s xy.1)).adjoint (p t s xy.1 xy.2) := by
    rw [fluctuationAdjointDrift,projIcc_of_mem zero_le_one (llnDepthGrid_mem_unitInterval L j.castSucc)]
    rfl
  rw [he] at H
  have hJd := (exists_actualStateJacobianTaylor h₃ K₃ hK₃).1
  rw [jointDerivative_split hJd] at H
  have hep :
      adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s (a j) xy =
        (continuumStatePartial φ (z t s xy.1) (m.G t s (a j))).adjoint (p t s xy.1 xy.2) -
        (averagedStateJacobian φ (μ t) s (z t s xy.1)).adjoint (p t s xy.1 xy.2) := by
    simp only [adjointSamplingProfile, map_sub, ContinuousLinearMap.sub_apply]
  rw [hep]
  simp only [map_add,ContinuousLinearMap.add_apply] at H
  let jp := (continuumStatePartial φ (z t s xy.1) (m.G t s (a j))).adjoint
  let pp := p t s xy.1 xy.2
  let V0 := vraw j.castSucc xy.1 xy.2
  let V1 := vraw j.succ xy.1 xy.2
  let W0 := (stateStatePartial φ (z t s xy.1,m.G t s (a j)) (graw j.castSucc xy.1)).adjoint pp
  let W1 := (parameterStatePartial φ (z t s xy.1,m.G t s (a j)) Q).adjoint pp
  let e := jp pp-(averagedStateJacobian φ (μ t) s (z t s xy.1)).adjoint pp
  let U := adjointTaylorRemainderRaw φ (z t s) (graw j.castSucc) (m.G t s (a j)) Q
    (fun xy => p t s xy.1 xy.2) (fun xy => p t (llnDepthGrid L j.succ) xy.1 xy.2)
    (fun xy => vraw j.succ xy.1 xy.2) d xy
  let W := scaledCellRemainder (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r xy.1 xy.2)
    (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ))
  change V0-V1 = d • e+b • (jp V1+(W0+W1))+U+W at H
  change V0-V1-d • e-b • (jp V1+W0+W1)=U+W
  rw [add_assoc (jp V1) W0 W1,H]
  abel

end CompositionalNetwork.CLT
