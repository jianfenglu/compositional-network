import CompositionalNetwork.CLT.NativeTrainingHilbertData
import CompositionalNetwork.CLT.NativeTrainingSameAuxiliary
import CompositionalNetwork.CLT.NativeTrainingForcingIncrement
import CompositionalNetwork.CLT.NativeCellIntegrability
import CompositionalNetwork.CLT.NativeGridLinearization
import CompositionalNetwork.CLT.ContinuumProfiles

/-! Original C.7 forward increment lifted to the physical L² data space of
C.12. The Hilbert remainder is built as a difference, then identified
almost everywhere with the real nonlinear and depth-cell remainders. -/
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

noncomputable def nativeTrainingForwardClass
    (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) (i : Fin (L.val+1)) :
    ForwardDataHilbert ρ :=
  ((nativeGridFluctuation_memLp_of_compact hρ h hReg t L (N.trained L t a)
    (fun b => hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))) i 2).1).toLp _

set_option maxHeartbeats 1200000 in
/-- The exact actual forward L² increment and a.e. identification of its
remaining sample at the identical layer label. -/
theorem nativeTrainingForwardClass_increment
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (F : Icc (0 : ℝ) T → Depth → Θ → SamplingProfileSpace ρ)
    (hF : ∀ (t : Icc (0 : ℝ) T) s a, ∃
      (hZ : MemLp (forwardSamplingProfile φ (μ t) (z t) (m.G t) s a) 2 (ρ.map Prod.fst))
      (hP : MemLp (adjointSamplingProfile φ (μ t) (z t) (p t) (m.G t) s a) 2 ρ),
      F t s a = jointSamplingProfile ρ φ (μ t) (z t) (p t) (m.G t) s a hZ hP)
    (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) (j : Fin L)
    (J : ForwardDataHilbert ρ →L[ℝ] ForwardDataHilbert ρ)
    (hJ : ∀ u, J u =ᵐ[ρ.map Prod.fst] fun x =>
      continuumStatePartial φ (z t (layerDepth L j) x) (m.G t (layerDepth L j) (a j)) (u x)) :
    let g := nativeTrainingForwardClass hρ h hReg N t L a
    let Q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j
    let s := layerDepth L j
    let ψ := (F t s (a j)).fst
    let u := m.forward_parameter_matrix t (s,a j) Q
    ∃ R : ForwardDataHilbert ρ,
      g j.succ-g j.castSucc =
        (Real.sqrt (L.val : ℝ))⁻¹ • ψ + (L.val : ℝ)⁻¹ • (J (g j.castSucc)+u) + R ∧
      R =ᵐ[ρ.map Prod.fst] fun x =>
        forwardTaylorRemainderRaw φ (z t s)
          (forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc)
          (m.G t s (a j)) Q (Real.sqrt (L.val : ℝ))⁻¹ x +
        scaledCellRemainder (fun r => fluctuationForwardDrift φ (μ t) (z t) r x)
          (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ)) := by
  let g := nativeTrainingForwardClass hρ h hReg N t L a
  let graw := forwardGridFluctuation L V φ (N.trained L t a) (z t)
  let Q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j
  let s := layerDepth L j
  let ψ := (F t s (a j)).fst
  let u := m.forward_parameter_matrix t (s,a j) Q
  let d := (Real.sqrt (L.val : ℝ))⁻¹
  let b := (L.val : ℝ)⁻¹
  let dx := g j.succ-g j.castSucc
  let dy := d • ψ
  let dz := b • (J (g j.castSucc)+u)
  let R := dx-dy-dz
  refine ⟨R,?_,?_⟩
  · change dx=dy+dz+R
    dsimp [R]; abel
  have hGa (i : Fin (L.val+1)) : g i =ᵐ[ρ.map Prod.fst] graw i :=
    MemLp.coeFn_toLp _
  have hψ : ψ =ᵐ[ρ.map Prod.fst] forwardSamplingProfile φ (μ t) (z t) (m.G t) s (a j) := by
    obtain ⟨hZ,hP,he⟩ := hF t s (a j)
    dsimp [ψ]; rw [he]; exact hZ.coeFn_toLp
  have hK := m.forward_parameter_apply t s (a j) Q
  have haux : N.auxVector L t a j = m.G t s (a j) :=
    nativeFluctuationFamily_aux_eq_physicalModel hρ h K hReg m N t s (a j)
  filter_upwards [Lp.coeFn_sub (dx-dy) dz, Lp.coeFn_sub dx dy,
    Lp.coeFn_sub (g j.succ) (g j.castSucc), Lp.coeFn_smul d ψ,
    Lp.coeFn_smul b (J (g j.castSucc)+u), Lp.coeFn_add (J (g j.castSucc)) u,
    hGa j.succ, hGa j.castSucc, hψ, hJ (g j.castSucc), hK] with x
    hR hXY hX hY hZ hJu hG₁ hG₀ hψx hJx hKx
  change (dx-dy-dz) x = _
  rw [hR,Pi.sub_apply,hXY,Pi.sub_apply,hX,Pi.sub_apply,hY,Pi.smul_apply,
    hZ,Pi.smul_apply,hJu,Pi.add_apply,hG₁,hJx,hG₀,hψx,hKx]
  have hc := (actualFluctuationCellIntegrable hReg h t t.property x (0 : Z) L j).1
  have H := forwardGridFluctuation_linearized hReg h t t.property L
    (N.trained L t a) (N.auxVector L t a) j x hc
  dsimp only at H
  rw [haux] at H
  have he : fluctuationForwardDrift φ (μ t) (z t) (llnDepthGrid L j.castSucc) x =
      averagedResidual φ (μ t) s (z t s x) := by
    rw [fluctuationForwardDrift,projIcc_of_mem zero_le_one (llnDepthGrid_mem_unitInterval L j.castSucc)]
    rfl
  rw [he] at H
  have heq :
      forwardSamplingProfile φ (μ t) (z t) (m.G t) s (a j) x =
        φ (z t s x) (m.G t s (a j))-averagedResidual φ (μ t) s (z t s x) := rfl
  rw [heq]
  let J0 := continuumStatePartial φ (z t s x) (m.G t s (a j))
  let K0 := continuumParameterPartial φ (z t s x) (m.G t s (a j))
  let e := φ (z t s x) (m.G t s (a j))-averagedResidual φ (μ t) s (z t s x)
  let U := forwardTaylorRemainderRaw φ (z t s) (graw j.castSucc) (m.G t s (a j)) Q d x
  let W := scaledCellRemainder (fun r => fluctuationForwardDrift φ (μ t) (z t) r x)
    (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ))
  change graw j.succ x-graw j.castSucc x = d • e + b • (J0 (graw j.castSucc x)+K0 Q)+U+W at H
  change graw j.succ x-graw j.castSucc x-d • e-b • (J0 (graw j.castSucc x)+K0 Q)=U+W
  rw [H]
  abel

end CompositionalNetwork.CLT
