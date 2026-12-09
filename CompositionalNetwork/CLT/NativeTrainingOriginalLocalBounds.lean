import CompositionalNetwork.CLT.NativeTrainingLocalBudget
import CompositionalNetwork.CLT.ActualRemainderDataRows
import CompositionalNetwork.CLT.ActualRemainderMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Uniform nonlinear and deterministic defect payment for the actual
raw C.12 forward/adjoint Hilbert remainders and parameter Bochner row. -/
namespace CompositionalNetwork.CLT
open Set MeasureTheory Filter
open scoped ENNReal NNReal Interval

private theorem lpNorm_two_le_four {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → E} (h : MemLp f 4 ν) :
    lpNorm f 2 ν ≤ lpNorm f 4 ν := by
  rw [← toReal_eLpNorm h.aestronglyMeasurable, ← toReal_eLpNorm h.aestronglyMeasurable]
  exact ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) h.aestronglyMeasurable)

variable {X Z Θ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [SecondCountableTopology Θ] [ProperSpace Θ]
  [MeasurableSpace (Z →L[ℝ] Z)] [BorelSpace (Z →L[ℝ] Z)] [SecondCountableTopology (Z →L[ℝ] Z)]
variable {T : ℝ} {ρ : Measure (X × Z)} [IsProbabilityMeasure ρ] (hρ : IsCompact ρ.support)
  {V : X →L[ℝ] Z} {φ : Z → Θ → Z} {hφ : ContDiff ℝ 1 (Function.uncurry φ)}
  {μ₀ : Measure (ParameterPath Θ)} [IsProbabilityMeasure μ₀]
  {μ : ℝ → Measure (ParameterPath Θ)} {Ψ : ℝ → ParameterPath Θ → ParameterPath Θ}
  {z : ℝ → ℝ → X → Z} {p : ℝ → ℝ → X → Z → Z}
  (h : FiniteContinuumPathLawSolution T ρ V φ μ₀ μ Ψ z p)
  {K : ℝ≥0} (hReg : ContinuumResidualRegularity φ K)
  (N : NativeFluctuationFamily T ρ hρ V φ hφ z p)

set_option maxHeartbeats 2000000 in
include h hReg in
theorem nativeTraining_originalLocalBounds
    (hT : 0 ≤ T) (hMom : InitialPathMoment μ₀)
    (m : PhysicalResponseModel T ρ φ μ₀ μ z p)
    (K₃ : ℝ≥0) (h₃ : ContDiff ℝ 3 (Function.uncurry φ)) (hK₃ : JointThirdBound φ K₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Icc (0 : ℝ) T) (L : ℕ+) (a : Fin L → Θ) (j : Fin L),
      let s := layerDepth L j
      let s' := llnDepthGrid L j.succ
      let q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j
      let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
        hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
      let g := forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc
      let v : X × Z → Z := fun xy =>
        adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t) j.succ xy.1 xy.2
      let d := (Real.sqrt (L.val : ℝ))⁻¹
      let b := m.G t s (a j)
      let R_G := forwardTaylorRemainderRaw φ (z t s) g b q d
      let R_H := adjointTaylorRemainderRaw φ (z t s) g b q
        (fun xy => p t s xy.1 xy.2) (fun xy => p t s' xy.1 xy.2) v d
      let R_Q := parameterTaylorRemainderRaw φ (z t s) g b q
        (fun xy => p t s xy.1 xy.2) (fun xy => p t s' xy.1 xy.2) v d
      let P := 1+lpNorm g 4 (ρ.map Prod.fst)^2+‖q‖^2+lpNorm v 4 ρ ^2
      (∀ R : ForwardDataHilbert ρ,
        (R =ᵐ[ρ.map Prod.fst] fun x => R_G x+scaledCellRemainder
          (fun r => fluctuationForwardDrift φ (μ t) (z t) r x)
          (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ))) →
        ‖R‖ ≤ d^3*C*P) ∧
      (∀ R : AdjointDataHilbert ρ,
        (R =ᵐ[ρ] fun xy => R_H xy+scaledCellRemainder
          (fun r => fluctuationAdjointDrift φ (μ t) (z t) (p t) r xy.1 xy.2)
          (llnDepthGrid L j.castSucc) (llnDepthGrid L j.succ) (Real.sqrt (L.val : ℝ))) →
        ‖R‖ ≤ d^3*C*P) ∧
      ‖∫ xy, R_Q xy ∂ρ‖ ≤ d*C*P := by
  obtain ⟨DG,DP,DH,M,hDG,hDP,hDH,hM,hD⟩ := actual_fluctuation_sharp_depthDefects hT hρ hReg hMom h
  obtain ⟨CH,hCH,hAdjR⟩ := exists_actualAdjointRemainder_L2 (ρ:=ρ) hReg h₃ hK₃ hM hDP
  obtain ⟨CQ,hCQ,hParamR⟩ := exists_actualParameterRemainder_expectation (ρ:=ρ) hReg h₃ hK₃ hM hDP
  let CG : ℝ := (((K+K)+(K+K) : ℝ≥0) : ℝ)
  have hCG : 0 ≤ CG := by dsimp [CG]; positivity
  let C := CG+CH+CQ+DG+DH
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t L a j
  let s := layerDepth L j
  let s' := llnDepthGrid L j.succ
  let q := parameterGridFluctuation L (N.trained L t a) (N.auxVector L t a) j
  let hDiff : ∀ a, Differentiable ℝ (fun z => φ z a) := fun b =>
    hφ.differentiable_one.comp (differentiable_id.prodMk (differentiable_const (c:=b)))
  let g := forwardGridFluctuation L V φ (N.trained L t a) (z t) j.castSucc
  let v : X × Z → Z := fun xy =>
    adjointGridFluctuation L V φ hDiff (N.trained L t a) (p t) j.succ xy.1 xy.2
  let d := (Real.sqrt (L.val : ℝ))⁻¹
  let b := m.G t s (a j)
  let p₀ (xy : X × Z) := p t s xy.1 xy.2
  let p₁ (xy : X × Z) := p t s' xy.1 xy.2
  let R_G := forwardTaylorRemainderRaw φ (z t s) g b q d
  let R_H := adjointTaylorRemainderRaw φ (z t s) g b q p₀ p₁ v d
  let R_Q := parameterTaylorRemainderRaw φ (z t s) g b q p₀ p₁ v d
  let A_G (x : X) := forwardRawGridDefect L φ (μ t) (z t) j x
  let A_H (xy : X × Z) := adjointRawGridDefect L φ (μ t) (z t) (p t) j xy.1 xy.2
  let P := 1+lpNorm g 4 (ρ.map Prod.fst)^2+‖q‖^2+lpNorm v 4 ρ ^2
  have hP : 1 ≤ P := by
    have hg₀ := sq_nonneg (lpNorm g 4 (ρ.map Prod.fst))
    have hv₀ := sq_nonneg (lpNorm v 4 ρ)
    have hq₀ := sq_nonneg (‖q‖)
    dsimp [P]
    linarith
  letI : IsProbabilityMeasure (ρ.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hd : 0 < d := inv_pos.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr L.pos))
  have hd₂ : d^2=(L.val:ℝ)⁻¹ := by dsimp [d]; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨hz,hp,hgC,_⟩ := actualGridDataContinuous h hReg t t.property L (N.trained L t a) hDiff j.castSucc
  obtain ⟨_,hp',_,hvC⟩ := actualGridDataContinuous h hReg t t.property L (N.trained L t a) hDiff j.succ
  have hg := (nativeGridFluctuation_memLp_of_compact hρ h hReg t L (N.trained L t a) hDiff j.castSucc 4).1
  have hv := (nativeGridFluctuation_memLp_of_compact hρ h hReg t L (N.trained L t a) hDiff j.succ 4).2
  obtain ⟨hMP,hRows⟩ := hD t t.property
  obtain ⟨hDG',hDPH⟩ := hRows L j
  have hpData : ∀ᵐ xy ∂ρ, ‖p₀ xy‖ ≤ M ∧ ‖p₁ xy-p₀ xy‖ ≤ DP*d^2 := by
    filter_upwards [ρ.support_mem_ae] with xy hxy
    refine ⟨hMP s xy hxy,?_⟩
    rw [hd₂,mul_comm]
    exact (hDPH xy hxy).1
  have hGF : ∀ᵐ x ∂ρ.map Prod.fst, ‖A_G x‖ ≤ d^3*DG := by
    filter_upwards [(ρ.map Prod.fst).support_mem_ae] with x hx
    exact (hDG' x hx).trans_eq (by change d*((L.val:ℝ)⁻¹*DG) = _; rw [← hd₂]; ring)
  have hHF : ∀ᵐ xy ∂ρ, ‖A_H xy‖ ≤ d^3*DH := by
    filter_upwards [ρ.support_mem_ae] with xy hxy
    exact (hDPH xy hxy).2.trans_eq (by change d*((L.val:ℝ)⁻¹*DH) = _; rw [← hd₂]; ring)
  have hMG := aestronglyMeasurable_forwardTaylorRemainderRaw (ρ:=ρ) hReg b q d
    hz.aestronglyMeasurable hgC.aestronglyMeasurable
  have hMH := aestronglyMeasurable_adjointTaylorRemainderRaw (ρ:=ρ) hReg h₃ hK₃ b q d
    hz.aestronglyMeasurable hgC.aestronglyMeasurable hp.aestronglyMeasurable hp'.aestronglyMeasurable
    hvC.aestronglyMeasurable
  have hMQ := aestronglyMeasurable_parameterTaylorRemainderRaw (ρ:=ρ) hReg h₃ hK₃ b q d
    hz.aestronglyMeasurable hgC.aestronglyMeasurable hp.aestronglyMeasurable hp'.aestronglyMeasurable
    hvC.aestronglyMeasurable
  obtain ⟨hG2,hGn⟩ := actualForwardRemainder_L2 (ρ:=ρ) hReg (z t s) g b q hd.le hg hMG
  obtain ⟨hH2,hHn⟩ := hAdjR (z t s) g b q p₀ p₁ v d hd hg hv hMH hpData
  obtain ⟨_,hQn⟩ := hParamR (z t s) g b q p₀ p₁ v d hd
    (hg.mono_exponent (by norm_num)) (hv.mono_exponent (by norm_num)) hMQ hpData
  have hA : lpNorm g 4 (ρ.map Prod.fst)^2+‖q‖^2 ≤ P := by
    dsimp [P]; nlinarith only [sq_nonneg (lpNorm v 4 ρ)]
  have hpA : 0 ≤ P := zero_le_one.trans hP
  have hBC : CG+DG ≤ C := by dsimp [C]; linarith
  have hBH : CH+DH ≤ C := by dsimp [C]; linarith
  have hBQ : CQ ≤ C := by dsimp [C]; linarith
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro R hR
    have he : R =ᵐ[ρ.map Prod.fst] R_G+A_G := by
      filter_upwards [hR] with x hx
      exact hx.trans (congrArg (R_G x+·) (nativeTraining_scaledCell_eq_depthDefect h hReg t L j x 0).1)
    have h0 := nativeLp_residual_norm_le (ρ.map Prod.fst) R hG2 he (by positivity : 0 ≤ d^3*DG) hGF
    have hgP : lpNorm R_G 2 (ρ.map Prod.fst) ≤ CG*d^3*P :=
      hGn.trans (mul_le_mul_of_nonneg_left hA (by positivity))
    calc
      _ ≤ CG*d^3*P+d^3*DG := h0.trans (add_le_add_left hgP _)
      _ ≤ CG*d^3*P+d^3*DG*P :=
        add_le_add_right (le_mul_of_one_le_right (by positivity) hP) _
      _ = d^3*(CG+DG)*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBC (by positivity)) hpA
  · intro R hR
    have he : R =ᵐ[ρ] R_H+A_H := by
      filter_upwards [hR] with xy hx
      exact hx.trans (congrArg (R_H xy+·) (nativeTraining_scaledCell_eq_depthDefect h hReg t L j xy.1 xy.2).2)
    have h0 := nativeLp_residual_norm_le ρ R hH2 he (by positivity : 0 ≤ d^3*DH) hHF
    calc
      _ ≤ CH*d^3*P+d^3*DH := h0.trans (add_le_add_left hHn _)
      _ ≤ CH*d^3*P+d^3*DH*P :=
        add_le_add_right (le_mul_of_one_le_right (by positivity) hP) _
      _ = d^3*(CH+DH)*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBH (by positivity)) hpA
  · have hx := pow_le_pow_left₀ (lpNorm_nonneg (f := g) (p := 2) (μ := ρ.map Prod.fst))
      (lpNorm_two_le_four hg) 2
    have hy := pow_le_pow_left₀ (lpNorm_nonneg (f := v) (p := 2) (μ := ρ))
      (lpNorm_two_le_four hv) 2
    have hb : 1+lpNorm g 2 (ρ.map Prod.fst)^2+‖q‖^2+lpNorm v 2 ρ ^2 ≤ P := by dsimp [P]; linarith
    calc
      _ ≤ CQ*d*P := hQn.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = d*CQ*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBQ hd.le) hpA

end CompositionalNetwork.CLT

