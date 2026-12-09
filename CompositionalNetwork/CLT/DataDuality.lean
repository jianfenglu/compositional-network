module

public import CompositionalNetwork.CLT.IntegratedDepthKernel
public import Mathlib.MeasureTheory.Measure.Prod

/-! Exact data pullback, and probability Bochner integration from the full L² space. -/

public section
namespace CompositionalNetwork.CLT

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical terminal lift (g(x)\mapsto g(x,y)), an isometry from
the incoming data marginal into the joint data law. -/
noncomputable def terminalDataLift (ρ : Measure (X × Y)) :
    Lp E 2 (ρ.map Prod.fst) →L[ℝ] Lp E 2 ρ :=
  let j : Lp E 2 (ρ.map Prod.fst) →ₗᵢ[ℝ] Lp E 2 ρ :=
    Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (show MeasurePreserving Prod.fst ρ (ρ.map Prod.fst) from
      ⟨measurable_fst, rfl⟩)
  j.toContinuousLinearMap

theorem terminalDataLift_ae_apply (ρ : Measure (X × Y)) (g : Lp E 2 (ρ.map Prod.fst)) :
    terminalDataLift ρ g =ᵐ[ρ] fun xy => g xy.1 := by
  unfold terminalDataLift
  exact Lp.coeFn_compMeasurePreserving g ⟨measurable_fst, rfl⟩

theorem norm_terminalDataLift (ρ : Measure (X × Y)) (g : Lp E 2 (ρ.map Prod.fst)) :
    ‖terminalDataLift ρ g‖ = ‖g‖ := by
  unfold terminalDataLift
  exact (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
    (show MeasurePreserving Prod.fst ρ (ρ.map Prod.fst) from ⟨measurable_fst, rfl⟩)).norm_map g

variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Bounded integration from an arbitrary probability L² class; no pointwise data bound is assumed. -/
noncomputable def dataExpectationL2 : Lp E 2 μ →L[ℝ] E :=
  let L : Lp E 2 μ →ₗ[ℝ] E :=
    { toFun := fun g => ∫ x, g x ∂μ
      map_add' := fun f g => by
        change (∫ x, (f + g) x ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ)
        rw [integral_congr_ae (Lp.coeFn_add f g)]
        exact integral_add ((Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
          ((Lp.memLp g).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      map_smul' := fun c f => by
        change (∫ x, (c • f) x ∂μ) = c • (∫ x, f x ∂μ)
        rw [integral_congr_ae (Lp.coeFn_smul c f)]
        exact integral_smul c _ }
  L.mkContinuous 1 (fun u => by
    change ‖∫ x, u x ∂μ‖ ≤ 1 * ‖u‖
    simpa using norm_setIntegral_l2_le u univ)

@[simp] theorem dataExpectationL2_apply (u : Lp E 2 μ) :
    dataExpectationL2 μ u = ∫ x, u x ∂μ := by unfold dataExpectationL2; rfl

theorem norm_dataExpectationL2_le : ‖(dataExpectationL2 μ : Lp E 2 μ →L[ℝ] E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [dataExpectationL2_apply]
  simpa using norm_setIntegral_l2_le u univ

end CompositionalNetwork.CLT
