import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Uniruledness.AbelianCover.ComplexRealDeterminant
import Uniruledness.AbelianCover.HermitianNormalProductCurvature
import Uniruledness.AbelianCover.NormalizationRayZeroProductCoordinates

/-!
# Orientation and volume of the normal-coordinate frames
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure Metric Uniruledness.AppendixA
open scoped ENNReal

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev X := Fin 2 → ℂ
private abbrev W := X × ℂ

/-- The oriented real split basis written in the original affine coordinates. -/
def rayZeroNormalRealBasis (k : Fin 3) (v : Module.Basis (Fin 4) ℝ X) : Module.Basis (Fin 6) ℝ V :=
  (normalProductBasis v).map ((rayZeroNormalProductEquiv k).symm.toLinearEquiv.restrictScalars ℝ)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalFrame_change_det (k l : Fin 3) :
    let c := (rayZeroNormalProductEquiv k).trans (rayZeroNormalProductEquiv l).symm
    LinearMap.det (c.toLinearEquiv.restrictScalars ℝ).toLinearMap = 1 := by
  let e := rayZeroNormalProductEquiv k
  let f := rayZeroNormalProductEquiv l
  let c := e.trans f.symm
  let F := (c.toLinearEquiv.restrictScalars ℝ).toLinearMap
  let μ : Measure V := volume
  let ν : Measure W := volume
  have hFinv : MeasurePreserving (f.symm : W → V) ν μ :=
    MeasurePreserving.symm f.toHomeomorph.toMeasurableEquiv (rayZeroNormalProductEquiv_measurePreserving l)
  have hMap : MeasurePreserving F μ μ := hFinv.comp (rayZeroNormalProductEquiv_measurePreserving k)
  have hD : LinearMap.det F ≠ 0 := (c.toLinearEquiv.restrictScalars ℝ).isUnit_det'.ne_zero
  have hNonneg : 0 ≤ LinearMap.det F := by
    change 0 ≤ LinearMap.det (c.toContinuousLinearMap.toLinearMap.restrictScalars ℝ)
    rw [LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq]
    exact Complex.normSq_nonneg _
  have hMeasure := map_linearMap_addHaar_eq_smul_addHaar μ hD
  rw [hMap.map_eq] at hMeasure
  let ball0 := ball (0 : V) 1
  have hVol := congrArg (fun m : Measure V => m ball0) hMeasure
  change μ ball0 = ENNReal.ofReal |(LinearMap.det F)⁻¹| * μ ball0 at hVol
  have hPos : μ ball0 ≠ 0 := (measure_ball_pos μ (0 : V) zero_lt_one).ne'
  have hLt : μ ball0 ≠ ∞ := measure_ball_lt_top.ne
  have hOne : ENNReal.ofReal |(LinearMap.det F)⁻¹| = 1 := by
    apply (ENNReal.mul_left_inj hPos hLt).mp
    simpa only [one_mul] using hVol.symm
  rw [abs_of_nonneg (inv_nonneg.mpr hNonneg)] at hOne
  have hv := congrArg ENNReal.toReal hOne
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hNonneg), ENNReal.toReal_one] at hv
  exact inv_eq_one.mp hv

/-- All choices of normal coordinate give the same oriented volume
when their tangential frames are taken in the same order. -/
theorem rayZeroNormalRealBasis_det (k l : Fin 3) (v : Module.Basis (Fin 4) ℝ X) :
    (rayZeroNormalRealBasis k v).det (rayZeroNormalRealBasis l v) = 1 := by
  let c := (rayZeroNormalProductEquiv k).trans (rayZeroNormalProductEquiv l).symm
  let F := (c.toLinearEquiv.restrictScalars ℝ).toLinearMap
  have hFrame : (rayZeroNormalRealBasis l v : Fin 6 → V) = F ∘ rayZeroNormalRealBasis k v := by
    funext j
    change (rayZeroNormalProductEquiv l).symm (normalProductBasis v j) =
      (rayZeroNormalProductEquiv l).symm ((rayZeroNormalProductEquiv k)
        ((rayZeroNormalProductEquiv k).symm (normalProductBasis v j)))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hFrame, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  exact normalFrame_change_det k l

end

end Uniruledness.AbelianCover
