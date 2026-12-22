import Uniruledness.AbelianCover.NormalizationStokes
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas
import Uniruledness.AbelianCover.HolomorphicCurveChartPullback
import Uniruledness.AbelianCover.ComplexPositiveFormPullback
import Uniruledness.AbelianCover.ComplexDiskAreaIntegral
import Uniruledness.AbelianCover.WallPositiveDiskArea

/-!
# Area of holomorphic affine wall parameters
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Metric
open scoped ContDiff Interval Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationWallAffineArea_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

/-- Area density pulled back by a pair of affine curve parameters. -/
def normalizationWallAreaDensity (L : Fin 2 → C(ℂ, Z)) (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (e : Fin 2) (z : ℂ) : ℝ :=
  let uLift := L e
  let a := uLift z
  let u := chartAt V a ∘ uLift
  (η a (u z)).compContinuousLinearMap (fderiv ℝ u z) ![1, Complex.I]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back wall area density can be computed in any atlas
chart containing the image of the parameter. -/
theorem normalizationWallAreaDensity_eq_chart
    (L : Fin 2 → C(ℂ, Z))
    (hAnalytic : ∀ e a z, L e z ∈ (chartAt V a).source → AnalyticAt ℂ (chartAt V a ∘ L e) z)
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η i x = (η j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (e : Fin 2) (a : Z) (z : ℂ)
    (hz : L e z ∈ (chartAt V a).source) :
    let u := chartAt V a ∘ L e
    normalizationWallAreaDensity L η e z =
      (η a (u z)).compContinuousLinearMap (fderiv ℝ u z) ![1, Complex.I] := by
  let uLift := L e
  let x := uLift z
  let c := chartAt V x
  let d := chartAt V a
  let T := c.symm.trans d
  have hx : x ∈ c.source := mem_chart_source V x
  have hSource : c x ∈ T.source := by
    change c x ∈ c.target ∧ c.symm (c x) ∈ d.source
    rw [c.left_inv hx]
    exact ⟨c.map_source hx, hz⟩
  have hAt : T (c x) = d x := congrArg d (c.left_inv hx)
  have hPull := hForm x a (c x) hSource
  change η x (c x) = (η a (T (c x))).compContinuousLinearMap ((fderiv ℂ T (c x)).restrictScalars ℝ) at hPull
  rw [hAt] at hPull
  have h := holomorphicCurve_twoForm_pullback_eq_of_chart_transition c d (L := uLift)
    uLift.continuous.continuousAt hx (hAnalytic e x z hx)
    (normalizationComplexPoints_chartTransition_analyticAt x a (c x) hSource) (η x (c x)) (η a (d x)) hPull
  exact congrArg (fun f : ℂ [⋀^Fin 2]→L[ℝ] ℝ => f ![1, Complex.I]) h

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A continuous two-form on the normalization pulls back to a
continuous area density on the lifted wall. -/
theorem normalizationWallAreaDensity_continuous
    (L : Fin 2 → C(ℂ, Z))
    (hAnalytic : ∀ e a z, L e z ∈ (chartAt V a).source → AnalyticAt ℂ (chartAt V a ∘ L e) z)
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hCont : ∀ i : Z, ContinuousOn (η i) (chartAt V i).target)
    (hForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η i x = (η j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (e : Fin 2) : Continuous (normalizationWallAreaDensity L η e) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let uLift := L e
  let a := uLift z
  let c := chartAt V a
  let u := c ∘ uLift
  have hz : uLift z ∈ c.source := mem_chart_source V a
  have hU : AnalyticAt ℂ u z := hAnalytic e a z hz
  have hηAt : ContinuousAt (η a) (u z) :=
    (hCont a).continuousAt (c.open_target.mem_nhds (c.map_source hz))
  have hη : ContinuousAt (η a ∘ u) z := hηAt.comp hU.continuousAt
  have hLocal := holomorphicCurve_twoForm_area_continuousAt hU hη
  apply hLocal.congr_of_eventuallyEq
  filter_upwards [uLift.continuous.continuousAt.eventually (c.open_source.eventually_mem hz)] with w hw
  exact normalizationWallAreaDensity_eq_chart L hAnalytic η hForm e a w hw

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any continuous strictly positive two-form gives the lifted wall
positive area on both unit disks, in the complex plane area measure. -/
theorem normalizationWall_unitDisk_kahlerArea_pos
    (L : Fin 2 → C(ℂ, Z))
    (hAnalytic : ∀ e a z, L e z ∈ (chartAt V a).source → AnalyticAt ℂ (chartAt V a ∘ L e) z)
    (hImmersion : ∀ e a z, L e z ∈ (chartAt V a).source → fderiv ℂ (chartAt V a ∘ L e) z 1 ≠ 0)
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hCont : ∀ i : Z, ContinuousOn (η i) (chartAt V i).target)
    (hPos : ∀ i : Z, ∀ x ∈ (chartAt V i).target, PositiveOnComplexLines (η i x))
    (hForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η i x = (η j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (e : Fin 2) : 0 < ∫ z in ball (0 : ℂ) 1, normalizationWallAreaDensity L η e z := by
  let f := normalizationWallAreaDensity L η e
  have hC : Continuous f := normalizationWallAreaDensity_continuous L hAnalytic η hCont hForm e
  have hP (z : ℂ) : 0 < f z := by
    let uLift := L e
    let a := uLift z
    let c := chartAt V a
    have hz : uLift z ∈ c.source := mem_chart_source V a
    exact positiveOnComplexLines_holomorphicCurve_area (hPos a (c (uLift z)) (c.map_source hz))
      (hAnalytic e a z hz).differentiableAt
      (hImmersion e a z hz)
  have hEq : (∫ z in ball (0 : ℂ) 1, f z) = wallDiskArea f := by
    rw [integral_unitDisk_eq_polar f hC, wallDiskArea]
    apply intervalIntegral.integral_congr
    intro r _
    change (∫ t : ℝ in 0..2 * Real.pi, r * f (circleMap 0 r t)) =
      r * ∫ t : ℝ in 0..2 * Real.pi, f (circleMap 0 r t)
    exact intervalIntegral.integral_const_mul r (fun t : ℝ => f (circleMap 0 r t))
  change 0 < ∫ z in ball (0 : ℂ) 1, f z
  rw [hEq]
  exact wallDiskArea_pos hC hP

end

end Uniruledness.AbelianCover
