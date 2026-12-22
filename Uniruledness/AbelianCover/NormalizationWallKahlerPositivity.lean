import Uniruledness.AbelianCover.NormalizationWallAffineArea
import Uniruledness.AbelianCover.HermitianKahlerLinePositivity
import Uniruledness.AbelianCover.HolomorphicCurveChartPullback
import Uniruledness.AbelianCover.ComplexDiskAreaIntegral
import Uniruledness.AbelianCover.NormalizationWallCanonicalCubeDensity

/-!
# Positivity of Kähler area on the actual lifted wall
-/

namespace Uniruledness.AbelianCover

open Filter Matrix MeasureTheory Metric Uniruledness.AppendixA
open scoped ComplexOrder ContDiff Interval Matrix Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationWallArea_charted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The holomorphic affine parameter of the lifted exceptional wall
has nonzero complex derivative in every containing atlas chart. -/
theorem normalizationExceptionalWallAffineLift_chart_fderiv_one_ne_zero (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (chartAt V a).source) :
    fderiv ℂ (chartAt V a ∘ normalizationExceptionalWallAffineLift e) z 1 ≠ 0 := by
  let L := normalizationExceptionalWallAffineLift e
  let c := chartAt V a
  let u : ℂ → V := c ∘ L
  let F := normalizationProjectionInVertex (wallChart 0 e)
  let P := wallComplexAffineAxis 0 e
  have hL : AnalyticAt ℂ u z := normalizationExceptionalWallAffineLift_chart_analyticAt e a z hz
  have hF : AnalyticAt ℂ (F ∘ c.symm) (u z) :=
    (normalizationProjectionInVertex_chart_analyticAt_det_ne_zero (wallChart 0 e) a (L z) hz
      (normalizationExceptionalWallAffineLift_unramified e z) (P z)
      (normalizationExceptionalWallAffineLift_projection e z)).1
  have hProj (w : ℂ) : F (L w) = P w := by
    change toricComplexVertexChart (wallChart 0 e) (normalizationComplexProjection (L w)) = _
    rw [normalizationExceptionalWallAffineLift_projection]
    exact toricComplexVertexChart_apply_vertexMap (wallChart 0 e) (P w)
  have hNear : (F ∘ c.symm) ∘ u =ᶠ[𝓝 z] (P : ℂ → V) := by
    filter_upwards [L.continuous.continuousAt.eventually (c.open_source.eventually_mem hz)] with w hw
    change F (c.symm (c (L w))) = P w
    rw [c.left_inv hw]
    exact hProj w
  have hD : fderiv ℂ ((F ∘ c.symm) ∘ u) z =
      (fderiv ℂ (F ∘ c.symm) (u z)).comp (fderiv ℂ u z) :=
    fderiv_comp z hF.differentiableAt hL.differentiableAt
  rw [hNear.fderiv_eq (𝕜 := ℂ), P.hasFDerivAt.fderiv] at hD
  change fderiv ℂ u z 1 ≠ 0
  intro hZero
  have hP := DFunLike.congr_fun hD (1 : ℂ)
  rw [ContinuousLinearMap.comp_apply, hZero, map_zero] at hP
  have hAt := congrFun hP (wallAxis 0 e)
  change wallComplexAffineAxis 0 e 1 (wallAxis 0 e) = 0 at hAt
  rw [wallComplexAffineAxis_apply, if_pos rfl] at hAt
  exact one_ne_zero hAt

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Kähler form determined by a positive Hermitian metric has
strictly positive area density on the lifted exceptional wall. -/
theorem normalizationExceptionalWallAffineLift_kahlerArea_pos (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (chartAt V a).source)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (η : V [⋀^Fin 2]→L[ℝ] ℝ) (hH : H.PosDef)
    (hAssoc : ∀ j l : Fin 3, ∀ s t : ℂ,
      η ![Pi.single j s, Pi.single l t] = (star s * H j l * t).im) :
    0 < (η.compContinuousLinearMap (fderiv ℝ (chartAt V a ∘ normalizationExceptionalWallAffineLift e) z))
      ![1, Complex.I] := by
  apply positiveOnComplexLines_holomorphicCurve_area (hermitianCoordinateTwoForm_positiveOnComplexLines H η hH hAssoc)
    (normalizationExceptionalWallAffineLift_chart_analyticAt e a z hz).differentiableAt
    (normalizationExceptionalWallAffineLift_chart_fderiv_one_ne_zero e a z hz)

/-- The area density of a two-form along the lifted exceptional wall. -/
def normalizationExceptionalWallAreaDensity (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (e : Fin 2) (z : ℂ) : ℝ :=
  normalizationWallAreaDensity normalizationExceptionalWallAffineLift η e z

theorem normalizationExceptionalWallAreaDensity_eq_chart (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η i x = (η j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (chartAt V a).source) :
    let u := chartAt V a ∘ normalizationExceptionalWallAffineLift e
    normalizationExceptionalWallAreaDensity η e z =
      (η a (u z)).compContinuousLinearMap (fderiv ℝ u z) ![1, Complex.I] :=
  normalizationWallAreaDensity_eq_chart normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt η hForm e a z hz

theorem normalizationExceptionalWallAreaDensity_continuous (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hCont : ∀ i : Z, ContinuousOn (η i) (chartAt V i).target)
    (hForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η i x = (η j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (e : Fin 2) : Continuous (normalizationExceptionalWallAreaDensity η e) :=
  normalizationWallAreaDensity_continuous normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt η hCont hForm e

theorem normalizationExceptionalWall_unitDisk_kahlerArea_pos
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ)
    (hCont : ∀ i : Z, ContinuousOn (η i) (chartAt V i).target)
    (hPos : ∀ i : Z, ∀ x ∈ (chartAt V i).target, PositiveOnComplexLines (η i x))
    (hForm : ∀ i j : Z, ∀ x ∈ ((chartAt V i).symm.trans (chartAt V j)).source,
      η i x = (η j (((chartAt V i).symm.trans (chartAt V j)) x)).compContinuousLinearMap
        ((fderiv ℂ ((chartAt V i).symm.trans (chartAt V j)) x).restrictScalars ℝ))
    (e : Fin 2) : 0 < ∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallAreaDensity η e z :=
  normalizationWall_unitDisk_kahlerArea_pos normalizationExceptionalWallAffineLift
    normalizationExceptionalWallAffineLift_chart_analyticAt
    normalizationExceptionalWallAffineLift_chart_fderiv_one_ne_zero η hCont hPos hForm e

end

end Uniruledness.AbelianCover
