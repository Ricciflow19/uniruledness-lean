import Uniruledness.AbelianCover.NormalizationExceptionalWallTangentTransition
import Uniruledness.AbelianCover.NormalizationProjectionCanonicalCube

/-!
# Restricting a canonical cube density to the lifted exceptional wall
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationWallCube_charted : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace

local instance normalizationWallCube_complexAnalytic : IsManifold (𝓘(ℂ, V)) ω Z :=
  normalizationComplexPoints_isManifold

/-- The restriction of the atlas reference density to the two wall
parameters in the projection coframes. -/
def normalizationExceptionalWallCanonicalCubeDensity (q : Z → V → ℝ) (e : Fin 2) (z : ℂ) : ℝ :=
  normalizationProjectionCanonicalCubeDensity q (wallChart 0 e) (normalizationExceptionalWallAffineLift e z)

private theorem wallProjection_analyticAt_det_ne_zero (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (chartAt V a).source) :
    let c := chartAt V a
    let x := normalizationExceptionalWallAffineLift e z
    let F := normalizationProjectionInVertex (wallChart 0 e) ∘ c.symm
    AnalyticAt ℂ F (c x) ∧ (complexChartTransitionMatrix F (c x)).det ≠ 0 :=
  normalizationProjectionInVertex_chart_analyticAt_det_ne_zero
    (wallChart 0 e) a (normalizationExceptionalWallAffineLift e z) hz
    (normalizationExceptionalWallAffineLift_unramified e z) (wallComplexAffineAxis 0 e z)
    (normalizationExceptionalWallAffineLift_projection e z)

/-- The affine wall parameter is holomorphic in any atlas chart containing its image. -/
theorem normalizationExceptionalWallAffineLift_chart_analyticAt (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (chartAt V a).source) :
    AnalyticAt ℂ (chartAt V a ∘ normalizationExceptionalWallAffineLift e) z := by
  have hL := (normalizationExceptionalWallAffineLift_contMDiff e) z
  have hInModel : z ∈ (chartAt ℂ z).source := mem_chart_source ℂ z
  have hModel := (contMDiffAt_iff_of_mem_source hInModel hz).mp hL |>.2
  apply ContDiffAt.analyticAt
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
    Set.range_id, contDiffWithinAt_univ, id_eq] using hModel

private theorem wallDensity_eventuallyEq_chart (q : Z → V → ℝ)
    (hFrame : ∀ a b : Z, ∀ x ∈ (chartAt V a).source, x ∈ (chartAt V b).source →
      q a (chartAt V a x) = q b (chartAt V b x) * Complex.normSq
        (((complexChartTransitionMatrix ((chartAt V a).symm.trans (chartAt V b)) (chartAt V a x)).det⁻¹) ^ 3))
    (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (chartAt V a).source) :
    normalizationExceptionalWallCanonicalCubeDensity q e =ᶠ[𝓝 z] fun w =>
      canonicalCubeProjectionDensity (chartAt V a) (q a) (normalizationProjectionInVertex (wallChart 0 e))
        (normalizationExceptionalWallAffineLift e w) := by
  let L := normalizationExceptionalWallAffineLift e
  filter_upwards [L.continuous.continuousAt.eventually ((chartAt V a).open_source.eventually_mem hz)] with w hw
  exact normalizationProjectionCanonicalCubeDensity_eq_chart q hFrame (wallChart 0 e) a (L w) hw
    (wallProjection_analyticAt_det_ne_zero e a w hw).1.differentiableAt

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A twice differentiable compatible reference density remains twice
differentiable on the two complex affine pieces of the lifted wall. -/
theorem normalizationExceptionalWallCanonicalCubeDensity_contDiff
    (q : Z → V → ℝ)
    (hq : ∀ a : Z, ContDiffOn ℝ 2 (q a) (chartAt V a).target)
    (hFrame : ∀ a b : Z, ∀ x ∈ (chartAt V a).source, x ∈ (chartAt V b).source →
      q a (chartAt V a x) = q b (chartAt V b x) * Complex.normSq
        (((complexChartTransitionMatrix ((chartAt V a).symm.trans (chartAt V b)) (chartAt V a x)).det⁻¹) ^ 3))
    (e : Fin 2) : ContDiff ℝ 2 (normalizationExceptionalWallCanonicalCubeDensity q e) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let L := normalizationExceptionalWallAffineLift e
  let a := L z
  let c := chartAt V a
  let F := normalizationProjectionInVertex (wallChart 0 e)
  have hSource : L z ∈ c.source := mem_chart_source V a
  have hF := (wallProjection_analyticAt_det_ne_zero e a z hSource).1
  have hLAnalytic := normalizationExceptionalWallAffineLift_chart_analyticAt e a z hSource
  have hqAt := (hq a).contDiffAt (c.open_target.mem_nhds (c.map_source hSource))
  have hLocal := canonicalCubeProjectionDensity_contDiffAt_along c (q a) F hLAnalytic hqAt hF
  exact hLocal.congr_of_eventuallyEq (wallDensity_eventuallyEq_chart q hFrame e a z hSource)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A positive atlas reference density is positive in each wall projection coframe. -/
theorem normalizationExceptionalWallCanonicalCubeDensity_pos (q : Z → V → ℝ)
    (hqPos : ∀ a : Z, ∀ y ∈ (chartAt V a).target, 0 < q a y) (e : Fin 2) (z : ℂ) :
    0 < normalizationExceptionalWallCanonicalCubeDensity q e z := by
  let x := normalizationExceptionalWallAffineLift e z
  let c := chartAt V x
  have hx : x ∈ c.source := mem_chart_source V x
  have hDet := (wallProjection_analyticAt_det_ne_zero e x z hx).2
  exact mul_pos (hqPos x _ (c.map_source hx)) (Complex.normSq_pos.mpr (pow_ne_zero 3 hDet))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transition of the actual projection coframes along the wall
is the cube of the Jacobian `-z⁻¹`. -/
theorem normalizationExceptionalWallCanonicalCubeDensity_change (q : Z → V → ℝ)
    (z : ℂ) (hz : z ≠ 0) :
    normalizationExceptionalWallCanonicalCubeDensity q 1 z⁻¹ =
      normalizationExceptionalWallCanonicalCubeDensity q 0 z * Complex.normSq ((-z⁻¹) ^ 3) := by
  let x := normalizationExceptionalWallAffineLift 0 z
  let c := chartAt V x
  let F := normalizationProjectionInVertex 4
  let G := normalizationProjectionInVertex 5
  have hx : x ∈ c.source := mem_chart_source V x
  have hAt : F x = (![0, 0, z] : V) := by
    change toricComplexVertexChart 4 (normalizationComplexProjection x) = _
    rw [normalizationExceptionalWallAffineLift_projection, exceptionalWallBase_left,
      toricComplexVertexChart_apply_vertexMap]
  have hF : DifferentiableAt ℂ (F ∘ c.symm) (c x) :=
    (wallProjection_analyticAt_det_ne_zero 0 x z hx).1.differentiableAt
  have hT : DifferentiableAt ℂ toricExceptionalWallTransition (F x) := by
    rw [hAt]
    exact (toricExceptionalWallTransition_hasFDerivAt z hz).differentiableAt
  have h := canonicalCubeProjectionDensity_comp c (q x) (F := F) (G := G) (x := x) hx
    (normalizationExceptionalWall_projectionCoordinates_eventuallyEq z hz) hF hT
  rw [hAt, complexChartTransitionMatrix_det_eq_fderiv_det, toricExceptionalWallTransition_det z hz] at h
  change normalizationProjectionCanonicalCubeDensity q 5 (normalizationExceptionalWallAffineLift 1 z⁻¹) = _
  rw [← normalizationExceptionalWallAffineLift_inv z hz]
  exact h

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Curvature computed in a wall projection coframe is the pullback
of the ambient canonical cube curvature along the holomorphic wall parameter. -/
theorem normalizationExceptionalWallCanonicalCubeDensity_curvature_pullback
    (q : Z → V → ℝ)
    (hq : ∀ a : Z, ContDiffOn ℝ 2 (q a) (chartAt V a).target)
    (hqPos : ∀ a : Z, ∀ y ∈ (chartAt V a).target, 0 < q a y)
    (hFrame : ∀ a b : Z, ∀ x ∈ (chartAt V a).source, x ∈ (chartAt V b).source →
      q a (chartAt V a x) = q b (chartAt V b x) * Complex.normSq
        (((complexChartTransitionMatrix ((chartAt V a).symm.trans (chartAt V b)) (chartAt V a x)).det⁻¹) ^ 3))
    (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationExceptionalWallAffineLift e z ∈ (chartAt V a).source) :
    let u := chartAt V a ∘ normalizationExceptionalWallAffineLift e
    extDeriv (complexPotentialOneForm
      (fun w => Real.log (normalizationExceptionalWallCanonicalCubeDensity q e w))) z =
      (extDeriv (complexPotentialOneForm (fun y => Real.log (q a y))) (u z)).compContinuousLinearMap
        (fderiv ℝ u z) := by
  let c := chartAt V a
  let L := normalizationExceptionalWallAffineLift e
  let u := c ∘ L
  let F := normalizationProjectionInVertex (wallChart 0 e)
  let J (y : V) := (complexChartTransitionMatrix (F ∘ c.symm) y).det ^ 3
  have hU : AnalyticAt ℂ u z := normalizationExceptionalWallAffineLift_chart_analyticAt e a z hz
  have ⟨hF, hDet⟩ := wallProjection_analyticAt_det_ne_zero e a z hz
  have hJBase : AnalyticAt ℂ J (u z) := (complexChartTransitionMatrix_det_analyticAt hF).pow 3
  have hJ : AnalyticAt ℂ (J ∘ u) z := hJBase.comp hU
  have hJ₀ : J (u z) ≠ 0 := pow_ne_zero 3 hDet
  have hTgt : u z ∈ c.target := c.map_source hz
  have hqAt := (hq a).contDiffAt (c.open_target.mem_nhds hTgt)
  have hqP := hqPos a (u z) hTgt
  have huR : ContDiffAt ℝ 2 u z := (hU.contDiffAt : ContDiffAt ℂ 2 u z).restrict_scalars ℝ
  have hNear := (wallDensity_eventuallyEq_chart q hFrame e a z hz).mono fun w hw => congrArg Real.log hw
  change (fun w => Real.log (normalizationExceptionalWallCanonicalCubeDensity q e w)) =ᶠ[𝓝 z]
      (fun w => Real.log (q a (u w) * Complex.normSq (J (u w)))) at hNear
  have hForms : complexPotentialOneForm
      (fun w => Real.log (normalizationExceptionalWallCanonicalCubeDensity q e w)) =ᶠ[𝓝 z]
      complexPotentialOneForm (fun w => Real.log (q a (u w) * Complex.normSq (J (u w)))) := by
    filter_upwards [hNear.fderiv (𝕜 := ℝ)] with w hw
    simp only [complexPotentialOneForm, hw]
  rw [hForms.extDeriv_eq]
  exact (hermitianCurvature_eq_of_holomorphic_frame_change
    (m := q a ∘ u) (g := J ∘ u) (hqAt.comp z huR) hqP hJ hJ₀).trans
      (extDeriv_complexPotentialOneForm_comp_of_holomorphic (hqAt.log hqP.ne') hU)

end

end Uniruledness.AbelianCover
