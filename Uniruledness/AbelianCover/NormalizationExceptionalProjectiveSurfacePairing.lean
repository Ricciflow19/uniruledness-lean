import Uniruledness.AbelianCover.FiniteAtlasFullMeasureChartIntegral
import Uniruledness.AbelianCover.NormalizationExceptionalDiagonalCurvaturePairing
import Uniruledness.AbelianCover.ToricProjectiveCurvatureCoordinates
import Uniruledness.AbelianCover.ToricProjectiveVolumeIntegral
import Uniruledness.AbelianCover.ToricRayZeroFullMeasureChart

/-!
# The normalized self-intersection of P on each exceptional surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry ContinuousAlternatingMap MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

local instance projectivePairingBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance projectivePairingBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ
local instance projectivePairingBoundaryCompact : CompactSpace toricRayZeroComplexPoints := toricRayZeroComplexPoints_compactSpace

private abbrev B := toricRayZeroComplexPoints
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev G := ULift CoverCharacter
private abbrev N := toricRayZeroProjectiveNormSq
private abbrev b := toricProjectiveRealBasis
private abbrev chart := toricRayZeroFullMeasureChart
private abbrev θ (x : X) := coordinateTwoFormPower (hermitianLineCurvature (fun y => (N y)⁻¹) x) 2

private theorem thetaIntegral : (∫ x : X, θ x b) = (4 * Real.pi) ^ 2 := by
  simp_rw [toricRayZeroProjectiveCurvature_square, div_eq_mul_inv]
  rw [integral_const_mul]
  have h (x : X) : ((N x) ^ 3)⁻¹ = (N x) ^ (-(3 : ℝ)) := by
    rw [Real.rpow_neg (toricRayZeroProjectiveNormSq_pos x).le]
    exact congrArg Inv.inv (Real.rpow_natCast (N x) 3).symm
  simp_rw [h, toricRayZeroProjectiveNormSq]
  rw [complex_two_integral_projective_density]
  ring

private theorem thetaIntegrable : Integrable (fun x : X => θ x b) := by
  by_contra h
  have hEq := thetaIntegral
  rw [integral_undef h] at hEq
  exact (pow_pos (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos) _).ne' hEq.symm

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

private abbrev d (i : F.indices) := (F.data i).restrictionChart
private abbrev w (i : F.indices) := R.boundarySheetWeight a i.val
private abbrev k (i : F.indices) := (F.data i).index

set_option maxHeartbeats 2500000 in
private theorem transition_to_big (i : F.indices) (x : X) (hx : x ∈ ((d F i).symm.trans chart).source) :
    AnalyticAt ℂ ((d F i).symm.trans chart) x :=
  toricRayZeroTangentChart_transition_analyticAt _ _ _ _ (F.data i).facet_eq (by decide : chartFacet 6 0 = 0) x
    ⟨hx.1.1, hx.2⟩

set_option maxHeartbeats 2500000 in
private theorem transition_from_big (i : F.indices) (x : X) (hx : x ∈ (chart.symm.trans (d F i)).source) :
    AnalyticAt ℂ (chart.symm.trans (d F i)) x :=
  toricRayZeroTangentChart_transition_analyticAt _ _ _ _ (by decide : chartFacet 6 0 = 0) (F.data i).facet_eq x
    ⟨hx.1, hx.2.1⟩

private def extendedChart : F.indices ⊕ Unit → OpenPartialHomeomorph B X := Sum.elim (d F) (fun _ => chart)

private def extendedNormal : F.indices ⊕ Unit → Fin 3 := Sum.elim (k F) (fun _ => 0)

private def extendedVertex (i : F.indices ⊕ Unit) :
    ToricVertexChartData (F.extendedChart i) (Subtype.val : B → toricComplexPoints) :=
  match i with
  | .inl i => F.sheetVertexData i
  | .inr _ => ⟨6, fun x => (rayZeroNormalProductEquiv 0).symm (x, 0),
      fun x _ => by
        let L := (rayZeroNormalProductEquiv 0).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ X ℂ)
        exact L.analyticAt x,
      fun _ _ => rfl⟩

private theorem extendedVertex_facet (i : F.indices ⊕ Unit) :
    chartFacet (F.extendedVertex i).vertex (F.extendedNormal i) = 0 := by
  cases i with
  | inl i => exact (F.data i).facet_eq
  | inr i => exact (show chartFacet (6 : MaximalChart) (0 : Fin 3) = 0 by decide)

private theorem extendedVertex_coordinates (i : F.indices ⊕ Unit) (x : X) :
    (F.extendedVertex i).coordinates x = (rayZeroNormalProductEquiv (F.extendedNormal i)).symm (x, 0) := by
  cases i <;> rfl

private theorem extended_transition (i j : F.indices ⊕ Unit) (x : X)
    (hx : x ∈ ((F.extendedChart i).symm.trans (F.extendedChart j)).source) :
    AnalyticAt ℂ ((F.extendedChart i).symm.trans (F.extendedChart j)) x := by
  cases i with
  | inl i => cases j with
    | inl j => exact F.transition_analyticAt i j x hx
    | inr j => exact F.transition_to_big i x hx
  | inr i => cases j with
    | inl j => exact F.transition_from_big j x hx
    | inr j => exact toricRayZeroTangentChart_transition_analyticAt 6 6 0 0 (by decide) (by decide) x hx

private theorem weight_big_continuousOn (j : F.indices) :
    ContinuousOn (fun x => w F j (chart.symm x)) chart.target := by
  apply chart.open_target.continuousOn_iff.mpr
  intro x hx
  obtain ⟨i, hi⟩ := F.cover (chart.symm x)
  let T := chart.symm.trans (d F i)
  have hT : x ∈ T.source := ⟨hx, hi⟩
  have hY : T x ∈ (d F i).target := (T.map_source hT).1
  have hComp := (((F.weight_smooth i j).continuousOn.continuousAt
    ((d F i).open_target.mem_nhds hY)).comp ((F.transition_from_big i x hT).continuousAt))
  apply hComp.congr
  filter_upwards [T.open_source.eventually_mem hT] with y hy
  exact congrArg (w F j) ((d F i).left_inv hy.2)

private theorem weight_big_integrableOn (i : F.indices) :
    IntegrableOn (fun x => w F i (chart.symm x) * θ x b) chart.target := by
  have hw (q : B) : w F i q ∈ Icc (0 : ℝ) 1 := by
    have hPos (j : F.indices) : 0 ≤ w F j q := R.weight_nonneg j.val _
    exact ⟨hPos i, by
      rw [← F.weight_sum q]
      exact Finset.single_le_sum (fun j _ => hPos j) (Finset.mem_univ _)⟩
  have hθ : Integrable (fun x : X => θ x b) (volume.restrict chart.target) := thetaIntegrable.integrableOn
  change Integrable (fun x : X => w F i (chart.symm x) * θ x b) (volume.restrict chart.target)
  refine Integrable.mono' (f := fun x : X => w F i (chart.symm x) * θ x b) hθ ?_ ?_
  · have hW : AEStronglyMeasurable (fun x => w F i (chart.symm x)) (volume.restrict chart.target) :=
      (F.weight_big_continuousOn i).aestronglyMeasurable chart.open_target.measurableSet
    have hT : AEStronglyMeasurable (fun x : X => θ x b) (volume.restrict chart.target) :=
      thetaIntegrable.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    exact hW.mul hT
  · filter_upwards with x
    have h := hw (chart.symm x)
    have hNonneg : 0 ≤ θ x b := by
      rw [toricRayZeroProjectiveCurvature_square]
      exact div_nonneg (by norm_num) (pow_nonneg (toricRayZeroProjectiveNormSq_pos x).le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1, abs_of_nonneg hNonneg]
    exact mul_le_of_le_one_left hNonneg h.2

/-- Curvature of the projective hyperplane metric in the adapted sheet charts. -/
def projectiveCurvature : closedChartTwoForms (d F) (holomorphicAtlasDerivative (d F)) :=
  let D := boundaryDivisor 2
  let g := ToricVertexChartData.transition F.sheetVertexData D
  let h := ToricVertexChartData.transition_analyticAt_ne_zero F.sheetVertexData D
  let m := toricRayZeroProjectiveMetricInCharts F.sheetVertexData (k F) (fun i => (F.data i).facet_eq)
    (fun _ _ => rfl)
  chartHermitianLineMetricCurvature (d F) (holomorphicAtlasDerivative (d F)) g F.transition_analyticAt
    (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (h i j x hx).1) (fun i j x hx => (h i j x hx).2) m

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projected class P is represented by the projective curvature form. -/
theorem boundaryP_eq_mk_projectiveCurvature :
    F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩) = Submodule.Quotient.mk F.projectiveCurvature := by
  let D := boundaryDivisor 2
  let g := ToricVertexChartData.transition F.sheetVertexData D
  let h := ToricVertexChartData.transition_analyticAt_ne_zero F.sheetVertexData D
  let m := toricRayZeroProjectiveMetricInCharts F.sheetVertexData (k F) (fun i => (F.data i).facet_eq)
    (fun _ _ => rfl)
  have hBasis : liftCoordinates ⟨1, 0, 0⟩ = D := by funext i; fin_cases i <;> rfl
  rw [hBasis, F.boundaryDeRhamTwo_eq_curvature D]
  exact chartHermitianLineMetric_curvatureClass_eq (d F) (holomorphicAtlasDerivative (d F)) g F.transition_analyticAt
    (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (h i j x hx).1) (fun i j x hx => (h i j x hx).2) (F.boundaryMetric D) m

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every projected exceptional sheet has the same P-square pairing,
computed by the projective curvature density in the full-measure chart. -/
theorem surfacePairing_boundaryP_squared :
    F.surfacePairing b (F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩))
      (F.boundaryDeRhamTwo (liftCoordinates ⟨1, 0, 0⟩)) = (4 * Real.pi) ^ 2 := by
  let D := boundaryDivisor 2
  let Ω := F.projectiveCurvature
  rw [F.boundaryP_eq_mk_projectiveCurvature, surfacePairing, atlasSurfaceCurvaturePairing_mk]
  let C := F.extendedChart
  let g' := ToricVertexChartData.transition F.extendedVertex D
  let h' := ToricVertexChartData.transition_analyticAt_ne_zero F.extendedVertex D
  let m' := toricRayZeroProjectiveMetricInCharts F.extendedVertex F.extendedNormal F.extendedVertex_facet
    F.extendedVertex_coordinates
  let Ω' := chartHermitianLineMetricCurvature C (holomorphicAtlasDerivative C) g' F.extended_transition
    (fun i j x hx => (F.extended_transition i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (h' i j x hx).1) (fun i j x hx => (h' i j x hx).2) m'
  let A (i : F.indices) (x : X) := fderiv ℂ ((d F i).symm.trans chart) x
  have hForm (i : F.indices) (x : X) (hx : x ∈ ((d F i).symm.trans chart).source) :
      θ x = (θ (((d F i).symm.trans chart) x)).compContinuousLinearMap ((A i x).restrictScalars ℝ) := by
    have hCompat := smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible Ω') (.inl i) (.inr ()) x hx
    change hermitianLineCurvature (fun y => (N y)⁻¹) x =
      (hermitianLineCurvature (fun y => (N y)⁻¹) (((d F i).symm.trans chart) x)).compContinuousLinearMap
        ((A i x).restrictScalars ℝ) at hCompat
    unfold θ
    rw [hCompat, coordinateTwoFormPower_pullback]
  have hInt := finiteAtlasTopFormIntegral_eq_of_fullMeasureChart (μ := volume) b (d F) chart A (w F)
    (fun _ => θ) θ F.weight_sum (fun i => (subset_tsupport _).trans (F.weight_support i))
    (fun i => (F.data i).ae_restrictionChart_symm_mem_fullMeasureChart)
    (fun i x hx => (F.transition_to_big i x hx).differentiableAt.hasFDerivAt)
    hForm F.weight_big_integrableOn
  change _ = _
  rw [toricRayZeroFullMeasureChart_target, setIntegral_univ] at hInt
  exact hInt.trans thetaIntegral

end ExceptionalSheetBoundaryAtlas

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

/-- Dividing by the three curvature normalizations, the diagonal pairing
with the canonical cube gives intersection number six on each sheet. -/
theorem canonicalCubeMixedCurvaturePairing_exceptional_diagonal_normalized (k : Fin 3)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (R.analyticChart i).chart.source,
        toricKummerCoverMap ℂ (hBranchRatio ℂ) (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) (a : G) :
    let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
    R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k b) C (R.curvatureClass a) (R.curvatureClass a) /
      (-4 * Real.pi) ^ 3 = 6 := by
  obtain ⟨F, hF⟩ := R.canonicalCubeMixedCurvaturePairing_exceptional_diagonal k b hAdapted a
  dsimp only
  rw [hF, F.surfacePairing_boundaryP_squared]
  field_simp [Real.pi_ne_zero]

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
