import Uniruledness.AbelianCover.AtlasDeRhamMixedCurvaturePairing
import Uniruledness.AbelianCover.AtlasSurfaceCurvaturePairing
import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryCurvature
import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryIntegral

/-!
# Triple pairings with the full exception divisor and mixed pairings on its sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry ContinuousAlternatingMap MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ
local instance : CompactSpace toricRayZeroComplexPoints := toricRayZeroComplexPoints_compactSpace

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev G := ULift CoverCharacter
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

private abbrev d (i : F.indices) := (F.data i).restrictionChart
private abbrev E := holomorphicAtlasDerivative (d F)

private theorem surface_transition (i j : F.indices) (x : X)
    (hx : x ∈ ((d F i).symm.trans (d F j)).source) : ContDiffAt ℂ 2 ((d F i).symm.trans (d F j)) x :=
  (F.transition_analyticAt i j x hx).contDiffAt

/-- The mixed pairing of two real degree-two classes on a projected exceptional sheet. -/
def surfacePairing (v : Module.Basis (Fin 4) ℝ X) (D H : AtlasDeRhamTwo (d F) (E F)) : ℝ :=
  atlasSurfaceCurvaturePairing (μ := volume) v (fun i : F.indices => R.boundarySheetWeight a i.val)
    F.weight_sum F.weight_support (fun i j => (F.weight_smooth i j).of_le (by simp)) F.surface_transition
    (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt) D H

/-- Linearity of the pairing on the sheet in its first argument. -/
def surfacePairingLinear (v : Module.Basis (Fin 4) ℝ X) (H : AtlasDeRhamTwo (d F) (E F)) :
    AtlasDeRhamTwo (d F) (E F) →ₗ[ℝ] ℝ :=
  atlasSurfaceCurvaturePairingLinear (μ := volume) v (fun i : F.indices => R.boundarySheetWeight a i.val)
    F.weight_sum F.weight_support (fun i j => (F.weight_smooth i j).of_le (by simp)) F.surface_transition
    (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt) H

theorem surfacePairing_comm (v : Module.Basis (Fin 4) ℝ X) (D H : AtlasDeRhamTwo (d F) (E F)) :
    F.surfacePairing v D H = F.surfacePairing v H D :=
  atlasSurfaceCurvaturePairing_comm (μ := volume) v (fun i : F.indices => R.boundarySheetWeight a i.val)
    F.weight_sum F.weight_support (fun i j => (F.weight_smooth i j).of_le (by simp)) F.surface_transition
    (fun i j x hx => (F.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt) D H

theorem surfacePairing_zero_right (v : Module.Basis (Fin 4) ℝ X) (D : AtlasDeRhamTwo (d F) (E F)) :
    F.surfacePairing v D 0 = 0 := by
  rw [F.surfacePairing_comm]
  exact (F.surfacePairingLinear v D).map_zero

private theorem ambient_transition (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

/-- Restricting the mixed product commutes with integration on a sheet. -/
theorem boundaryIntegral_mixedWedge (v : Module.Basis (Fin 4) ℝ X) (D H : closedChartTwoForms (c R) (A R)) :
    F.boundaryIntegral (closedChartTwoForms_mixedWedge D H) v =
      F.surfacePairing v (F.restrictDeRhamTwo (Submodule.Quotient.mk D))
        (F.restrictDeRhamTwo (Submodule.Quotient.mk H)) := by
  let f (q : toricRayZeroComplexPoints) := ((R.sheetHomeomorph a).symm q).val
  let restrict := linearChartRestrictionClosedTwoForms (f := f) Subtype.val F.tangentInclusion
    F.tangentInclusion_in_chart ambient_transition F.transition_analyticAt
  change _ = atlasSurfaceCurvatureIntegral (μ := volume) v
    (fun i : F.indices => R.boundarySheetWeight a i.val) (restrict D) (restrict H)
  unfold boundaryIntegral atlasSurfaceCurvatureIntegral
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (d F i).open_target.measurableSet
  intro x _
  let L := (F.tangentInclusion i).restrictScalars ℝ
  let y := F.tangentInclusion i x
  let w := R.boundarySheetWeight a i.val ((d F i).symm x)
  change w * ((coordinateWedgeTwo (D.val i.val y) (coordinateTwoFormPower (H.val i.val y) 1)).compContinuousLinearMap L) v =
    w * coordinateWedgeTwo ((D.val i.val y).compContinuousLinearMap L)
      (coordinateTwoFormPower ((H.val i.val y).compContinuousLinearMap L) 1) v
  rw [coordinateTwoFormPower_pullback, coordinateWedgeTwo_pullback]

end ExceptionalSheetBoundaryAtlas

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private theorem ambient_transition (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

/-- The mixed triple pairing computed in the adapted normalization atlas. -/
def adaptedMixedCurvaturePairing (b : Module.Basis (Fin 6) ℝ V) (C D H : AtlasDeRhamTwo (c R) (A R)) : ℝ :=
  atlasDeRhamTwoMixedCurvaturePairing (μ := volume) b (c R) (A R) R.weight R.weight_sum R.weight_support
    (fun i j => (R.weight_smooth i j).of_le (by simp)) (fun i j x hx => (R.ambient_transition i j x hx).contDiffAt)
    (fun i j x hx => (R.ambient_transition i j x hx).differentiableAt.hasFDerivAt) C D H

/-- The adapted mixed triple pairing is real-linear in the middle class. -/
def adaptedMixedCurvaturePairingLinear (b : Module.Basis (Fin 6) ℝ V) (C H : AtlasDeRhamTwo (c R) (A R)) :
    AtlasDeRhamTwo (c R) (A R) →ₗ[ℝ] ℝ :=
  atlasDeRhamTwoMixedCurvaturePairingLinear (μ := volume) b (c R) (A R) R.weight R.weight_sum R.weight_support
    (fun i j => (R.weight_smooth i j).of_le (by simp)) (fun i j x hx => (R.ambient_transition i j x hx).contDiffAt)
    (fun i j x hx => (R.ambient_transition i j x hx).differentiableAt.hasFDerivAt) C H

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Interchanging the first two classes preserves the mixed triple pairing. -/
theorem adaptedMixedCurvaturePairing_swap_first (b : Module.Basis (Fin 6) ℝ V) (C D H : AtlasDeRhamTwo (c R) (A R)) :
    R.adaptedMixedCurvaturePairing b C D H = R.adaptedMixedCurvaturePairing b D C H := by
  refine Quotient.inductionOn C fun e => Quotient.inductionOn D fun d => Quotient.inductionOn H fun h => ?_
  change R.adaptedMixedCurvaturePairing b (Submodule.Quotient.mk e) (Submodule.Quotient.mk d) (Submodule.Quotient.mk h) =
    R.adaptedMixedCurvaturePairing b (Submodule.Quotient.mk d) (Submodule.Quotient.mk e) (Submodule.Quotient.mk h)
  unfold adaptedMixedCurvaturePairing
  rw [atlasDeRhamTwoMixedCurvaturePairing_mk, atlasDeRhamTwoMixedCurvaturePairing_mk]
  unfold atlasMixedCurvatureIntegral
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_congr_fun (c R i).open_target.measurableSet
  intro x _
  exact congrArg (fun T : V [⋀^Fin 6]→L[ℝ] ℝ => R.weight i ((c R i).symm x) * T b)
    (coordinateWedgeTwo_swap b (e.val i x) (d.val i x) (coordinateTwoFormPower (h.val i x) 1))

theorem adaptedMixedCurvaturePairing_off_diagonal (b : Module.Basis (Fin 6) ℝ V)
    (C : AtlasDeRhamTwo (c R) (A R)) {g h : G} (hne : g ≠ h) :
    R.adaptedMixedCurvaturePairing b C (R.curvatureClass g) (R.curvatureClass h) = 0 := by
  refine Quotient.inductionOn C fun e => ?_
  exact R.mixedPairing_eq_zero (μ := volume) b e hne

private def boundaryPreimageClosedForm : closedChartTwoForms (c R) (A R) :=
  chartHermitianLineMetricCurvature (c R) (A R) R.boundaryPreimageTransition R.ambient_transition
    (fun i j x hx => (R.ambient_transition i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).1)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).2) R.boundaryPreimageMetric

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cohomological triple product with the full exceptional line is
(-4π) times the sum of the mixed curvature pairings on its sheets. -/
theorem adaptedMixedCurvaturePairing_boundaryPreimage
    (k : Fin 3) (v : Module.Basis (Fin 4) ℝ X)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (D H : AtlasDeRhamTwo (c R) (A R)) :
    ∃ F : ∀ a : G, ExceptionalSheetBoundaryAtlas R a,
      R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k v) R.boundaryPreimageCurvatureClass D H =
      (∑ a : G, (F a).surfacePairing v ((F a).restrictDeRhamTwo D) ((F a).restrictDeRhamTwo H)) * (-4 * Real.pi) := by
  refine Quotient.inductionOn D fun d => Quotient.inductionOn H fun e => ?_
  let β := closedChartTwoForms_mixedWedge d e
  let b := rayZeroNormalRealBasis k v
  obtain ⟨F, hIntegral⟩ := R.exceptionalRestrictionIntegral_eq_sum_boundaryIntegral β k v hAdapted
    (closedChartTwoForms_mixedWedge_closed d e)
  refine ⟨F, ?_⟩
  change R.adaptedMixedCurvaturePairing b (Submodule.Quotient.mk R.boundaryPreimageClosedForm)
      (Submodule.Quotient.mk d) (Submodule.Quotient.mk e) = _
  unfold adaptedMixedCurvaturePairing
  rw [atlasDeRhamTwoMixedCurvaturePairing_mk]
  change (∑ i, ∫ y in (c R i).target, R.weight i ((c R i).symm y) * coordinateWedgeTwo
    (hermitianLineCurvature (R.boundaryPreimageMetric.density i) y) (β.val i y) b) = _
  have hS (W : V [⋀^Fin 2]→L[ℝ] ℝ) (T : V [⋀^Fin 4]→L[ℝ] ℝ) (t : ℝ) :
      coordinateWedgeTwo W (t • T) = t • coordinateWedgeTwo W T := (coordinateWedgeTwoLinearRight W).map_smul t T
  simp only [hS, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hIntegral
  rw [hIntegral]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact (F a).boundaryIntegral_mixedWedge v d e

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
