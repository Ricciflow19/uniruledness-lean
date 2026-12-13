import Uniruledness.AbelianCover.NormalizationKahlerScalarObstruction
import Uniruledness.AbelianCover.HermitianMatrixFromKahlerForm
import Uniruledness.AbelianCover.NormalizationKahlerVolumeOrientation

/-!
# The sign of the canonical-line curvature pairing on the threefold
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
local instance canonicalLinePairing_normalizationChartedSpace : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical-line curvature pairing with the square of every
Kähler form on the threefold is strictly negative. -/
theorem normalizationCanonicalLineCurvature_pairing_neg
    (η : closedChartTwoForms c A) (hJ : η ∈ realOneOneChartForms c A)
    (hp : ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x))
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c i).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c i).symm x)) (c i).target) :
    (∑ i : t, ∫ x in (c i).target, w i ((c i).symm x) *
      coordinateWedgeTwo (normalizationCanonicalLineCurvatureRepresentative.val i x)
        (coordinateTwoFormPower (η.val i x) 2) (standardHermitianRealBasis (Equiv.refl (Fin 3)))) < 0 := by
  let H (i : Z) (z : V) := hermitianMatrixFromKahlerForm (η.val i z)
  let b := rayZeroNormalRealBasis 0 toricProjectiveRealBasis
  have hPos : ∀ i x, x ∈ (c i).target → (H i x).PosDef :=
    fun i x hx => hermitianMatrixFromKahlerForm_posDef _ (hJ i x hx) (hp i x hx)
  have hAssoc : ∀ i x, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a v : ℂ,
      η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im :=
    fun i x hx => hermitianMatrixFromKahlerForm_assoc _ (hJ i x hx)
  have hDim := normalizationOneOne_finrank_eq H η hPos hAssoc
  have hK := normalizationComplexPoints_kahlerClass_of_hermitian H η hPos hAssoc
  obtain ⟨R, hAdapted⟩ := normalizationExceptionalDivisorAtlas_exists_normalRefinement
  obtain ⟨x, y, z, u, hx, hy, hz, hu, hClass⟩ :=
    R.exists_positive_kahlerChernCoordinates_of_finrank hAdapted hDim hK
  let F := normalizationCurvaturePairingLinearLeft (μ := volume) b t w hwOne hwSupp hwSmooth
    (Submodule.Quotient.mk η)
  have hCube : F normalizationCanonicalCubeCurvatureClass < 0 :=
    R.canonicalCubeCurvaturePairing_neg_of_canonicalCoordinates 0 hAdapted _ t w hwOne hwSupp hwSmooth
      x y z hx hy hz u hu hClass
  rw [normalizationCanonicalCubeCurvatureClass_eq_three_smul, map_smul, smul_eq_mul] at hCube
  have hLine : F normalizationCanonicalLineCurvatureClass < 0 :=
    neg_of_mul_neg_right hCube (by norm_num)
  have hEval (D : closedChartTwoForms c A) : F (Submodule.Quotient.mk D) =
      ∑ i : t, ∫ x in (c i).target, w i ((c i).symm x) *
        coordinateWedgeTwo (D.val i x) (coordinateTwoFormPower (η.val i x) 2) b := rfl
  change F (Submodule.Quotient.mk normalizationCanonicalLineCurvatureRepresentative) < 0 at hLine
  rw [hEval] at hLine
  rw [normalizationStandardHermitianRealBasis_eq_rayZero]
  exact hLine

end

end Uniruledness.AbelianCover
