import Uniruledness.AbelianCover.NormalizationCoordinateWallLift
import Uniruledness.AbelianCover.WallComplexAffineCoordinates
import Uniruledness.AppendixA.WallCurveProper

/-!
# Inversion gluing for the complex affine wall parameters
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reciprocal parameters describe the same complex point in the two affine wall charts. -/
theorem toricWallAffineParametrization_inv (w : WallIndex) (z : ℂ) (hz : z ≠ 0) :
    toricWallAffineParametrization w 0 z = toricWallAffineParametrization w 1 z⁻¹ := by
  apply Subtype.ext
  apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
  apply Subtype.ext
  change complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap (wallChart w 0)
    (wallComplexAffineAxis w 0 z)).val =
      complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap (wallChart w 1)
        (wallComplexAffineAxis w 1 z⁻¹)).val
  let fromLeft := Spec.map (CommRingCat.ofHom (Polynomial.aeval z : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)
  let fromRight := Spec.map (CommRingCat.ofHom (Polynomial.aeval z⁻¹ : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)
  let j := wallCurveInclusion ℂ w
  let g := toricProjectiveEmbedding ℂ
  have hEval : (fromLeft ≫ wallAffineChart ℂ w 0) ≫ j = (fromRight ≫ wallAffineChart ℂ w 1) ≫ j :=
    congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ wallCurve ℂ w => f ≫ j) (wallAffineChart_eval_inv ℂ z hz w)
  have hAxis :
      complexAffinePoint (wallComplexAffineAxis w 0 z) ≫ hBranchPolynomialChart ℂ (wallChart w 0) =
        complexAffinePoint (wallComplexAffineAxis w 1 z⁻¹) ≫ hBranchPolynomialChart ℂ (wallChart w 1) := by
    calc
      _ = fromLeft ≫ wallAffineChart ℂ w 0 ≫ j := (wallComplexAffineAxis_schemePoint w 0 z).symm
      _ = (fromLeft ≫ wallAffineChart ℂ w 0) ≫ j := (Category.assoc _ _ _).symm
      _ = (fromRight ≫ wallAffineChart ℂ w 1) ≫ j := hEval
      _ = fromRight ≫ wallAffineChart ℂ w 1 ≫ j := Category.assoc _ _ _
      _ = _ := wallComplexAffineAxis_schemePoint w 1 z⁻¹
  exact (toricComplexVertexMap_schemePoint (wallChart w 0) (wallComplexAffineAxis w 0 z)).symm.trans
    ((congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ toricScheme ℂ => f ≫ g) hAxis).trans
      (toricComplexVertexMap_schemePoint (wallChart w 1) (wallComplexAffineAxis w 1 z⁻¹)))

theorem normalizationQWallAffineLift_inv (z : ℂ) (hz : z ≠ 0) :
    normalizationQWallAffineLift 0 z = normalizationQWallAffineLift 1 z⁻¹ := by
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val (toricWallAffineParametrization_inv 9 z hz)
  · rfl

end Uniruledness.AbelianCover
