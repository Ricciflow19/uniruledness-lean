import Uniruledness.AbelianCover.FiniteReciprocalCurveMapDegree
import Uniruledness.AppendixA.WallPrincipalDivisors

/-!
# Principal degree for finite maps to the geometric projective line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] (w : WallIndex)
  {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

local instance wallIntegral : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
local instance wallChartImmersion (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

/-- The parameter of the geometric projective-line wall has reciprocal
coordinates in its two affine charts. -/
theorem wallAffineChart_coordinate_inv :
    affineChartFunctionFieldMap (wallAffineChart K w 1) Polynomial.X =
      (affineChartFunctionFieldMap (wallAffineChart K w 0) Polynomial.X)⁻¹ := by
  let t := affineChartFunctionFieldMap (wallAffineChart K w 0) Polynomial.X
  let u := affineChartFunctionFieldMap (wallAffineChart K w 1) Polynomial.X
  have ht : t ≠ 0 := fun h => Polynomial.X_ne_zero
    (affineChartFunctionFieldMap_injective (wallAffineChart K w 0)
      (h.trans (map_zero (affineChartFunctionFieldMap (wallAffineChart K w 0)).hom).symm))
  change u = t⁻¹
  rw [← one_div, eq_div_iff ht]
  exact (mul_comm u t).trans (wallChartCoordinates_mul K w)

/-- A finite dominant map to the geometric projective line, with no
smoothness hypothesis on the source, has degree-zero principal divisor
for the pullback of its rational parameter. -/
theorem finiteWallCurveMap_principal_degree_zero (f : X ⟶ wallCurve K w)
    [IsFinite f] [IsDominant f] :
    AlgebraicCycle.degree (f ≫ wallStructureMap K w)
      (rationalFunctionCycle (dominantFunctionFieldMap f (wallRationalParameter K w :
        (wallCurve K w).functionField))) = 0 := by
  change AlgebraicCycle.degree (f ≫ wallStructureMap K w)
      (rationalFunctionCycle (dominantFunctionFieldMap f
        (affineChartFunctionFieldMap (wallAffineChart K w 0) Polynomial.X))) = 0
  apply finiteReciprocalCurveMap_principal_degree_zero f K (wallStructureMap K w)
    (wallAffineChart K w 0) (wallAffineChart K w 1)
  · exact wallAffineChart_comp_structureMap K w 0
  · exact wallAffineChart_comp_structureMap K w 1
  · intro y
    obtain ⟨e,p,rfl⟩ := wallAffineCharts_jointlySurjective K w y
    fin_cases e
    · exact Or.inl ⟨p,rfl⟩
    · exact Or.inr ⟨p,rfl⟩
  · exact wallAffineChart_coordinate_inv K w

end

end Uniruledness.AbelianCover
