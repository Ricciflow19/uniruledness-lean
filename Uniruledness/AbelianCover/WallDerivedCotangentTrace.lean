import Uniruledness.AbelianCover.AffineCoverCotangentCechDerivedHOne
import Uniruledness.AbelianCover.SeparatedAffineCoverIntersections
import Uniruledness.AbelianCover.WallAffineCotangentCechTrace

/-!
# Laurent trace on the wall's first algebraic cotangent cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

local instance wallDerivedTraceHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [Field K] (w : WallIndex)

private abbrev f := wallStructureMap K w
private abbrev M := schemeRelativeCotangentSheaf K (f K w)

/-- The two wall charts compute the first derived group of the actual
relative cotangent sheaf. -/
def wallAffineCotangentDerivedHOneEquiv :
    letI := schemeModuleGroundLinear K (f K w)
    ModulePresheafCechHOne (schemeCotangentPresheaf K (f K w)) (wallAffineCechOpen K w) ≃ₗ[K]
      moduleHOne (M K w) := by
  letI := schemeModuleGroundLinear K (f K w)
  letI : IsSeparated (f K w) := wallStructureMap_separated K w
  let U := wallAffineCechOpen K w
  let hA := isAffineOpen_finsetInf_of_separated (f K w) U (wallAffineCechOpen_isAffine K w)
  exact affineCoverCotangentCechDerivedHOneEquiv K (f K w) U hA (wallAffineCechOpen_iSup K w)

/-- The Laurent trace on first derived cotangent cohomology. -/
def wallDerivedCotangentTrace :
    letI := schemeModuleGroundLinear K (f K w)
    moduleHOne (M K w) →ₗ[K] K := by
  letI := schemeModuleGroundLinear K (f K w)
  exact (wallAffineCotangentCechTrace K w).comp (wallAffineCotangentDerivedHOneEquiv K w).symm.toLinearMap

theorem wallDerivedCotangentTrace_compare
    (c : ModulePresheafCechHOne (schemeCotangentPresheaf K (f K w)) (wallAffineCechOpen K w)) :
    wallDerivedCotangentTrace K w (wallAffineCotangentDerivedHOneEquiv K w c) =
      wallAffineCotangentCechTrace K w c := by
  letI := schemeModuleGroundLinear K (f K w)
  change wallAffineCotangentCechTrace K w
    ((wallAffineCotangentDerivedHOneEquiv K w).symm (wallAffineCotangentDerivedHOneEquiv K w c)) = _
  rw [LinearEquiv.symm_apply_apply]

end

end Uniruledness.AbelianCover
