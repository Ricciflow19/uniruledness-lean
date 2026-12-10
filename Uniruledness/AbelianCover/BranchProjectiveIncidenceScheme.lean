import Uniruledness.AbelianCover.BranchProjectiveIncidence
import Uniruledness.AppendixA.HomogeneousQuotientGrading
import Uniruledness.AppendixA.ProjectiveClosedImmersion

/-!
# The projective branch incidence scheme over an affine base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 4) R

/-- Projective three-space over the affine coefficient ring. -/
def branchProjectiveSpace : Scheme.{u} := Proj (G R)

/-- The projective incidence equations cut out a scheme over the affine base. -/
def branchIncidenceScheme (s : Fin 4 → R) : Scheme.{u} :=
  Proj (homogeneousQuotientGrade (G R) (branchIncidenceIdeal s))

private def coordinateQuotient (s : Fin 4 → R) :
    G R →+*ᵍ homogeneousQuotientGrade (G R) (branchIncidenceIdeal s) :=
  homogeneousQuotientGradedMap (G R) (branchIncidenceIdeal s)

private theorem coordinateQuotient_surjective (s : Fin 4 → R) :
    Function.Surjective (coordinateQuotient R s) :=
  homogeneousQuotientGradedMap_surjective (G R) (branchIncidenceIdeal s)

/-- The projective incidence scheme embeds in projective three-space. -/
def branchIncidenceInclusion (s : Fin 4 → R) :
    branchIncidenceScheme R s ⟶ branchProjectiveSpace R :=
  Proj.map (coordinateQuotient R s)
    (gradedSurjection_irrelevant_le _ (coordinateQuotient_surjective R s))

theorem branchIncidenceInclusion_isClosedImmersion (s : Fin 4 → R) :
    IsClosedImmersion (branchIncidenceInclusion R s) :=
  projMap_isClosedImmersion_of_surjective _ (coordinateQuotient_surjective R s)

private def coefficientInDegreeZero : R →+* G R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' x y := Subtype.ext (map_mul MvPolynomial.C x y)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' x y := Subtype.ext (map_add MvPolynomial.C x y)

/-- The structure maps are the maps from degree-zero constants. -/
def branchProjectiveStructureMap : branchProjectiveSpace R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (G R) ≫ Spec.map (CommRingCat.ofHom (coefficientInDegreeZero R))

def branchIncidenceStructureMap (s : Fin 4 → R) :
    branchIncidenceScheme R s ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
    ((coordinateQuotient R s).gradedZeroRingHom.comp (coefficientInDegreeZero R)))

theorem branchIncidenceInclusion_comp_structureMap (s : Fin 4 → R) :
    branchIncidenceInclusion R s ≫ branchProjectiveStructureMap R = branchIncidenceStructureMap R s := by
  unfold branchIncidenceInclusion branchProjectiveStructureMap branchIncidenceStructureMap
  rw [← Category.assoc, projMap_comp_toSpecZero, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end

end Uniruledness.AbelianCover
