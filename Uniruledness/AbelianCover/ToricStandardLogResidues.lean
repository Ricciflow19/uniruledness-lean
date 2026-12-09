import Uniruledness.AbelianCover.ToricCanonicalChartDeterminant
import Uniruledness.AbelianCover.ToricBoundaryResidueRings
import Uniruledness.AbelianCover.ToricFaceCotangentBasis

/-!
# Toric boundary residues in a fixed logarithmic frame
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA KaehlerDifferential

variable (R : Type*) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
private theorem toricRayCotangent_maximalCoordinate (i : MaximalChart) (r : Fin 3) (a : Fin 6) :
    toricRayCotangent R (chartFacets i) a
        (D R (ChartRing R (chartFacets i)) (chartCoordinateMonomial R i r)) =
      (rayPairing a (dualCharacter i r) : ChartRing R (chartFacets i)) * chartCoordinateMonomial R i r := by
  rw [toricRayCotangent_D, ← map_intCast (algebraMap R (ChartRing R (chartFacets i))), ← Algebra.smul_def]
  simp only [chartCoordinateMonomial, toricRayDerivation_single]
  exact (AddMonoidAlgebra.smul_single' _ _ _).symm

private theorem toricRayCotangent_faceValue {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (r : Fin 3) (a : Fin 6) :
    toricRayCotangent R s a (toricFaceCotangentBasis R h r) =
      (rayPairing a (dualCharacter i r) : ChartRing R s) *
        restrictChartRing R h (chartCoordinateMonomial R i r) := by
  rw [toricFaceCotangentBasis_apply, toricRayCotangent_D, toricRayDerivation_restrict,
    ← toricRayCotangent_D, toricRayCotangent_maximalCoordinate, map_mul, map_intCast]

/-- Pair a vector in the fixed torus logarithmic frame with a primitive ray. -/
noncomputable def toricStandardRayFunctional (s : Finset (Fin 6)) (a : Fin 6) :
    (Fin 3 → ChartRing R s) →ₗ[ChartRing R s] ChartRing R s :=
  ((ray a).x : ChartRing R s) • LinearMap.proj 0 +
    ((ray a).y : ChartRing R s) • LinearMap.proj 1 +
    ((ray a).z : ChartRing R s) • LinearMap.proj 2

set_option backward.isDefEq.respectTransparency false in
/-- The primitive ray pairing is independent of which maximal chart gives
the regular cotangent basis on the face. -/
theorem toricStandardRayFunctional_cotangent {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (a : Fin 6) :
    (toricStandardRayFunctional R s a).comp (toricStandardLogCotangent R s) =
      toricRayCotangent R s a := by
  let b := toricFaceCotangentBasis R h
  apply b.ext
  intro r
  change
    ((ray a).x : ChartRing R s) * toricRayCotangent R s 0 (b r) +
      ((ray a).y : ChartRing R s) * toricRayCotangent R s 2 (b r) +
      ((ray a).z : ChartRing R s) * toricRayCotangent R s 3 (b r) =
    toricRayCotangent R s a (b r)
  rw [toricRayCotangent_faceValue R h r 0, toricRayCotangent_faceValue R h r 2,
    toricRayCotangent_faceValue R h r 3, toricRayCotangent_faceValue R h r a]
  simp [rayPairing, ray, v0, v2, v3, Int.cast_add, Int.cast_mul] <;> ring

/-- The boundary residue is the fixed ray pairing followed by the quotient
to the actual boundary chart. -/
noncomputable def toricStandardLogResidue {s : Finset (Fin 6)} {a : Fin 6} (ha : a ∈ s) :
    (Fin 3 → ChartRing R s) →ₗ[R] BoundaryFaceRing R s a :=
  (boundaryResidueMap R ha).toLinearMap.comp ((toricStandardRayFunctional R s a).restrictScalars R)

/-- Standard-frame residues commute with all restrictions to common faces
that still contain the boundary ray. -/
theorem toricStandardLogResidue_restrict {s t : Finset (Fin 6)} (h : t ⊆ s) {a : Fin 6} (ha : a ∈ t)
    (v : Fin 3 → ChartRing R s) :
    toricStandardLogResidue R ha (fun j => restrictChartRing R h (v j)) =
      restrictBoundaryFaceRing R h a (toricStandardLogResidue R (h ha) v) := by
  change boundaryResidueMap R ha (toricStandardRayFunctional R t a (fun j => restrictChartRing R h (v j))) =
    restrictBoundaryFaceRing R h a (boundaryResidueMap R (h ha) (toricStandardRayFunctional R s a v))
  rw [← boundaryResidueMap_restrict R h ha]
  congr 1
  simp [toricStandardRayFunctional, smul_eq_mul, map_add, map_mul, map_intCast]

end Uniruledness.AbelianCover
