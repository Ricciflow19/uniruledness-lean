import Mathlib.RingTheory.Etale.Kaehler
import Uniruledness.AbelianCover.ToricCotangentResidueExactness

/-!
# Localizing the regular cotangent basis on a common toric face
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA KaehlerDifferential TensorProduct

variable (R : Type*) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- Localization of a maximal chart to a face carries its polynomial
cotangent basis to a basis on the actual face ring. -/
noncomputable def toricFaceCotangentBasis {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) : Module.Basis (Fin 3) (ChartRing R s) Ω[ChartRing R s⁄R] := by
  let A := ChartRing R (chartFacets i)
  let C := ChartRing R s
  let f : A →ₐ[R] C := restrictChartRing R h
  letI : Algebra A C := f.toRingHom.toAlgebra
  letI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  let d := faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _) s
  letI : IsLocalization.Away d C := faceIsLocalization R Finset.Subset.rfl h
  letI : Algebra.Etale A C := Algebra.Etale.of_isLocalizationAway d
  exact ((maximalChartCotangentBasis R i).baseChange C).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A C)

set_option backward.isDefEq.respectTransparency false in
theorem toricFaceCotangentBasis_apply {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (j : Fin 3) :
    toricFaceCotangentBasis R h j =
      D R (ChartRing R s) (restrictChartRing R h (chartCoordinateMonomial R i j)) := by
  unfold toricFaceCotangentBasis
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, maximalChartCotangentBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D] <;> rfl

/-- The localized basis and the logarithmic ray coefficients have the same
diagonal relation on every common face. -/
theorem toricRayCotangent_faceBasis {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (r j : Fin 3) :
    toricRayCotangent R s (chartFacet i j) (toricFaceCotangentBasis R h r) =
      if r = j then restrictChartRing R h (chartCoordinateMonomial R i r) else 0 := by
  rw [toricFaceCotangentBasis_apply, toricRayCotangent_D, toricRayDerivation_restrict,
    ← toricRayCotangent_D, toricRayCotangent_chartCoordinate]
  split <;> simp

/-- A missing boundary ray has an invertible equation on the face ring and
hence contributes a zero residue module. -/
theorem chartCoordinateMonomial_face_isUnit {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (j : Fin 3) (hj : chartFacet i j ∉ s) :
    IsUnit (restrictChartRing R h (chartCoordinateMonomial R i j)) := by
  rw [chartCoordinateMonomial_eq_rayEquation, restrictChartRing_rayEquation]
  exact rayEquation_isUnit_of_notMem R h hj

end Uniruledness.AbelianCover
