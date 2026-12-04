import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Uniruledness.AppendixA.ToricOpens

/-!
# Smoothness of the toric structure map

The eight affine charts are affine three-spaces over the base. Their
structure morphisms are standard smooth of relative dimension three.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u
variable (R : Type u) [CommRing R]

theorem maximalChart_algebraMap_standardSmooth (i : MaximalChart) :
    (algebraMap R (ChartRing R (chartFacets i))).IsStandardSmoothOfRelativeDimension 3 := by
  let e := (maximalChartRingEquiv R i).symm
  have hp : (algebraMap R (MvPolynomial (Fin 3) R)).IsStandardSmoothOfRelativeDimension 3 :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 3).mpr inferInstance
  have h := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3)).left
    (algebraMap R (MvPolynomial (Fin 3) R)) e.toRingEquiv hp
  have he : e.toRingEquiv.toRingHom.comp (algebraMap R (MvPolynomial (Fin 3) R)) =
      algebraMap R (ChartRing R (chartFacets i)) := RingHom.ext e.commutes
  rwa [he] at h

theorem maximalChart_structureMap_smooth (i : MaximalChart) :
    SmoothOfRelativeDimension 3 (faceStructureMap R (chartFacets i)) := by
  unfold faceStructureMap
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)).mpr
  exact RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3)) _
    (maximalChart_algebraMap_standardSmooth R i)

theorem toricStructureMap_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 3 (toricStructureMap R) := by
  let U := maximalChartCover R
  let _ (i : U.I₀) : IsAffine (U.X i) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartRing R (chartFacets i)))))
  apply (HasRingHomProperty.iff_of_source_openCover (P := @SmoothOfRelativeDimension 3) U).mpr
  intro i
  apply (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 3)).mp
  let j : MaximalChart := i
  exact (maximalChartInclusion_comp_structureMap R j).symm ▸ maximalChart_structureMap_smooth R j

theorem toricStructureMap_smooth : Smooth (toricStructureMap R) := by
  let _ := toricStructureMap_smoothOfRelativeDimension R
  exact SmoothOfRelativeDimension.smooth 3 (toricStructureMap R)

theorem toricScheme_compactSpace : CompactSpace (toricScheme R) := by
  let U := maximalChartCover R
  let _ : Finite U.I₀ := inferInstanceAs (Finite MaximalChart)
  let _ (i : U.I₀) : CompactSpace (U.X i) :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (ChartRing R (chartFacets i))))
  exact U.compactSpace

set_option backward.isDefEq.respectTransparency.types false in
theorem toricStructureMap_quasiCompact : QuasiCompact (toricStructureMap R) := by
  exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)
    (f := toricStructureMap R)).mpr (toricScheme_compactSpace R)

theorem toricStructureMap_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (toricStructureMap R) := by
  let _ := toricStructureMap_smooth R
  infer_instance

end Uniruledness.AppendixA
