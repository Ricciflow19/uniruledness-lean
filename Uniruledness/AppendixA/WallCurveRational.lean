import Mathlib.AlgebraicGeometry.Birational.Birational
import Uniruledness.AppendixA.WallCurveProper

/-!
# Smoothness and rationality of the wall curves

The two polynomial charts give relative dimension one. Each chart is
dense because it contains the Laurent overlap.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (R : Type u) [CommRing R] [IsDomain R]

/-- The two polynomial charts make the wall curve smooth of relative dimension one. -/
theorem wallStructureMap_smoothOfRelativeDimension (w : WallIndex) :
    SmoothOfRelativeDimension 1 (wallStructureMap R w) := by
  have hAffine : SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1))
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
      (Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv R (Fin 1)))
  let C := wallAffineCover R w
  let _ (e : C.I₀) : IsAffine (C.X e) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (Polynomial R))))
  apply (HasRingHomProperty.iff_of_source_openCover (P := @SmoothOfRelativeDimension 1) C).mpr
  intro e
  apply (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)).mp
  let j : Fin 2 := e
  exact (wallAffineChart_comp_structureMap R w j).symm ▸ hAffine

/-- Each affine-line chart has dense image in the wall curve. -/
theorem wallAffineChart_denseRange (w : WallIndex) (e : Fin 2) :
    DenseRange (wallAffineChart R w e) := by
  apply (wallLaurentCurveMap_denseRange R w).mono
  rintro _ ⟨x, rfl⟩
  refine ⟨wallLaurentProjection R e x, ?_⟩
  have h := congrArg (fun f : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ wallCurve R w => f x)
    (wallLaurentProjection_comp_affineChart R w e)
  exact h

/-- A geometric wall curve is birational over the base to the affine line. -/
theorem wallCurve_birational_affineLine (w : WallIndex) :
    Scheme.BirationalOver (wallStructureMap R w)
      (Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R)))) := by
  let f := wallAffineChart R w 0
  let _ : IsOpenImmersion f := wallAffineChart_isOpenImmersion R w 0
  let _ : IsDominant f := ⟨wallAffineChart_denseRange R w 0⟩
  exact (f.birationalOver (wallStructureMap R w) _
    (wallAffineChart_comp_structureMap R w 0)).symm

end Uniruledness.AppendixA
