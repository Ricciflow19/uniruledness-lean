import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Uniruledness.AppendixA.ToricOpens

/-!
# Invertible modules on the maximal affine charts

The coordinate ring of each maximal chart is a polynomial algebra in
three variables. Over a field its Picard group is trivial, so invertible
modules are free of rank one. The tilde–global sections equivalence then
trivializes any quasi-coherent sheaf whose affine module is invertible.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

theorem maximalChartRing_uniqueFactorization (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (i : MaximalChart) :
    UniqueFactorizationMonoid (ChartRing R (chartFacets i)) :=
  (maximalChartRingEquiv R i).toRingEquiv.toMulEquiv.uniqueFactorizationMonoid_iff.mpr inferInstance

theorem maximalChartRing_pic_subsingleton (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (i : MaximalChart) :
    Subsingleton (CommRing.Pic (ChartRing R (chartFacets i))) := by
  let _ := maximalChartRing_uniqueFactorization R i
  infer_instance

theorem maximalChartRing_invertible_free (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (i : MaximalChart) (M : Type*) [AddCommGroup M]
    [Module (ChartRing R (chartFacets i)) M] [Module.Invertible (ChartRing R (chartFacets i)) M] :
    Nonempty (M ≃ₗ[ChartRing R (chartFacets i)] ChartRing R (chartFacets i)) := by
  let _ := maximalChartRing_pic_subsingleton R i
  exact CommRing.Pic.mk_eq_one_iff.mp (Subsingleton.elim _ _)

/-- An affine quasi-coherent sheaf over a factorial domain is trivial when its
module of global sections is invertible. -/
noncomputable def affineInvertibleSheafIso (A : CommRingCat.{u}) [IsDomain A]
    [UniqueFactorizationMonoid A] (M : (Spec A).Modules) [M.IsQuasicoherent]
    [Module.Invertible A ((moduleSpecΓFunctor (R := A)).obj M)] :
    M ≅ SheafOfModules.unit (Spec A).ringCatSheaf := by
  let N := (moduleSpecΓFunctor (R := A)).obj M
  let e : N ≃ₗ[A] A := (CommRing.Pic.mk_eq_one_iff.mp (Subsingleton.elim _ _)).some
  exact (asIso M.fromTildeΓ).symm ≪≫
    (tilde.functor A).mapIso e.toModuleIso ≪≫ tildeSelf

/-- The affine sheaf trivialization on a maximal chart of the toric scheme. -/
noncomputable def maximalChartInvertibleSheafIso (K : Type u) [Field K] (i : MaximalChart)
    (M : (faceScheme K (chartFacets i)).Modules) [hM : M.IsQuasicoherent]
    [hI : Module.Invertible (ChartRing K (chartFacets i)) ((moduleSpecΓFunctor
      (R := CommRingCat.of (ChartRing K (chartFacets i)))).obj M)] :
    M ≅ SheafOfModules.unit (faceScheme K (chartFacets i)).ringCatSheaf :=
  @affineInvertibleSheafIso (CommRingCat.of (ChartRing K (chartFacets i))) inferInstance
    (maximalChartRing_uniqueFactorization K i) M hM hI

end Uniruledness.AppendixA
