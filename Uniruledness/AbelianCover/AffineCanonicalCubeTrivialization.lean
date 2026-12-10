import Mathlib.AlgebraicGeometry.AffineScheme
import Uniruledness.AbelianCover.CanonicalCubeLocalizationFrame
import Uniruledness.AbelianCover.SchemeCanonicalCubePresheafFrame
import Uniruledness.AbelianCover.SchemeCanonicalCubeRestriction

/-!
# Trivialization of the actual canonical cube on an affine scheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

private abbrev A (U : X.Opens) := (schemeSectionsOver K f).obj (op U)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A basis of affine Kähler differentials trivializes the actual
sheafified canonical cube. The wedge cube is a frame on each basic open. -/
def affineCanonicalCubeTrivialization [IsAffine X] {n : ℕ}
    (b : Basis (Fin n) (A K f ⊤) Ω[A K f ⊤⁄K]) : structureModule X ≅ schemeCanonicalCube K f n := by
  let P := schemeCanonicalCubePresheaf K f n
  let s : P.obj (op (⊤ : X.Opens)) := topExteriorPowerCubeEquiv b 1
  refine schemeCanonicalCube_trivializationOfPresheafFrame K f n (isBasis_basicOpen X) s ?_
  rintro U ⟨r, rfl⟩
  let T := X.basicOpen r
  let R := A K f ⊤
  let B := A K f T
  let j : op (⊤ : X.Opens) ⟶ op T := (homOfLE le_top).op
  let q : R →ₐ[K] B := ((schemeSectionsOver K f).map j).hom
  letI : Algebra R B := q.toRingHom.toAlgebra
  letI : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq (fun a => (q.commutes a).symm)
  letI : IsLocalization (Submonoid.powers r) B := (isAffineOpen_top X).isLocalization_basicOpen r
  let E := topExteriorPowerCubeEquiv (localizationCotangentBasis K R B (Submonoid.powers r) b)
  have hq : q = IsScalarTower.toAlgHom K R B := AlgHom.ext fun _ => rfl
  have hs : (P.map j).hom s = E 1 := by
    rw [schemeCanonicalCubePresheaf_map_apply, show ((schemeSectionsOver K f).map j).hom = q from rfl, hq]
    exact canonicalCubeOfAlgHom_localization_frame K R B (Submonoid.powers r) b
  have hE (a : B) : a • E 1 = E a := by rw [← E.map_smul, smul_eq_mul, mul_one]
  change Function.Bijective (fun a : B => a • (P.map j).hom s)
  simpa only [hs, hE] using E.bijective

end

end Uniruledness.AbelianCover
