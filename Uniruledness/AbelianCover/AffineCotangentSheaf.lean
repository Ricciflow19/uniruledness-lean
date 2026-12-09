import Mathlib.RingTheory.Etale.Kaehler
import Uniruledness.AppendixA.AffineSheafLocalization

/-!
# Relative cotangent sheaves on affine schemes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]

/-- The quasi-coherent cotangent module of an affine scheme over the
coefficient ring. -/
def affineCotangentSheaf : (Spec A).Modules := tilde (ModuleCat.of A Ω[A⁄K])

instance affineCotangentSheaf_isQuasicoherent : (affineCotangentSheaf K A).IsQuasicoherent :=
  inferInstanceAs ((tilde (ModuleCat.of A Ω[A⁄K])).IsQuasicoherent)

/-- The global sections of the affine cotangent sheaf are the original
Kähler differential module. -/
def affineCotangentSheafSectionsEquiv :
    Ω[A⁄K] ≃ₗ[A] ((moduleSpecΓFunctor (R := A)).obj (affineCotangentSheaf K A)) :=
  (tilde.isoTop (ModuleCat.of A Ω[A⁄K])).toLinearEquiv

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the affine cotangent sheaf to a principal open gives
the Kähler differentials of its localized coordinate ring. -/
def affineCotangentSheafPrincipalSectionsEquiv (r : A) :
    ((moduleSpecΓFunctor (R := CommRingCat.of (Localization.Away r))).obj
      ((affineCotangentSheaf K A).restrict (principalOpenInclusion A r))) ≃ₗ[Localization.Away r]
      Ω[Localization.Away r⁄K] := by
  let B := Localization.Away r
  let G := (moduleSpecΓFunctor (R := A)).obj (affineCotangentSheaf K A)
  let e := affineCotangentSheafSectionsEquiv K A
  let s := Submonoid.powers r
  let f := LocalizedModule.mkLinearMap s G
  let g := KaehlerDifferential.map K K A B
  letI : IsLocalizedModule s (f.comp e.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right s f e
  letI : IsLocalizedModule s g := KaehlerDifferential.isLocalizedModule_map K A B s
  let E := IsLocalizedModule.linearEquiv s (f.comp e.toLinearMap) g
  exact (affineSectionsPrincipalOpenEquiv A (affineCotangentSheaf K A) r).symm.trans
    (E.extendScalarsOfIsLocalization s B)

end

end Uniruledness.AbelianCover
