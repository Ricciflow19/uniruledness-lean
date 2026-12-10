import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Uniruledness.AbelianCover.IntegralClosureLocalization

/-!
# The semilocal normalization as a base change of the affine normalization
-/

namespace Uniruledness.AbelianCover

open Algebra
open scoped TensorProduct

noncomputable section

variable (A B R L : Type*) [CommRing A] [CommRing B] [CommRing R] [Field L]
variable [Algebra A B] [Algebra A R] [Algebra A L] [Algebra B L] [Algebra R L]
variable [IsScalarTower A B L] [IsScalarTower A R L]

/-- The map from the localized normalization ring into the same
extension field, given by multiplying the values of the two factors. -/
def localizedIntegralClosureFieldMap : B ⊗[A] R →ₐ[B] L :=
  Algebra.TensorProduct.lift (Algebra.ofId B L) (IsScalarTower.toAlgHom A R L)
    (fun _ _ => mul_comm _ _)

/-- The extension field as an algebra over the localized normalization. -/
@[instance_reducible]
def localizedIntegralClosureFieldAlgebra : Algebra (B ⊗[A] R) L :=
  (localizedIntegralClosureFieldMap A B R L).toRingHom.toAlgebra

set_option maxRecDepth 3072 in
set_option maxHeartbeats 6700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Base-changing an affine integral closure along a base localization
gives the integral closure of the localized base in the same field. -/
theorem tensorBaseLocalization_isIntegralClosure (M : Submonoid A) [IsLocalization M R]
    [IsIntegralClosure B A L] [IsFractionRing B L] :
    letI : Algebra R (B ⊗[A] R) := Algebra.TensorProduct.rightAlgebra
    letI := localizedIntegralClosureFieldAlgebra A B R L
    IsIntegralClosure (B ⊗[A] R) R L ∧ IsFractionRing (B ⊗[A] R) L := by
  let C := B ⊗[A] R
  let T := algebraMapSubmonoid B M
  letI : Algebra R C := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower A R C := Algebra.TensorProduct.right_isScalarTower
  letI : IsLocalization T C := IsLocalization.tensor R M
  letI := localizedIntegralClosureFieldAlgebra A B R L
  letI : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun b =>
    ((localizedIntegralClosureFieldMap A B R L).commutes b).symm
  letI : IsScalarTower R C L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R L r = localizedIntegralClosureFieldMap A B R L (1 ⊗ₜ[A] r)
    simp [localizedIntegralClosureFieldMap]
  letI : IsDomain B := Function.Injective.isDomain _ (IsFractionRing.injective B L)
  letI : IsFractionRing C L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization T C L
  letI : IsDomain C := Function.Injective.isDomain _ (IsFractionRing.injective C L)
  exact ⟨isIntegralClosure_of_localizedAlgebra A B R C L M, inferInstance⟩

end

end Uniruledness.AbelianCover
