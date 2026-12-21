import Uniruledness.AbelianCover.FinitelyGeneratedDomainNormalizationFinite
import Uniruledness.AbelianCover.FieldNormalizationFinite
import Uniruledness.AbelianCover.AffineOpenStalkLocalization
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Affine normalization of integral schemes of finite type over characteristic zero
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] {X : Scheme.{u}} [IsIntegral X]
  (g : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g]

include K g in
/-- The affine normalization in the original function field has a
finite coordinate algebra, and the coordinate algebra is integrally closed. -/
theorem finiteTypeNormalization_affine_finite_normal
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    let F := X.functionField
    let f := fieldNormalizationMap X F
    (f.app U).hom.Finite ∧ IsIntegrallyClosed Γ(fieldNormalization X F,f ⁻¹ᵁ U) := by
  let F := X.functionField
  let A := Γ(X,U)
  let f := fieldNormalizationMap X F
  let B := Γ(fieldNormalization X F,f ⁻¹ᵁ U)
  letI : Algebra K A := (Spec.preimage (hU.fromSpec ≫ g)).hom.toAlgebra
  have hLoc : LocallyOfFiniteType (Spec.map (Spec.preimage (hU.fromSpec ≫ g))) := by
    rw [Spec.map_preimage]
    infer_instance
  letI : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLoc)
  letI : Algebra A F := (X.germToFunctionField U).hom.toAlgebra
  letI : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  let C := integralClosure A F
  letI : Module.Finite A C := finitelyGeneratedDomain_integralClosure_finite K A F
  letI : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension F
  letI : IsFractionRing C F := integralClosure.isFractionRing_of_finite_extension F F
  letI : Algebra A B := (f.app U).hom.toAlgebra
  let e : B ≃ₐ[A] C := fieldNormalizationAffineAlgebraEquiv X F U hU C inferInstance
  letI : Module.Finite A B := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact ⟨RingHom.finite_algebraMap.mpr inferInstance, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

end

end Uniruledness.AbelianCover
