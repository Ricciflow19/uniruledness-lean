import Uniruledness.AbelianCover.AffineOpenStalkLocalization
import Uniruledness.AbelianCover.FieldNormalizationFinite
import Uniruledness.AbelianCover.IntegralClosureBaseLocalization

/-!
# The affine model of the normalization above a base stalk
-/

namespace Uniruledness.AbelianCover

open Algebra AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L]
variable [Algebra X.functionField L] [FiniteDimensional X.functionField L]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private def normalizationAffineBaseStalkModelWithEval (U : X.Opens) (hU : IsAffineOpen U)
    (q : Spec Γ(X, U)) :
    let A := Γ(X, U)
    let B := Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U)
    let x := hU.fromSpec q
    let R := X.presheaf.stalk x
    letI : Nonempty U := ⟨⟨x, affineOpen_fromSpec_mem hU q⟩⟩
    letI : Algebra A B := ((fieldNormalizationMap X L).app U).hom.toAlgebra
    letI : Algebra A R := (X.presheaf.germ U x (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
    letI : Algebra R L := ((algebraMap X.functionField L).comp (algebraMap R X.functionField)).toAlgebra
    letI : Algebra R (B ⊗[A] R) := Algebra.TensorProduct.rightAlgebra
    { e : (B ⊗[A] R) ≃ₐ[R] integralClosure R L //
      ∀ b : B, algebraMap (integralClosure R L) L (e (algebraMap B (B ⊗[A] R) b)) =
        normalizationSectionsToField X L U b } := by
  let A := Γ(X, U)
  let f := fieldNormalizationMap X L
  let B := Γ(fieldNormalization X L, f ⁻¹ᵁ U)
  let x := hU.fromSpec q
  let hx := affineOpen_fromSpec_mem hU q
  let R := X.presheaf.stalk x
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra A R := (X.presheaf.germ U x hx).hom.toAlgebra
  letI : Algebra A L := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
  letI : Algebra B L := (normalizationSectionsToField X L U).hom.toAlgebra
  letI : Algebra R L := ((algebraMap X.functionField L).comp (algebraMap R X.functionField)).toAlgebra
  letI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun a =>
    (ConcreteCategory.congr_hom (normalizationSectionsToField_comp_app X L U hU) a).symm
  letI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun a =>
    (congrArg (algebraMap X.functionField L) (X.algebraMap_germ_eq_germToFunctionField hx a)).symm
  let C := B ⊗[A] R
  letI : Algebra R C := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization.AtPrime R q.asIdeal := affineOpenStalk_isLocalization hU q
  letI : IsIntegralClosure B A L := normalizationSectionsToField_isIntegralClosure X L U hU
  letI : IsFractionRing B L := normalizationSectionsToField_isFractionRing X L U hU
  letI := localizedIntegralClosureFieldAlgebra A B R L
  letI : IsIntegralClosure C R L := (tensorBaseLocalization_isIntegralClosure A B R L q.asIdeal.primeCompl).1
  letI : IsScalarTower R C L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R L r = localizedIntegralClosureFieldMap A B R L (1 ⊗ₜ[A] r)
    simp [localizedIntegralClosureFieldMap]
  refine ⟨IsIntegralClosure.equiv R C L (integralClosure R L), fun b => ?_⟩
  change algebraMap (integralClosure R L) L
    (IsIntegralClosure.equiv R C L (integralClosure R L) (algebraMap B C b)) = _
  rw [IsIntegralClosure.algebraMap_equiv]
  exact (localizedIntegralClosureFieldMap A B R L).commutes b

/-- Above a point of an actual affine chart, the base change of the
normalization is the integral closure of the base stalk in the extension field. -/
def normalizationAffineBaseStalkModel (U : X.Opens) (hU : IsAffineOpen U) (q : Spec Γ(X, U)) :
    let A := Γ(X, U)
    let B := Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U)
    let x := hU.fromSpec q
    let R := X.presheaf.stalk x
    letI : Algebra A B := ((fieldNormalizationMap X L).app U).hom.toAlgebra
    letI : Algebra A R := (X.presheaf.germ U x (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
    letI : Algebra R L := ((algebraMap X.functionField L).comp (algebraMap R X.functionField)).toAlgebra
    letI : Algebra R (B ⊗[A] R) := Algebra.TensorProduct.rightAlgebra
    (B ⊗[A] R) ≃ₐ[R] integralClosure R L :=
  (normalizationAffineBaseStalkModelWithEval X L U hU q).val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The semilocal normalization model takes regular affine sections
to their original values in the extension field. -/
theorem normalizationAffineBaseStalkModel_eval (U : X.Opens) (hU : IsAffineOpen U) (q : Spec Γ(X, U))
    (b : Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U)) :
    let A := Γ(X, U)
    let B := Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U)
    let x := hU.fromSpec q
    let R := X.presheaf.stalk x
    letI : Nonempty U := ⟨⟨x, affineOpen_fromSpec_mem hU q⟩⟩
    letI : Algebra A B := ((fieldNormalizationMap X L).app U).hom.toAlgebra
    letI : Algebra A R := (X.presheaf.germ U x (affineOpen_fromSpec_mem hU q)).hom.toAlgebra
    letI : Algebra R L := ((algebraMap X.functionField L).comp (algebraMap R X.functionField)).toAlgebra
    algebraMap (integralClosure R L) L
      (normalizationAffineBaseStalkModel X L U hU q (algebraMap B (B ⊗[A] R) b)) =
        normalizationSectionsToField X L U b :=
  (normalizationAffineBaseStalkModelWithEval X L U hU q).property b

end

end Uniruledness.AbelianCover
