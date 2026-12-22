import Mathlib.RingTheory.Norm.Transitivity
import Uniruledness.AbelianCover.NormalizationCotangentPullbackGeneric
import Uniruledness.AbelianCover.NormalizationSectionRestriction

/-!
# Norm of regular sections of a finite field normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable [FiniteDimensional X.functionField L]

private abbrev p := fieldNormalizationMap X L
private abbrev B (U : X.Opens) := Γ(fieldNormalization X L, (p X L) ⁻¹ᵁ U)

variable (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] [IsIntegrallyClosed Γ(X, U)]

include hU in
set_option backward.isDefEq.respectTransparency false in
private theorem affineNormalizationNorm_exists (x : B X L U) :
    ∃ y : Γ(X, U), X.germToFunctionField U y =
      Algebra.norm X.functionField (normalizationSectionsToField X L U x) := by
  let A := Γ(X, U)
  let F := X.functionField
  letI : Algebra A F := (X.germToFunctionField U).hom.toAlgebra
  letI : Algebra A L := ((algebraMap F L).comp (X.germToFunctionField U).hom).toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  exact (isIntegrallyClosed_iff F).mp inferInstance
    (Algebra.isIntegral_norm (R := A) F (L := L) (normalizationSectionsToField_isIntegral X L U hU x))

/-- The field norm of a regular section descends to a regular section
on a normal affine open of the base. -/
def affineNormalizationNorm (x : B X L U) : Γ(X, U) :=
  Classical.choose (affineNormalizationNorm_exists X L U hU x)

theorem affineNormalizationNorm_toField (x : B X L U) :
    X.germToFunctionField U (affineNormalizationNorm X L U hU x) =
      Algebra.norm X.functionField (normalizationSectionsToField X L U x) :=
  Classical.choose_spec (affineNormalizationNorm_exists X L U hU x)

set_option backward.isDefEq.respectTransparency false in
theorem affineNormalizationNorm_mul (x y : B X L U) :
    affineNormalizationNorm X L U hU (x * y) =
      affineNormalizationNorm X L U hU x * affineNormalizationNorm X L U hU y := by
  apply X.germToFunctionField_injective U
  change X.germToFunctionField U (affineNormalizationNorm X L U hU (x * y)) =
    (X.germToFunctionField U).hom (affineNormalizationNorm X L U hU x * affineNormalizationNorm X L U hU y)
  rw [map_mul, affineNormalizationNorm_toField, affineNormalizationNorm_toField,
    affineNormalizationNorm_toField]
  change Algebra.norm X.functionField ((normalizationSectionsToField X L U).hom (x * y)) = _
  rw [map_mul, map_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Norm commutes with restriction to a smaller normal affine open. -/
theorem affineNormalizationNorm_restrict (V : X.Opens) (hV : IsAffineOpen V)
    [Nonempty V] [IsIntegrallyClosed Γ(X, V)] (h : V ≤ U) (x : B X L U) :
    X.presheaf.map (homOfLE h).op (affineNormalizationNorm X L U hU x) =
      affineNormalizationNorm X L V hV
        ((fieldNormalization X L).presheaf.map (homOfLE ((p X L).preimage_mono h)).op x) := by
  apply X.germToFunctionField_injective V
  have hBase : X.presheaf.map (homOfLE h).op ≫ X.germToFunctionField V = X.germToFunctionField U :=
    X.presheaf.germ_res _ _ _
  have hNorm := ConcreteCategory.congr_hom hBase (affineNormalizationNorm X L U hU x)
  rw [ConcreteCategory.comp_apply] at hNorm
  rw [hNorm, affineNormalizationNorm_toField, affineNormalizationNorm_toField]
  exact congrArg (Algebra.norm X.functionField)
    (ConcreteCategory.congr_hom (normalizationSectionsToField_restrict X L U V h) x).symm

set_option backward.isDefEq.respectTransparency false in
/-- A base coefficient contributes its degree-th power to the norm. -/
theorem affineNormalizationNorm_pullback (x : Γ(X, U)) :
    affineNormalizationNorm X L U hU ((p X L).app U x) =
      x ^ Module.finrank X.functionField L := by
  apply X.germToFunctionField_injective U
  have h := ConcreteCategory.congr_hom (normalizationSectionPullback_toField X L U) x
  change normalizationSectionsToField X L U ((p X L).appLE U ((p X L) ⁻¹ᵁ U) le_rfl x) =
    algebraMap X.functionField L (X.germToFunctionField U x) at h
  rw [Scheme.Hom.appLE_eq_app] at h
  rw [affineNormalizationNorm_toField, h, Algebra.norm_algebraMap]
  exact ((X.germToFunctionField U).hom.map_pow _ _).symm

/-- Norm multiplies the scaling coefficient of a section by its degree
power. This is the rule for descending transitions of a pulled-back line. -/
theorem affineNormalizationNorm_mul_pullback (a : Γ(X, U)) (x : B X L U) :
    affineNormalizationNorm X L U hU ((p X L).app U a * x) =
      a ^ Module.finrank X.functionField L * affineNormalizationNorm X L U hU x := by
  rw [affineNormalizationNorm_mul, affineNormalizationNorm_pullback]

set_option backward.isDefEq.respectTransparency false in
theorem affineNormalizationNorm_ne_zero {x : B X L U} (hx : x ≠ 0) :
    affineNormalizationNorm X L U hU x ≠ 0 := by
  letI := (normalizationSectionsToField X L U).hom.toAlgebra
  letI : IsFractionRing (B X L U) L := normalizationSectionsToField_isFractionRing X L U hU
  have hx' : normalizationSectionsToField X L U x ≠ 0 := by
    intro h
    apply hx
    apply IsFractionRing.injective (B X L U) L
    change normalizationSectionsToField X L U x = normalizationSectionsToField X L U 0
    exact h.trans (normalizationSectionsToField X L U).hom.map_zero.symm
  intro eq
  have h := affineNormalizationNorm_toField X L U hU x
  rw [eq] at h
  change (X.germToFunctionField U).hom 0 = _ at h
  rw [map_zero] at h
  exact (Algebra.norm_ne_zero_iff (R := X.functionField)).mpr hx' h.symm

end

end Uniruledness.AbelianCover
