import Uniruledness.AbelianCover.FieldNormalizationFinite

/-!
# Restriction of normalization sections inside the function field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting along an inclusion of base opens preserves the value of a
normalization section in the original extension field. -/
theorem normalizationSectionsToField_restrict (U V : X.Opens) [Nonempty U] [Nonempty V]
    (h : V ≤ U) :
    (fieldNormalization X L).presheaf.map
        (homOfLE ((fieldNormalizationMap X L).preimage_mono h)).op ≫
      normalizationSectionsToField X L V = normalizationSectionsToField X L U := by
  unfold normalizationSectionsToField
  rw [← Category.assoc, Scheme.Hom.map_appLE]

/-- On nonempty affine opens, the generic evaluation distinguishes sections. -/
theorem normalizationSectionsToField_injective [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Function.Injective (normalizationSectionsToField X L U) := by
  let A := Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U)
  letI : Algebra A L := (normalizationSectionsToField X L U).hom.toAlgebra
  letI : IsFractionRing A L := normalizationSectionsToField_isFractionRing X L U hU
  exact IsFractionRing.injective A L

end Uniruledness.AbelianCover
