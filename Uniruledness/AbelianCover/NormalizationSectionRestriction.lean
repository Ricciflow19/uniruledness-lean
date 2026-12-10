import Uniruledness.AbelianCover.FieldNormalizationFinite

/-!
# Restriction of normalization sections inside the function field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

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

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem fieldNormalizationFunctionFieldEquiv_eq_of_le [FiniteDimensional X.functionField L]
    (U V : X.Opens) [Nonempty U] [Nonempty V] (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    fieldNormalizationFunctionFieldEquiv X L U hU = fieldNormalizationFunctionFieldEquiv X L V hV := by
  let N := fieldNormalization X L
  let f := fieldNormalizationMap X L
  let U' := f ⁻¹ᵁ U
  let V' := f ⁻¹ᵁ V
  letI : Nonempty U' := fieldNormalization_preimage_nonempty X L U
  letI : Nonempty V' := fieldNormalization_preimage_nonempty X L V
  letI : IsFractionRing Γ(N, U') N.functionField :=
    functionField_isFractionRing_of_isAffineOpen N U' (hU.preimage f)
  let a := N.presheaf.map (homOfLE (f.preimage_mono h)).op
  have hG : a ≫ N.germToFunctionField V' = N.germToFunctionField U' := N.presheaf.germ_res _ _ _
  apply RingEquiv.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := Γ(N, U'))
  intro x
  change fieldNormalizationFunctionFieldEquiv X L U hU (N.germToFunctionField U' x) =
    fieldNormalizationFunctionFieldEquiv X L V hV (N.germToFunctionField U' x)
  rw [fieldNormalizationFunctionFieldEquiv_germ X L U hU x]
  have hx : N.germToFunctionField V' (a x) = N.germToFunctionField U' x := ConcreteCategory.congr_hom hG x
  rw [← hx, fieldNormalizationFunctionFieldEquiv_germ X L V hV (a x)]
  exact (ConcreteCategory.congr_hom (normalizationSectionsToField_restrict X L U V h) x).symm

set_option backward.isDefEq.respectTransparency false in
/-- The function-field identification is independent of the nonempty
affine chart used to compute it. -/
theorem fieldNormalizationFunctionFieldEquiv_eq [FiniteDimensional X.functionField L]
    (U V : X.Opens) [Nonempty U] [Nonempty V] (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    fieldNormalizationFunctionFieldEquiv X L U hU = fieldNormalizationFunctionFieldEquiv X L V hV := by
  have hu : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hv : genericPoint X ∈ V := ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  have h : genericPoint X ∈ (U ⊓ V : X.Opens) := ⟨hu, hv⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open h (U ⊓ V).isOpen
  letI : Nonempty W := ⟨⟨genericPoint X, hx⟩⟩
  have hWUV : W ≤ U ⊓ V := hWV
  exact (fieldNormalizationFunctionFieldEquiv_eq_of_le X L U W hU hW (hWUV.trans inf_le_left)).trans
    (fieldNormalizationFunctionFieldEquiv_eq_of_le X L V W hV hW (hWUV.trans inf_le_right)).symm

/-- On nonempty affine opens, the generic evaluation distinguishes sections. -/
theorem normalizationSectionsToField_injective [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Function.Injective (normalizationSectionsToField X L U) := by
  let A := Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U)
  letI : Algebra A L := (normalizationSectionsToField X L U).hom.toAlgebra
  letI : IsFractionRing A L := normalizationSectionsToField_isFractionRing X L U hU
  exact IsFractionRing.injective A L

end Uniruledness.AbelianCover
