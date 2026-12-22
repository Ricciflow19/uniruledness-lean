import Uniruledness.AbelianCover.FieldNormalizationDeck
import Uniruledness.AbelianCover.NormalizationSectionRestriction

/-!
# The deck action on actual normalization sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

private theorem deck_preimage_eq (σ : L ≃ₐ[X.functionField] L) (U : X.Opens) :
    fieldNormalizationDeckHom X L σ ⁻¹ᵁ ((fieldNormalizationMap X L) ⁻¹ᵁ U) =
      (fieldNormalizationMap X L) ⁻¹ᵁ U :=
  congrArg (fun f : fieldNormalization X L ⟶ X => f ⁻¹ᵁ U)
    (fieldNormalizationDeckHom_comp X L σ)

/-- Pullback by a deck transformation preserves the preimage of every
base open and acts on its section ring. -/
noncomputable def normalizationSectionDeck (σ : L ≃ₐ[X.functionField] L) (U : X.Opens) :
    Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) ⟶
      Γ(fieldNormalization X L, (fieldNormalizationMap X L) ⁻¹ᵁ U) :=
  (fieldNormalizationDeckHom X L σ).appLE _ _ (deck_preimage_eq X L σ U).ge

set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating sections at the generic point intertwines their deck action
with the specified automorphism of the extension field. -/
theorem normalizationSectionsToField_deck (σ : L ≃ₐ[X.functionField] L)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    normalizationSectionDeck X L σ U ≫ normalizationSectionsToField X L U =
      normalizationSectionsToField X L U ≫ CommRingCat.ofHom σ.toRingHom := by
  let d := fieldNormalizationDeckHom X L σ
  let hV := hU.preimage (fieldNormalizationMap X L)
  let g := normalizationSectionsToField X L U
  let s := normalizationSectionDeck X L σ U
  have hS : Spec.map s ≫ hV.fromSpec = hV.fromSpec ≫ d :=
    IsAffineOpen.SpecMap_appLE_fromSpec d hV hV (deck_preimage_eq X L σ U).ge
  have hG : extensionToNormalization X L = Spec.map g ≫ hV.fromSpec :=
    extensionToNormalization_eq_specMap X L U hU
  apply Spec.map_injective
  apply (cancel_mono hV.fromSpec).mp
  change Spec.map (s ≫ g) ≫ hV.fromSpec =
    Spec.map (g ≫ CommRingCat.ofHom σ.toRingHom) ≫ hV.fromSpec
  calc
    _ = Spec.map g ≫ (Spec.map s ≫ hV.fromSpec) := by rw [Spec.map_comp, Category.assoc]
    _ = (Spec.map g ≫ hV.fromSpec) ≫ d := by rw [hS, Category.assoc]
    _ = extensionDeck X L σ ≫ extensionToNormalization X L := by
      rw [← hG, extensionToNormalization_deckHom]
    _ = _ := by rw [hG, Spec.map_comp, Category.assoc] <;> rfl

end Uniruledness.AbelianCover
