import Mathlib.FieldTheory.Galois.Basic
import Uniruledness.AbelianCover.FieldNormalization

/-!
# Deck transformations of relative field normalizations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

/-- The morphism on spectra induced by an automorphism of the extension field. -/
def extensionDeck (σ : L ≃ₐ[X.functionField] L) :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

private theorem extensionDeck_comp_generic (σ : L ≃ₐ[X.functionField] L) :
    extensionDeck X L σ ≫ extensionGenericMap X L = extensionGenericMap X L := by
  have h : CommRingCat.ofHom (algebraMap X.functionField L) ≫
      CommRingCat.ofHom σ.toRingHom = CommRingCat.ofHom (algebraMap X.functionField L) :=
    CommRingCat.hom_ext (RingHom.ext σ.commutes)
  unfold extensionDeck extensionGenericMap
  rw [← Spec.map_comp_assoc, h]

private theorem extensionDeck_mul (σ τ : L ≃ₐ[X.functionField] L) :
    extensionDeck X L (σ * τ) = extensionDeck X L σ ≫ extensionDeck X L τ := by
  unfold extensionDeck
  rw [← Spec.map_comp] <;> rfl

/-- A base-linear automorphism of the extension field lifts to the normalization. -/
def fieldNormalizationDeckHom (σ : L ≃ₐ[X.functionField] L) :
    fieldNormalization X L ⟶ fieldNormalization X L :=
  (extensionGenericMap X L).normalizationDesc
    (extensionDeck X L σ ≫ extensionToNormalization X L) (fieldNormalizationMap X L)
    (by rw [Category.assoc, extensionToNormalization_comp, extensionDeck_comp_generic])

@[reassoc (attr := simp)]
theorem fieldNormalizationDeckHom_comp (σ : L ≃ₐ[X.functionField] L) :
    fieldNormalizationDeckHom X L σ ≫ fieldNormalizationMap X L = fieldNormalizationMap X L :=
  (extensionGenericMap X L).normalizationDesc_comp ..

@[reassoc]
theorem extensionToNormalization_deckHom (σ : L ≃ₐ[X.functionField] L) :
    extensionToNormalization X L ≫ fieldNormalizationDeckHom X L σ =
      extensionDeck X L σ ≫ extensionToNormalization X L :=
  (extensionGenericMap X L).toNormalization_normalizationDesc ..

theorem fieldNormalizationDeckHom_one :
    fieldNormalizationDeckHom X L 1 = 𝟙 (fieldNormalization X L) := by
  apply Scheme.Hom.normalization.hom_ext (f := extensionGenericMap X L) _ _ (fieldNormalizationMap X L)
  · have h : extensionDeck X L 1 = 𝟙 (Spec (CommRingCat.of L)) := by
      unfold extensionDeck
      rw [show CommRingCat.ofHom (1 : L ≃ₐ[X.functionField] L).toRingHom =
        𝟙 (CommRingCat.of L) from CommRingCat.hom_ext (RingHom.ext fun _ => rfl), Spec.map_id]
    change extensionToNormalization X L ≫ fieldNormalizationDeckHom X L 1 =
      extensionToNormalization X L ≫ 𝟙 (fieldNormalization X L)
    rw [extensionToNormalization_deckHom, h, Category.id_comp, Category.comp_id]
  · exact fieldNormalizationDeckHom_comp X L 1
  · exact Category.id_comp (fieldNormalizationMap X L)

theorem fieldNormalizationDeckHom_mul (σ τ : L ≃ₐ[X.functionField] L) :
    fieldNormalizationDeckHom X L (σ * τ) =
      fieldNormalizationDeckHom X L σ ≫ fieldNormalizationDeckHom X L τ := by
  apply Scheme.Hom.normalization.hom_ext (f := extensionGenericMap X L) _ _ (fieldNormalizationMap X L)
  · change extensionToNormalization X L ≫ fieldNormalizationDeckHom X L (σ * τ) =
      extensionToNormalization X L ≫ fieldNormalizationDeckHom X L σ ≫ fieldNormalizationDeckHom X L τ
    rw [extensionToNormalization_deckHom, extensionDeck_mul, Category.assoc,
      extensionToNormalization_deckHom_assoc, extensionToNormalization_deckHom]
  · exact fieldNormalizationDeckHom_comp X L (σ * τ)
  · change (fieldNormalizationDeckHom X L σ ≫ fieldNormalizationDeckHom X L τ) ≫
      fieldNormalizationMap X L = fieldNormalizationMap X L
    rw [Category.assoc, fieldNormalizationDeckHom_comp X L τ, fieldNormalizationDeckHom_comp X L σ]

/-- The lift of a field automorphism is an automorphism of the normalized cover. -/
def fieldNormalizationDeckIso (σ : L ≃ₐ[X.functionField] L) :
    fieldNormalization X L ≅ fieldNormalization X L where
  hom := fieldNormalizationDeckHom X L σ
  inv := fieldNormalizationDeckHom X L σ⁻¹
  hom_inv_id := by rw [← fieldNormalizationDeckHom_mul, mul_inv_cancel, fieldNormalizationDeckHom_one]
  inv_hom_id := by rw [← fieldNormalizationDeckHom_mul, inv_mul_cancel, fieldNormalizationDeckHom_one]

end

end Uniruledness.AbelianCover
