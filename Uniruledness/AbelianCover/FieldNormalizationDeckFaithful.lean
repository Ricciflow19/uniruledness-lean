import Uniruledness.AbelianCover.FieldNormalizationDeck
import Uniruledness.AbelianCover.FieldNormalizationFinite

/-!
# Faithfulness of the deck transformations induced from the generic field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two field automorphisms with the same lift agree on the affine
normalization ring and hence on its fraction field. -/
theorem fieldNormalizationDeckHom_injective [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Function.Injective (fieldNormalizationDeckHom X L) := by
  intro σ τ h
  let n := fieldNormalizationMap X L
  let V := n ⁻¹ᵁ U
  let A := Γ(fieldNormalization X L, V)
  let g := normalizationSectionsToField X L U
  let _ : Algebra A L := g.hom.toAlgebra
  let _ : IsFractionRing A L := normalizationSectionsToField_isFractionRing X L U hU
  have hComp : extensionDeck X L σ ≫ extensionToNormalization X L =
      extensionDeck X L τ ≫ extensionToNormalization X L := by
    rw [← extensionToNormalization_deckHom, ← extensionToNormalization_deckHom, h]
  rw [extensionToNormalization_eq_specMap X L U hU] at hComp
  have hSpec : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map g =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map g := by
    apply (cancel_mono (hU.preimage n).fromSpec).mp
    simpa only [Category.assoc, extensionDeck, g] using hComp
  rw [← Spec.map_comp, ← Spec.map_comp] at hSpec
  have hRing : σ.toRingHom.comp (algebraMap A L) = τ.toRingHom.comp (algebraMap A L) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec)
  have hExt : σ.toRingHom = τ.toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) hRing
  ext x
  exact DFunLike.congr_fun hExt x

end Uniruledness.AbelianCover
