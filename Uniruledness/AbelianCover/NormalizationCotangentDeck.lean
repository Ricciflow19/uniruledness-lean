import Uniruledness.AbelianCover.NormalizationSectionDeck
import Uniruledness.AbelianCover.SchemeCotangentPresheaf

/-!
# Deck pullback on the relative cotangent modules of normalization sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K]
variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option backward.isDefEq.respectTransparency false in
/-- Deck pullback commutes with restrictions on preimages of base opens. -/
theorem normalizationSectionDeck_restrict (σ : L ≃ₐ[X.functionField] L) {U V : X.Opens} (h : V ≤ U) :
    let p := fieldNormalizationMap X L
    let r := (fieldNormalization X L).presheaf.map (homOfLE (p.preimage_mono h)).op
    r ≫ normalizationSectionDeck X L σ V = normalizationSectionDeck X L σ U ≫ r := by
  dsimp only [normalizationSectionDeck]
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

private theorem sameOpen_appLE_eq {Y Z : Scheme.{u}} {p q : Y ⟶ Z} (h : p = q)
    (U : Z.Opens) (V : Y.Opens) (hp : V ≤ p ⁻¹ᵁ U) (hq : V ≤ q ⁻¹ᵁ U) :
    p.appLE U V hp = q.appLE U V hq := by
  subst q
  rfl

variable (f : X ⟶ Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency false in
/-- On each invariant open, the section deck action fixes constants from
the affine ground scheme. -/
theorem normalizationSectionDeck_ground (σ : L ≃ₐ[X.functionField] L) (U : X.Opens) :
    let p := fieldNormalizationMap X L
    schemeSectionsGroundHom K (p ≫ f) (p ⁻¹ᵁ U) ≫ normalizationSectionDeck X L σ U =
      schemeSectionsGroundHom K (p ≫ f) (p ⁻¹ᵁ U) := by
  have h : fieldNormalizationDeckHom X L σ ≫ (fieldNormalizationMap X L ≫ f) =
      fieldNormalizationMap X L ≫ f := by
    rw [← Category.assoc, fieldNormalizationDeckHom_comp]
  dsimp only [schemeSectionsGroundHom, normalizationSectionDeck]
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
  rw [sameOpen_appLE_eq h]

/-- Normalization sections over base opens, regarded as ground algebras. -/
def normalizationSectionsOverBase : X.Opensᵒᵖ ⥤ CommAlgCat.{u} K :=
  (TopologicalSpace.Opens.map (fieldNormalizationMap X L).base).op ⋙
    schemeSectionsOver K (fieldNormalizationMap X L ≫ f)

set_option backward.isDefEq.respectTransparency false in
/-- Deck pullback is a natural endomorphism of the algebra-valued
normalization presheaf on the base opens. -/
def normalizationSectionsOverBaseDeck (σ : L ≃ₐ[X.functionField] L) :
    normalizationSectionsOverBase K X L f ⟶ normalizationSectionsOverBase K X L f where
  app U := (commAlgCatEquivUnder (CommRingCat.of K)).inverse.map
    (Under.homMk (normalizationSectionDeck X L σ U.unop) (normalizationSectionDeck_ground K X L f σ U.unop))
  naturality U V i := by
    simp only [normalizationSectionsOverBase, schemeSectionsOver, Functor.comp_map, ← Functor.map_comp]
    congr 1
    apply Under.UnderMorphism.ext
    exact normalizationSectionDeck_restrict X L σ i.unop.le

/-- Apply the relative Kähler functor to the actual section-ring deck
action, with restrictions on every affine intersection. -/
def normalizationCotangentOverBaseDeck (σ : L ≃ₐ[X.functionField] L) :
    normalizationSectionsOverBase K X L f ⋙ cotangentModuleFunctor K ⟶
      normalizationSectionsOverBase K X L f ⋙ cotangentModuleFunctor K where
  app U := (cotangentModuleFunctor K).map ((normalizationSectionsOverBaseDeck K X L f σ).app U)
  naturality U V i := by
    simp only [Functor.comp_map, ← Functor.map_comp, NatTrans.naturality]

end

end Uniruledness.AbelianCover
