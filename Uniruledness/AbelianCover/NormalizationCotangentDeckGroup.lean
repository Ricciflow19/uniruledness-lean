import Uniruledness.AbelianCover.NormalizationCotangentDeck

/-!
# The deck group laws on the actual cotangent presheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

private theorem appLE_same_morphism {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (e : f = g)
    (U : Z.Opens) (V : Y.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem normalizationSectionDeck_one (U : X.Opens) :
    normalizationSectionDeck X L 1 U = 𝟙 _ := by
  let V := (fieldNormalizationMap X L) ⁻¹ᵁ U
  unfold normalizationSectionDeck
  rw [appLE_same_morphism (fieldNormalizationDeckHom_one X L) V V _ le_rfl]
  simp [Scheme.Hom.appLE] <;> exact (fieldNormalization X L).presheaf.map_id (op V)

set_option backward.isDefEq.respectTransparency false in
theorem normalizationSectionDeck_mul (σ τ : L ≃ₐ[X.functionField] L) (U : X.Opens) :
    normalizationSectionDeck X L (σ * τ) U =
      normalizationSectionDeck X L τ U ≫ normalizationSectionDeck X L σ U := by
  let V := (fieldNormalizationMap X L) ⁻¹ᵁ U
  let p := fieldNormalizationDeckHom X L σ
  let q := fieldNormalizationDeckHom X L τ
  have hp : V ≤ p ⁻¹ᵁ V :=
    (congrArg (fun f : fieldNormalization X L ⟶ X => f ⁻¹ᵁ U) (fieldNormalizationDeckHom_comp X L σ)).ge
  have hq : V ≤ q ⁻¹ᵁ V :=
    (congrArg (fun f : fieldNormalization X L ⟶ X => f ⁻¹ᵁ U) (fieldNormalizationDeckHom_comp X L τ)).ge
  change (fieldNormalizationDeckHom X L (σ * τ)).appLE V V _ = q.appLE V V hq ≫ p.appLE V V hp
  rw [Scheme.Hom.appLE_comp_appLE p q V V V hq hp]
  exact appLE_same_morphism (fieldNormalizationDeckHom_mul X L σ τ) V V _ _

variable (K : Type u) [CommRing K] (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationSectionsOverBaseDeck_one :
    normalizationSectionsOverBaseDeck K X L f 1 = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  let F := (commAlgCatEquivUnder (CommRingCat.of K)).inverse
  let A : Under (CommRingCat.of K) := Under.mk (schemeSectionsGroundHom K (fieldNormalizationMap X L ≫ f)
    ((fieldNormalizationMap X L) ⁻¹ᵁ U.unop))
  let μ (σ : L ≃ₐ[X.functionField] L) : A ⟶ A := Under.homMk (normalizationSectionDeck X L σ U.unop)
    (normalizationSectionDeck_ground K X L f σ U.unop)
  have h := normalizationSectionDeck_one X L U.unop
  change F.map (μ 1) = 𝟙 (F.obj A)
  rw [← F.map_id]
  apply congrArg F.map
  apply Under.UnderMorphism.ext
  exact h

set_option maxHeartbeats 3900000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationSectionsOverBaseDeck_mul (σ τ : L ≃ₐ[X.functionField] L) :
    normalizationSectionsOverBaseDeck K X L f (σ * τ) =
      normalizationSectionsOverBaseDeck K X L f τ ≫ normalizationSectionsOverBaseDeck K X L f σ := by
  apply NatTrans.ext
  funext U
  let F := (commAlgCatEquivUnder (CommRingCat.of K)).inverse
  let A : Under (CommRingCat.of K) := Under.mk (schemeSectionsGroundHom K (fieldNormalizationMap X L ≫ f)
    ((fieldNormalizationMap X L) ⁻¹ᵁ U.unop))
  let μ (σ : L ≃ₐ[X.functionField] L) : A ⟶ A := Under.homMk (normalizationSectionDeck X L σ U.unop)
    (normalizationSectionDeck_ground K X L f σ U.unop)
  change F.map (μ (σ * τ)) = F.map (μ τ) ≫ F.map (μ σ)
  rw [← F.map_comp]
  apply congrArg F.map
  apply Under.UnderMorphism.ext
  exact normalizationSectionDeck_mul X L σ τ U.unop

theorem normalizationCotangentOverBaseDeck_one :
    normalizationCotangentOverBaseDeck K X L f 1 = 𝟙 _ := by
  apply NatTrans.ext
  funext U
  change (cotangentModuleFunctor K).map ((normalizationSectionsOverBaseDeck K X L f 1).app U) = _
  simp [normalizationSectionsOverBaseDeck_one]

theorem normalizationCotangentOverBaseDeck_mul (σ τ : L ≃ₐ[X.functionField] L) :
    normalizationCotangentOverBaseDeck K X L f (σ * τ) =
      normalizationCotangentOverBaseDeck K X L f τ ≫ normalizationCotangentOverBaseDeck K X L f σ := by
  apply NatTrans.ext
  funext U
  change (cotangentModuleFunctor K).map ((normalizationSectionsOverBaseDeck K X L f (σ * τ)).app U) =
    (cotangentModuleFunctor K).map ((normalizationSectionsOverBaseDeck K X L f τ).app U) ≫
      (cotangentModuleFunctor K).map ((normalizationSectionsOverBaseDeck K X L f σ).app U)
  rw [normalizationSectionsOverBaseDeck_mul, NatTrans.comp_app, Functor.map_comp]

end

end Uniruledness.AbelianCover
