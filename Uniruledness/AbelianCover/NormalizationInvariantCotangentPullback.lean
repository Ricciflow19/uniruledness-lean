import Uniruledness.AbelianCover.NormalizationCotangentCharacterPresheaf
import Uniruledness.AbelianCover.SchemeCotangentPresheafPullback

/-!
# Base cotangent pullback lands in the trivial deck character
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

section

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

private theorem openSectionMap_eq_of_hom_eq {Y Z : Scheme.{u}} {p q : Y ⟶ Z}
    (h : p = q) (U : Z.Opens) (V : Y.Opens)
    (hp : V ≤ p ⁻¹ᵁ U) (hq : V ≤ q ⁻¹ᵁ U) :
    p.appLE U V hp = q.appLE U V hq := by
  subst q
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The ring map from a base open into its normalization is fixed by
every deck automorphism over the base. -/
theorem normalizationSectionPullback_deck (σ : L ≃ₐ[X.functionField] L) (U : X.Opens) :
    let p := fieldNormalizationMap X L
    let V := p ⁻¹ᵁ U
    p.appLE U V le_rfl ≫ normalizationSectionDeck X L σ U = p.appLE U V le_rfl := by
  dsimp only [normalizationSectionDeck]
  rw [Scheme.Hom.appLE_comp_appLE]
  exact openSectionMap_eq_of_hom_eq (fieldNormalizationDeckHom_comp X L σ) _ _ _ _

end

variable (K : Type u) [Field K] [CharZero K]

local instance invariantPullbackBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev X := toricScheme K
private abbrev L := KummerField (hBranchRatio K)
private abbrev p := fieldNormalizationMap (X K) (L K)
private abbrev f := toricStructureMap K

private def baseCotangentPullback :
    schemeCotangentPresheaf K (f K) ⟶ normalizationCotangentPresheafOnBase K :=
  schemeCotangentPresheafPullback K (f K) (p K)

set_option maxHeartbeats 3100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem baseCotangentPullback_deck {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (g : CoverCharacter) (U : (X K).Opensᵒᵖ) :
    (baseCotangentPullback K).app U ≫ (normalizationCotangentCharacterDeck K hξ g).app U =
      (baseCotangentPullback K).app U := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let σ := ((hBranchKummerGaloisEquiv K hζ).symm g).toMul
  change (cotangentModuleFunctor K).map ((schemeSectionsOverPullback K (f K) (p K)).app U) ≫
      (cotangentModuleFunctor K).map ((normalizationSectionsOverBaseDeck K (X K) (L K) (f K) σ).app U) =
    (cotangentModuleFunctor K).map ((schemeSectionsOverPullback K (f K) (p K)).app U)
  simp only [← Functor.map_comp, schemeSectionsOverPullback, normalizationSectionsOverBaseDeck]
  apply congrArg (cotangentModuleFunctor K).map
  rw [← Functor.map_comp]
  apply congrArg (commAlgCatEquivUnder (CommRingCat.of K)).inverse.map
  apply Under.UnderMorphism.ext
  exact normalizationSectionPullback_deck (X K) (L K) σ U.unop

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of base differentials factors through the actual trivial
character presheaf of the normalization. -/
def normalizationInvariantCotangentPullback {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    schemeCotangentPresheaf K (f K) ⟶ normalizationCotangentCharacterPresheaf K hξ 0 where
  app U := ModuleCat.ofHom (((baseCotangentPullback K).app U).hom.codRestrict
    (simultaneousEigenSubmodule
      (fun g => ((normalizationCotangentCharacterDeck K hξ g).app U).hom)
      (fun g => ξ ^ (∑ j : Fin 3, (0 : CoverCharacter) j * g j).val))
    (fun x g => by
      have h := ConcreteCategory.congr_hom (baseCotangentPullback_deck K hξ g U) x
      change (normalizationCotangentCharacterDeck K hξ g).app U ((baseCotangentPullback K).app U x) =
        ξ ^ (∑ j : Fin 3, (0 : CoverCharacter) j * g j).val • (baseCotangentPullback K).app U x
      simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero,
        one_smul, ConcreteCategory.comp_apply] using h))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((baseCotangentPullback K).naturality i) x

end

end Uniruledness.AbelianCover
