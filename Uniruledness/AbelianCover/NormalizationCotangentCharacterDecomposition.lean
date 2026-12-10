import Uniruledness.AbelianCover.CubicDeckEigenspaces
import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition
import Uniruledness.AbelianCover.NormalizationCotangentCharacterPresheaf
import Uniruledness.AbelianCover.NormalizationCotangentDeckGroup

/-!
# The character decomposition of the actual normalization cotangent Čech group
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance deckCharacterBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev L := KummerField (hBranchRatio K)

private theorem normalizationCotangentCharacterDeck_zero {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    normalizationCotangentCharacterDeck K hξ 0 = 𝟙 _ := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let E := hBranchKummerGaloisEquiv K hζ
  change normalizationCotangentOverBaseDeck K (toricScheme K) (L K) (toricStructureMap K)
    (E.symm 0).toMul = _
  rw [map_zero]
  exact normalizationCotangentOverBaseDeck_one (K := K) (X := toricScheme K) (L := L K)
    (f := toricStructureMap K)

private theorem normalizationCotangentCharacterDeck_add {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (g h : CoverCharacter) :
    normalizationCotangentCharacterDeck K hξ (g + h) =
      normalizationCotangentCharacterDeck K hξ h ≫ normalizationCotangentCharacterDeck K hξ g := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let E := hBranchKummerGaloisEquiv K hζ
  change normalizationCotangentOverBaseDeck K (toricScheme K) (L K) (toricStructureMap K)
    (E.symm (g + h)).toMul = _
  rw [map_add]
  exact normalizationCotangentOverBaseDeck_mul (K := K) (X := toricScheme K) (L := L K)
    (f := toricStructureMap K) (E.symm g).toMul (E.symm h).toMul

/-- The character spaces assemble naturally by their inclusions into the
actual cotangent presheaf. -/
def normalizationCotangentCharacterInclusion {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :
    normalizationCotangentCharacterPresheaf K hξ a ⟶ normalizationCotangentPresheafOnBase K :=
  simultaneousEigenPresheafInclusion (normalizationCotangentPresheafOnBase K)
    (normalizationCotangentCharacterDeck K hξ) (cubicDeckWeight ξ a)

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each base open, every actual Kähler differential on the
normalization preimage has a unique sum of 27 character components. -/
theorem normalizationCotangentCharacterAssembly_bijective {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (W : (toricScheme K).Opensᵒᵖ) :
    Function.Bijective (modulePresheafFamilyAssembly (normalizationCotangentPresheafOnBase K)
      (normalizationCotangentCharacterPresheaf K hξ) (normalizationCotangentCharacterInclusion K hξ) W) := by
  let V := (normalizationCotangentPresheafOnBase K).obj W
  let D (g : CoverCharacter) : V →ₗ[K] V := ((normalizationCotangentCharacterDeck K hξ g).app W).hom
  have hZero (x : V) : D 0 x = x := by
    have hc := congrArg (fun t => t.app W) (normalizationCotangentCharacterDeck_zero K hξ)
    exact ConcreteCategory.congr_hom hc x
  have hAdd (g h : CoverCharacter) (x : V) : D (g + h) x = D g (D h x) := by
    have hc := congrArg (fun t => t.app W) (normalizationCotangentCharacterDeck_add K hξ g h)
    exact ConcreteCategory.congr_hom hc x
  change Function.Bijective (linearFamilyAssembly (fun a => (cubicDeckEigenspace D ξ a).subtype))
  have hAssembly : (linearFamilyAssembly (fun a => (cubicDeckEigenspace D ξ a).subtype) :
      (∀ a : CoverCharacter, cubicDeckEigenspace D ξ a) → V) =
      fun v => ∑ a, (v a).val := by
    funext v
    simp only [linearFamilyAssembly_apply, Submodule.subtype_apply]
  rw [hAssembly]
  exact cubicDeckEigenspaces_assembly_bijective D hZero hAdd hξ

/-- First Čech cohomology of the explicit normalization cotangent
presheaf is the direct product of its 27 character Čech groups. -/
def normalizationCotangentCechHOneCharacterDecomposition {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    ModulePresheafCechHOne (normalizationCotangentPresheafOnBase K) (toricCechChartOpen K) ≃ₗ[K]
      (∀ a : CoverCharacter,
        ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K)) :=
  modulePresheafCechFamilyHOneEquiv (normalizationCotangentPresheafOnBase K)
    (normalizationCotangentCharacterPresheaf K hξ) (normalizationCotangentCharacterInclusion K hξ)
    (toricCechChartOpen K) (fun J => normalizationCotangentCharacterAssembly_bijective K hξ _)

end

end Uniruledness.AbelianCover
