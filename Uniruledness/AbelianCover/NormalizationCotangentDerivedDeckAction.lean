import Uniruledness.AbelianCover.CotangentCechHOneMap
import Uniruledness.AbelianCover.NormalizationCotangentDerivedHOne

/-!
# The geometric deck action on first algebraic cotangent cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance derivedDeckBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance derivedDeckHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev f := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K
private abbrev M := schemeRelativeCotangentSheaf K (f K)
private abbrev P := normalizationCotangentPresheafOnBase K
private abbrev U := toricCechChartOpen K

private def normalizationCotangentDerivedToBaseIndexed :
    letI := schemeModuleGroundLinear K (f K)
    moduleHOne (M K) ≃ₗ[K] ModulePresheafCechHOne (P K) (U K) := by
  letI := schemeModuleGroundLinear K (f K)
  exact (normalizationCotangentDerivedHOneEquiv K).symm.trans
    (normalizationPreimageCotangentCechHOneEquiv K).symm

private def normalizationCotangentCechDeckMap {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter) :
    ModulePresheafCechHOne (P K) (U K) →ₗ[K] ModulePresheafCechHOne (P K) (U K) :=
  modulePresheafCechHOneMap (modulePresheafCechMap (normalizationCotangentCharacterDeck K hξ g) (U K))

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationCotangentCechDeckMap_add {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (g h : CoverCharacter) :
    normalizationCotangentCechDeckMap K hξ (g + h) =
      (normalizationCotangentCechDeckMap K hξ g).comp (normalizationCotangentCechDeckMap K hξ h) := by
  let A := modulePresheafCechMap (normalizationCotangentCharacterDeck K hξ h) (U K)
  let B := modulePresheafCechMap (normalizationCotangentCharacterDeck K hξ g) (U K)
  let C := modulePresheafCechMap (normalizationCotangentCharacterDeck K hξ (g + h)) (U K)
  have hOne : C.τ₂ = (A ≫ B).τ₂ := by
    have hh := normalizationCotangentCharacterDeck_add K hξ g h
    unfold C
    rw [hh]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i j
    rfl
  exact (modulePresheafCechHOneMap_eq_of_one_eq C (A ≫ B) hOne).trans
    (modulePresheafCechHOneMap_comp A B)

set_option backward.isDefEq.respectTransparency false in
private theorem normalizationCotangentCechDeckMap_zero {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    normalizationCotangentCechDeckMap K hξ 0 = LinearMap.id := by
  let C := modulePresheafCechMap (normalizationCotangentCharacterDeck K hξ 0) (U K)
  let I := 𝟙 (modulePresheafCechComplex (P K) (U K))
  have hOne : C.τ₂ = I.τ₂ := by
    unfold C
    rw [normalizationCotangentCharacterDeck_zero K hξ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i j
    rfl
  exact (modulePresheafCechHOneMap_eq_of_one_eq C I hOne).trans modulePresheafCechHOneMap_id

/-- Transport the geometric deck action on ordinary differential
cochains to the first algebraic cotangent sheaf cohomology. -/
def normalizationCotangentDerivedDeckMap {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter) :
    letI := schemeModuleGroundLinear K (f K)
    moduleHOne (M K) →ₗ[K] moduleHOne (M K) := by
  letI := schemeModuleGroundLinear K (f K)
  let E := normalizationCotangentDerivedToBaseIndexed K
  exact E.symm.toLinearMap.comp ((normalizationCotangentCechDeckMap K hξ g).comp E.toLinearMap)

theorem normalizationCotangentDerivedDeckMap_zero {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (f K)
    normalizationCotangentDerivedDeckMap K hξ 0 = LinearMap.id := by
  letI := schemeModuleGroundLinear K (f K)
  let E := normalizationCotangentDerivedToBaseIndexed K
  apply LinearMap.ext
  intro x
  change E.symm (normalizationCotangentCechDeckMap K hξ 0 (E x)) = x
  rw [normalizationCotangentCechDeckMap_zero, LinearMap.id_apply, E.symm_apply_apply]

theorem normalizationCotangentDerivedDeckMap_add {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g h : CoverCharacter) :
    letI := schemeModuleGroundLinear K (f K)
    normalizationCotangentDerivedDeckMap K hξ (g + h) =
      (normalizationCotangentDerivedDeckMap K hξ g).comp (normalizationCotangentDerivedDeckMap K hξ h) := by
  letI := schemeModuleGroundLinear K (f K)
  let E := normalizationCotangentDerivedToBaseIndexed K
  apply LinearMap.ext
  intro x
  change E.symm (normalizationCotangentCechDeckMap K hξ (g + h) (E x)) = E.symm
    (normalizationCotangentCechDeckMap K hξ g (E (E.symm (normalizationCotangentCechDeckMap K hξ h (E x)))))
  rw [normalizationCotangentCechDeckMap_add, LinearMap.comp_apply, E.apply_symm_apply]

end

end Uniruledness.AbelianCover
