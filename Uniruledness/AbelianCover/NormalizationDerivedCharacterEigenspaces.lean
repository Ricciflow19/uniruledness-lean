import Uniruledness.AbelianCover.CotangentCechFamilyReassembly
import Uniruledness.AbelianCover.NormalizationCotangentDerivedDeckAverage

/-!
# Actual derived cotangent classes in the deck-character summands
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance derivedCharacterEigenspacesIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance derivedCharacterEigenspacesHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev f := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf K (f K))
private abbrev P := normalizationCotangentPresheafOnBase K
private abbrev U := toricCechChartOpen K

variable {ξ : K} (hξ : IsPrimitiveRoot ξ 3)

private abbrev Q := normalizationCotangentCharacterPresheaf K hξ
private abbrev j := normalizationCotangentCharacterInclusion K hξ
private abbrev h := normalizationCotangentCharacterAssembly_bijective K hξ

/-- Include the first Čech cohomology of the weight presheaf in the
first algebraic cotangent cohomology of the normalization. -/
def normalizationDerivedCharacterInclusion (a : CoverCharacter) :
    letI := schemeModuleGroundLinear K (f K)
    ModulePresheafCechHOne (Q K hξ a) (U K) →ₗ[K] H K := by
  letI := schemeModuleGroundLinear K (f K)
  exact (normalizationCotangentDerivedToBaseIndexed K).symm.toLinearMap.comp
    (modulePresheafCechHOneFamilyInclusion (P K) (Q K hξ) (j K hξ) (U K) a)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The included classes of a weight presheaf have the indicated
eigenvalue for each actual derived deck map. -/
theorem normalizationDerivedCharacterInclusion_eigen (a g : CoverCharacter)
    (x : ModulePresheafCechHOne (Q K hξ a) (U K)) :
    letI := schemeModuleGroundLinear K (f K)
    normalizationCotangentDerivedDeckMap K hξ g (normalizationDerivedCharacterInclusion K hξ a x) =
      cubicDeckWeight ξ a g • normalizationDerivedCharacterInclusion K hξ a x := by
  letI := schemeModuleGroundLinear K (f K)
  let Q₀ := Q K hξ a
  let E := normalizationCotangentDerivedToBaseIndexed K
  let J := modulePresheafCechMap (j K hξ a) (U K)
  let D := modulePresheafCechMap (normalizationCotangentCharacterDeck K hξ g) (U K)
  let θ := cubicDeckWeight ξ a g
  change E.symm (modulePresheafCechHOneMap D (E (E.symm (modulePresheafCechHOneMap J x)))) =
    θ • E.symm (modulePresheafCechHOneMap J x)
  rw [E.apply_symm_apply, ← E.symm.map_smul]
  apply congrArg E.symm
  let B := cechOneBoundaries (modulePresheafCechDifferentialZero Q₀ (U K))
    (modulePresheafCechDifferentialOne Q₀ (U K)) (modulePresheafCech_square Q₀ (U K))
  obtain ⟨z, rfl⟩ := B.range.mkQ_surjective x
  change modulePresheafCechHOneMap D (modulePresheafCechHOneMap J (Submodule.Quotient.mk z)) =
    θ • modulePresheafCechHOneMap J (Submodule.Quotient.mk z)
  rw [modulePresheafCechHOneMap_apply_mk, modulePresheafCechHOneMap_apply_mk]
  let C := cechOneBoundaries (modulePresheafCechDifferentialZero (P K) (U K))
    (modulePresheafCechDifferentialOne (P K) (U K)) (modulePresheafCech_square (P K) (U K))
  change C.range.mkQ (modulePresheafCechCyclesOneMap D (modulePresheafCechCyclesOneMap J z)) =
    θ • C.range.mkQ (modulePresheafCechCyclesOneMap J z)
  rw [← C.range.mkQ.map_smul]
  apply congrArg C.range.mkQ
  apply Subtype.ext
  funext i k
  exact (z.val i k).property g

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationDerivedCharacterInclusion_reassemble (x : H K) :
    letI := schemeModuleGroundLinear K (f K)
    (∑ a, normalizationDerivedCharacterInclusion K hξ a
      (modulePresheafCechHOneFamilyProjection (P K) (Q K hξ) (j K hξ) (h K hξ) (U K) a
        (normalizationCotangentDerivedToBaseIndexed K x))) = x := by
  letI := schemeModuleGroundLinear K (f K)
  let E := normalizationCotangentDerivedToBaseIndexed K
  apply E.injective
  rw [map_sum]
  have hOnce (a : CoverCharacter) (y : ModulePresheafCechHOne (Q K hξ a) (U K)) :
      E (normalizationDerivedCharacterInclusion K hξ a y) =
        modulePresheafCechHOneFamilyInclusion (P K) (Q K hξ) (j K hξ) (U K) a y :=
    E.apply_symm_apply _
  simp only [hOnce]
  exact modulePresheafCechHOneFamily_reassemble (P K) (Q K hξ) (j K hξ) (h K hξ) (U K) (E x)

end

end Uniruledness.AbelianCover
