import Uniruledness.AbelianCover.NormalizationDerivedCharacterEigenspaces
import Uniruledness.AbelianCover.NormalizationInvariantDerivedPullback

/-!
# The deck averages are exactly the pullbacks of base cotangent classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance derivedInvariantRangeIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance derivedInvariantRangeHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev g := p K ≫ f K
private abbrev S := moduleHOne (schemeRelativeCotangentSheaf K (f K))
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf K (g K))

private theorem exists_cubicDeckWeight_ne_one {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (ha : a ≠ 0) : ∃ g, cubicDeckWeight ξ a g ≠ 1 := by
  by_contra! all
  apply ha
  funext i
  have hi : cubicDeckWeight ξ a (Pi.single i 1) = ξ ^ (a i).val := by
    unfold cubicDeckWeight
    congr 2
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hv : ξ ^ (a i).val = ξ ^ ((0 : ZMod 3).val) := by
    simpa only [hi, ZMod.val_zero, pow_zero] using all (Pi.single i 1)
  apply ZMod.val_injective
  exact hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hv

variable {ξ : K} (hξ : IsPrimitiveRoot ξ 3)

set_option maxRecDepth 6144 in
set_option maxHeartbeats 8700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Averaging preserves an included class of the trivial character and
vanishes on each nontrivial summand. -/
theorem normalizationDerivedDeckAverage_characterInclusion (a : CoverCharacter)
    (x : ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K)) :
    letI := schemeModuleGroundLinear K (g K)
    normalizationCotangentDerivedDeckAverage K hξ (normalizationDerivedCharacterInclusion K hξ a x) =
      if a = 0 then normalizationDerivedCharacterInclusion K hξ a x else 0 := by
  letI := schemeModuleGroundLinear K (g K)
  by_cases ha : a = 0
  · subst a
    rw [if_pos rfl]
    apply normalizationCotangentDerivedDeckAverage_of_fixed
    intro j
    rw [normalizationDerivedCharacterInclusion_eigen, show cubicDeckWeight ξ 0 j = 1 by simp [cubicDeckWeight],
      one_smul]
  · rw [if_neg ha]
    obtain ⟨j, hj⟩ := exists_cubicDeckWeight_ne_one K hξ a ha
    let y := normalizationDerivedCharacterInclusion K hξ a x
    let A : H K →ₗ[K] H K := normalizationCotangentDerivedDeckAverage K hξ
    have he : normalizationCotangentDerivedDeckMap K hξ j y = cubicDeckWeight ξ a j • y :=
      normalizationDerivedCharacterInclusion_eigen K hξ a j x
    have h : cubicDeckWeight ξ a j • A y = A y :=
      ((A.map_smul (cubicDeckWeight ξ a j) y).symm.trans (congrArg A he.symm)).trans
        (normalizationCotangentDerivedDeckAverage_deck K hξ y j)
    have h₀ : (cubicDeckWeight ξ a j - 1) • A y = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.mpr h
    exact (smul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr hj)

private abbrev T := toricCechChartOpen K
private abbrev Q := normalizationCotangentCharacterPresheaf K hξ
private abbrev J := normalizationCotangentCharacterInclusion K hξ

private def trivialProjection (x : H K) :
    ModulePresheafCechHOne (Q K hξ 0) (T K) := by
  letI := schemeModuleGroundLinear K (g K)
  exact modulePresheafCechHOneFamilyProjection (normalizationCotangentPresheafOnBase K)
    (Q K hξ) (J K hξ) (normalizationCotangentCharacterAssembly_bijective K hξ) (T K) 0
      (normalizationCotangentDerivedToBaseIndexed K x)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationDerivedDeckAverage_eq_trivial (x : H K) :
    letI := schemeModuleGroundLinear K (g K)
    normalizationCotangentDerivedDeckAverage K hξ x =
      normalizationDerivedCharacterInclusion K hξ 0 (trivialProjection K hξ x) := by
  letI := schemeModuleGroundLinear K (g K)
  let A := normalizationCotangentDerivedDeckAverage K hξ
  let v := modulePresheafCechHOneFamilyProjection (normalizationCotangentPresheafOnBase K)
    (Q K hξ) (J K hξ) (normalizationCotangentCharacterAssembly_bijective K hξ) (T K)
  let E := normalizationCotangentDerivedToBaseIndexed K
  have h : A x = A (∑ a, normalizationDerivedCharacterInclusion K hξ a (v a (E x))) :=
    congrArg A (normalizationDerivedCharacterInclusion_reassemble K hξ x).symm
  rw [h, map_sum]
  change (∑ a, normalizationCotangentDerivedDeckAverage K hξ
    (normalizationDerivedCharacterInclusion K hξ a (v a (E x)))) = _
  simp only [normalizationDerivedDeckAverage_characterInclusion]
  rw [Finset.sum_eq_single 0]
  · simp [trivialProjection, v, E]
  · intro a _ ha
    simp [ha]
  · simp

private def basePullback :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (g K)
    S K →ₗ[K] H K := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  letI : IsFinite (p K) := toricKummerCoverMap_isFinite K (hBranchRatio K)
  exact affineCoverCotangentDerivedHOnePullback K (f K) (p K) (T K)
    (toricCechIntersection_isAffine K) (toricCechChartOpen_iSup K)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem basePullback_eq_trivial (x : S K) :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (g K)
    basePullback K x = normalizationDerivedCharacterInclusion K hξ 0
      (normalizationCotangentDerivedHOneTrivialCharacterEquiv K hξ x) := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  change normalizationCotangentDerivedHOneEquiv K
    (schemeCotangentCechHOnePullback (K := K) (p := p K) (U := T K) (f := f K)
      ((toricBaseCotangentDerivedHOneEquiv K).symm x)) = _
  rw [normalizationCotangentCechHOnePullback_factor K hξ]
  rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The image of the actual pullback in algebraic cotangent cohomology
is the whole invariant subspace for the geometric deck maps. -/
theorem normalizationCotangentDerivedPullback_range_eq_average :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (g K)
    letI : IsFinite (p K) := toricKummerCoverMap_isFinite K (hBranchRatio K)
    (affineCoverCotangentDerivedHOnePullback K (f K) (p K) (T K)
      (toricCechIntersection_isAffine K) (toricCechChartOpen_iSup K)).range =
      (normalizationCotangentDerivedDeckAverage K hξ).range := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  let A := normalizationCotangentDerivedDeckAverage K hξ
  change (basePullback K).range = A.range
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨basePullback K x, ?_⟩
    rw [basePullback_eq_trivial K hξ]
    exact (normalizationDerivedDeckAverage_characterInclusion K hξ 0 _).trans (if_pos rfl)
  · rintro _ ⟨x, rfl⟩
    let E := normalizationCotangentDerivedHOneTrivialCharacterEquiv K hξ
    refine ⟨E.symm (trivialProjection K hξ x), ?_⟩
    rw [basePullback_eq_trivial K hξ, E.apply_symm_apply, normalizationDerivedDeckAverage_eq_trivial K hξ]

end

end Uniruledness.AbelianCover
