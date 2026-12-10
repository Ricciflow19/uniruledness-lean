import Uniruledness.AbelianCover.NormalizationCotangentDerivedDeckAction

/-!
# Averaging the geometric action on algebraic cotangent cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance derivedDeckAverageIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance derivedDeckAverageHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev f := toricKummerCoverMap K (hBranchRatio K) ≫ toricStructureMap K
private abbrev W := moduleHOne (schemeRelativeCotangentSheaf K (f K))

/-- The average of the 27 actual deck maps on algebraic cotangent cohomology. -/
def normalizationCotangentDerivedDeckAverage {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (f K)
    W K →ₗ[K] W K := by
  letI := schemeModuleGroundLinear K (f K)
  exact (27 : K)⁻¹ • ∑ g : CoverCharacter, normalizationCotangentDerivedDeckMap K hξ g

theorem normalizationCotangentDerivedDeckAverage_apply {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (x : W K) :
    letI := schemeModuleGroundLinear K (f K)
    normalizationCotangentDerivedDeckAverage K hξ x =
      (27 : K)⁻¹ • ∑ g : CoverCharacter, normalizationCotangentDerivedDeckMap K hξ g x := by
  letI := schemeModuleGroundLinear K (f K)
  simp only [normalizationCotangentDerivedDeckAverage, LinearMap.smul_apply, LinearMap.sum_apply]

set_option backward.isDefEq.respectTransparency false in
theorem normalizationCotangentDerivedDeckAverage_fixed {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (x : W K) (g : CoverCharacter) :
    letI := schemeModuleGroundLinear K (f K)
    normalizationCotangentDerivedDeckMap K hξ g (normalizationCotangentDerivedDeckAverage K hξ x) =
      normalizationCotangentDerivedDeckAverage K hξ x := by
  letI := schemeModuleGroundLinear K (f K)
  let D := normalizationCotangentDerivedDeckMap K hξ
  have h (j : CoverCharacter) : D g (D j x) = D (g + j) x :=
    (DFunLike.congr_fun (normalizationCotangentDerivedDeckMap_add K hξ g j) x).symm
  have hSum : (∑ j : CoverCharacter, D (g + j) x) = ∑ j : CoverCharacter, D j x :=
    Equiv.sum_comp (Equiv.addLeft g) (fun j => D j x)
  simp only [normalizationCotangentDerivedDeckAverage_apply]
  change D g ((27 : K)⁻¹ • ∑ j, D j x) = (27 : K)⁻¹ • ∑ j, D j x
  rw [map_smul, map_sum]
  simp_rw [h]
  rw [hSum]

set_option backward.isDefEq.respectTransparency false in
/-- Averaging is unchanged if the class is first moved by a deck transformation. -/
theorem normalizationCotangentDerivedDeckAverage_deck {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (x : W K) (g : CoverCharacter) :
    letI := schemeModuleGroundLinear K (f K)
    normalizationCotangentDerivedDeckAverage K hξ (normalizationCotangentDerivedDeckMap K hξ g x) =
      normalizationCotangentDerivedDeckAverage K hξ x := by
  letI := schemeModuleGroundLinear K (f K)
  let D := normalizationCotangentDerivedDeckMap K hξ
  have h (j : CoverCharacter) : D j (D g x) = D (j + g) x :=
    (DFunLike.congr_fun (normalizationCotangentDerivedDeckMap_add K hξ j g) x).symm
  have hSum : (∑ j : CoverCharacter, D (j + g) x) = ∑ j : CoverCharacter, D j x :=
    Equiv.sum_comp (Equiv.addRight g) (fun j => D j x)
  simp only [normalizationCotangentDerivedDeckAverage_apply]
  change (27 : K)⁻¹ • ∑ j, D j (D g x) = (27 : K)⁻¹ • ∑ j, D j x
  simp_rw [h]
  rw [hSum]

set_option backward.isDefEq.respectTransparency false in
theorem normalizationCotangentDerivedDeckAverage_of_fixed {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (x : W K) :
    letI := schemeModuleGroundLinear K (f K)
    (∀ g, normalizationCotangentDerivedDeckMap K hξ g x = x) →
      normalizationCotangentDerivedDeckAverage K hξ x = x := by
  letI := schemeModuleGroundLinear K (f K)
  intro hx
  rw [normalizationCotangentDerivedDeckAverage_apply]
  simp_rw [hx]
  rw [Finset.sum_const, Finset.card_univ, coverCharacter_card, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  have h : (27 : K)⁻¹ * ((27 : ℕ) : K) = 1 := by norm_num
  rw [h, one_smul]

/-- The range of the average consists precisely of the fixed
algebraic cotangent cohomology classes. -/
theorem normalizationCotangentDerivedDeckAverage_range {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (x : W K) :
    letI := schemeModuleGroundLinear K (f K)
    x ∈ (normalizationCotangentDerivedDeckAverage K hξ).range ↔
      ∀ g, normalizationCotangentDerivedDeckMap K hξ g x = x := by
  letI := schemeModuleGroundLinear K (f K)
  constructor
  · rintro ⟨y, rfl⟩
    exact normalizationCotangentDerivedDeckAverage_fixed K hξ y
  · intro h
    exact ⟨x, normalizationCotangentDerivedDeckAverage_of_fixed K hξ x h⟩

end

end Uniruledness.AbelianCover
