import Uniruledness.AbelianCover.NormalizationExceptionalDivisorProduct

/-!
# The exceptional preimage is the disjoint union of its sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev G := ULift CoverCharacter

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private theorem productIdeal_support_iff (q : Z) (J : Finset G) :
    q ∈ (∏ a ∈ J, (R.sheet a).ker).support ↔ ∃ a ∈ J, q ∈ (R.sheet a).ker.support := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp
    change q ∉ (∅ : Set Z)
    simp
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Scheme.IdealSheafData.support_mul]
    change (q ∈ (R.sheet a).ker.support ∨ q ∈ (∏ k ∈ J, (R.sheet k).ker).support) ↔ _
    rw [ih]
    simp only [Finset.mem_insert]
    aesop

/-- A point over the ray-zero boundary lies on an exceptional sheet,
and each sheet lies over that boundary. -/
theorem projection_mem_rayZero_iff_exists_sheet (q : Z) :
    p q ∈ rayBoundarySet ℂ 0 ↔ ∃ a : G, q ∈ (R.sheet a).ker.support := by
  have hSupp : q ∈ ((rayBoundaryIdeal ℂ 0).comap p).support ↔ p q ∈ rayBoundarySet ℂ 0 := by
    rw [Scheme.IdealSheafData.support_comap]
    change p q ∈ ((rayBoundaryIdeal ℂ 0).support : Set (toricScheme ℂ)) ↔ _
    rw [rayBoundaryIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [← hSupp, ← R.productIdeal]
  simpa only [Finset.mem_univ, true_and] using R.productIdeal_support_iff q Finset.univ

/-- The exceptional sheet through a point over the boundary is unique. -/
theorem projection_mem_rayZero_existsUnique_sheet (q : Z) (hq : p q ∈ rayBoundarySet ℂ 0) :
    ∃! a : G, q ∈ (R.sheet a).ker.support := by
  obtain ⟨a, ha⟩ := (R.projection_mem_rayZero_iff_exists_sheet q).mp hq
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra h
  exact (Set.disjoint_left.mp (R.disjointSupport h)) hb ha

/-- The scheme open obtained by removing all exceptional sheets except
the one specified by the given character. -/
def exceptionalOtherSheetsOpen (a : G) : Z.Opens := by
  classical
  exact ⟨((∏ j ∈ Finset.univ.erase a, (R.sheet j).ker).support : Set Z)ᶜ,
    (∏ j ∈ Finset.univ.erase a, (R.sheet j).ker).support.isClosed.isOpen_compl⟩

/-- Membership in this open excludes all other exceptional sheets. -/
theorem mem_exceptionalOtherSheetsOpen_iff (a : G) (q : Z) :
    q ∈ R.exceptionalOtherSheetsOpen a ↔ ∀ b : G, b ≠ a → q ∉ (R.sheet b).ker.support := by
  classical
  change q ∉ (∏ j ∈ Finset.univ.erase a, (R.sheet j).ker).support ↔ _
  rw [R.productIdeal_support_iff]
  simp

/-- Every point on one exceptional sheet lies in the open avoiding the others. -/
theorem exceptionalSheet_mem_exceptionalOtherSheetsOpen (a : G) (q : Z)
    (hq : q ∈ (R.sheet a).ker.support) : q ∈ R.exceptionalOtherSheetsOpen a :=
  (R.mem_exceptionalOtherSheetsOpen_iff a q).mpr fun b hb h => (Set.disjoint_left.mp (R.disjointSupport hb)) h hq

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
