import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryFormRestriction

/-!
# The global restriction integral as a sum over projected exceptional sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev G := ULift CoverCharacter
private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)

namespace ExceptionalSheetBoundaryAtlas

variable {R : NormalizationExceptionalDivisorAtlas} {a : G} (F : ExceptionalSheetBoundaryAtlas R a)

/-- Integral of the restricted compatible four-form on a single
sheet, in its projected toric boundary charts. -/
def boundaryIntegral (β : smoothCompatibleChartForms (c R) (A R) 4) (v : Module.Basis (Fin 4) ℝ X) : ℝ :=
  ∑ i : F.indices, ∫ x in (F.data i).restrictionChart.target,
    R.boundarySheetWeight a i.val ((F.data i).restrictionChart.symm x) * (F.restrictForms 4 β).val i x v

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normal contribution in one ambient chart equals its projected
boundary integral. -/
theorem local_boundaryIntegral_eq
    (β : smoothCompatibleChartForms (c R) (A R) 4) (k : Fin 3) (v : Module.Basis (Fin 4) ℝ X)
    (i : F.indices) :
    R.exceptionalRestrictionChartIntegral β (rayZeroNormalRealBasis k v) v i.val (F.data i) =
      ∫ x in (F.data i).restrictionChart.target,
        R.boundarySheetWeight a i.val ((F.data i).restrictionChart.symm x) * (F.restrictForms 4 β).val i x v := by
  let D := F.data i
  rw [R.exceptionalRestrictionChartIntegral_oriented β k v i.val D, ← D.restrictionChart_target]
  apply setIntegral_congr_fun D.restrictionChart.open_target.measurableSet
  intro x hx
  let L := F.tangentInclusion i
  change (R.weight i.val ((c R i.val).symm (L x)) • β.val i.val (L x)) (fun j => L (v j)) =
    R.weight i.val ((R.sheetHomeomorph a).symm (D.restrictionChart.symm x)).val *
      β.val i.val (L x) (fun j => L (v j))
  rw [(F.tangentInclusion_in_chart i x hx).2]
  rfl

end ExceptionalSheetBoundaryAtlas

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global exceptional restriction pairing is (-4π) times the
sum of the integrals of the restricted forms on the twenty-seven sheets. -/
theorem exceptionalRestrictionIntegral_eq_sum_boundaryIntegral
    (β : smoothCompatibleChartForms (c R) (A R) 4)
    (k : Fin 3) (v : Module.Basis (Fin 4) ℝ X)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i))
    (hClosed : ∀ i y, y ∈ (c R i).target → extDeriv (β.val i) y = 0) :
    ∃ F : ∀ a : G, ExceptionalSheetBoundaryAtlas R a,
      (∑ i, ∫ y in (c R i).target, coordinateWedgeTwo
        (hermitianLineCurvature (R.boundaryPreimageMetric.density i) y)
        (R.weight i ((c R i).symm y) • β.val i y) (rayZeroNormalRealBasis k v)) =
      (∑ a : G, (F a).boundaryIntegral β v) * (-4 * Real.pi) := by
  classical
  let F (a : G) := Classical.choice (R.exceptionalSheetBoundaryAtlas_nonempty hAdapted a)
  let b := rayZeroNormalRealBasis k v
  let u (i : R.indices) : ℝ := if h : Nonempty (NormalizationRayZeroFrameData R i) then
    R.exceptionalRestrictionChartIntegral β b v i (Classical.choice h) else 0
  have hIndex (a : G) :
      (F a).indices = Finset.univ.filter (fun i : R.indices => i ∈ (F a).indices) := by
    ext i
    simp
  have hGroup : (∑ a : G, ∑ i ∈ (F a).indices, u i) = ∑ i : R.indices, u i := by
    have hFilter (a : G) : (∑ i ∈ (F a).indices, u i) =
        ∑ i : R.indices, if i ∈ (F a).indices then u i else 0 := by
      rw [← Finset.sum_filter, ← hIndex]
    simp_rw [hFilter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Nonempty (NormalizationRayZeroFrameData R i)
    · let a := (Classical.choice hi).sheet
      have hMem : i ∈ (F a).indices := ((F a).indices_iff i).mpr ⟨hi, rfl⟩
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a), ite_eq_left hMem]
      intro a' _ hne
      rw [ite_eq_right]
      intro hp
      obtain ⟨hj, hj'⟩ := ((F a').indices_iff i).mp hp
      exact hne hj'.symm
    · simp [u, hi]
  have hWhole := R.exceptionalRestrictionIntegral_eq β b v hAdapted hClosed
  change (∑ i, ∫ y in (c R i).target, coordinateWedgeTwo
    (hermitianLineCurvature (R.boundaryPreimageMetric.density i) y)
    (R.weight i ((c R i).symm y) • β.val i y) b) = (∑ i, u i) * (-4 * Real.pi) at hWhole
  refine ⟨F, hWhole.trans ?_⟩
  rw [← hGroup]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_coe_sort (F a).indices]
  apply Finset.sum_congr rfl
  intro i _
  have hN : Nonempty (NormalizationRayZeroFrameData R i.val) := ⟨(F a).data i⟩
  have hD := (F a).data_is_chosen i
  change u i.val = _
  dsimp only [u]
  rw [dite_eq_left hN, ← hD]
  exact (F a).local_boundaryIntegral_eq β k v i

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
