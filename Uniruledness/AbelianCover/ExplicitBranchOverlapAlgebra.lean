import Uniruledness.AbelianCover.ExplicitBranchCharacterTransitions

/-!
# The restriction to an overlap as a ring homomorphism
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [CommRing K]

private def branchAlgebraCongr {R : Type*} [CommRing R] {s t : Fin 4 → R} (h : s = t) :
    BranchAlgebra s ≃+* BranchAlgebra t := h ▸ RingEquiv.refl (BranchAlgebra s)

private theorem branchAlgebraCongr_apply {R : Type*} [CommRing R]
    {s t : Fin 4 → R} (h : s = t) (x : BranchAlgebra s) : branchAlgebraCongr h x = x := by
  cases h
  rfl

/-- Restriction from the right chart, followed by changing to the left
frame, is a ring map into the left-frame overlap character algebra. -/
def hBranchOverlapFromRightHom (i j : MaximalChart) :
    BranchAlgebra (hBranchChartSections K j) →+*
      BranchAlgebra ((restrictChartRing K (Finset.inter_subset_left :
        chartFacets i ∩ chartFacets j ⊆ chartFacets i)) ∘ hBranchChartSections K i) :=
  let f := (restrictChartRing K (Finset.inter_subset_right :
    chartFacets i ∩ chartFacets j ⊆ chartFacets j)).toRingHom
  let s := hBranchChartSections K j
  let v := divisorTransition K (boundaryDivisor 5) (Finset.inter_subset_left :
    chartFacets i ∩ chartFacets j ⊆ chartFacets i) Finset.inter_subset_right
  (branchAlgebraCongr (hBranchChartSections_overlap K i j)).toRingHom.comp
    ((branchFrameEquiv (f ∘ s) v).toRingHom.comp (branchAlgebraMap f s))

theorem hBranchOverlapFromRightHom_apply (i j : MaximalChart)
    (x : BranchAlgebra (hBranchChartSections K j)) :
    hBranchOverlapFromRightHom K i j x = hBranchOverlapFromRight K i j x :=
  branchAlgebraCongr_apply _ _

theorem hBranchOverlapFromRightHom_coordinate (i j : MaximalChart)
    (x : BranchAlgebra (hBranchChartSections K j)) (a : CoverCharacter) :
    branchAlgebraCoordinates _ (hBranchOverlapFromRightHom K i j x) a =
      (divisorTransition K (branchCharacterDivisor a) (Finset.inter_subset_left :
        chartFacets i ∩ chartFacets j ⊆ chartFacets i) Finset.inter_subset_right :
        ChartRing K (chartFacets i ∩ chartFacets j)) *
      restrictChartRing K Finset.inter_subset_right (branchAlgebraCoordinates _ x a) := by
  rw [hBranchOverlapFromRightHom_apply, hBranchOverlapFromRight_coordinate]

end

end Uniruledness.AbelianCover
