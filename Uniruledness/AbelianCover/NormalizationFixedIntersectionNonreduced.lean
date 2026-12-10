import Uniruledness.AbelianCover.NormalizationBoundaryIntersectionLength
import Uniruledness.AbelianCover.NormalizationFixedIntersectionBranchValues

/-!
# Nonreduced structure at a fixed triple boundary intersection
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual pullback of the fixed triple boundary intersection
on chart zero has nonreduced structure. -/
theorem hBranchNormalization_fixedBoundaryIntersection_not_isReduced
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ¬ AlgebraicGeometry.IsReduced
      (pullback (boundaryIntersectionInclusion K (chartFacets 0)) (toricKummerCoverMap K (hBranchRatio K))) := by
  let s := (maximalChartOriginEvaluation K 0).toRingHom ∘ hBranchChartSections K 0
  obtain ⟨e, _, _⟩ := hBranchNormalization_maximalBoundaryIntersection_length K 0 hζ
  obtain ⟨r, hn, hr⟩ := hBranchFixedIntersectionFiber_nonzero_cubeZero K
  intro h
  letI := h
  letI : IsOpenImmersion e.inv := inferInstance
  letI : _root_.IsReduced (BranchAlgebra s) := (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion e.inv)
  exact hn (_root_.IsReduced.eq_zero r ⟨3, hr⟩)

end Uniruledness.AbelianCover
