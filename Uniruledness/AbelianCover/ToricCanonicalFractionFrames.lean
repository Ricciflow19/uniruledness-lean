import Uniruledness.AbelianCover.CanonicalCubeRationalFrames
import Uniruledness.AbelianCover.ToricCanonicalChartDeterminant

/-!
# Comparing affine canonical monomials in the common function field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance toricCanonicalFractionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev torusFace : FanFace := ⟨∅, ⟨0, Finset.empty_subset _⟩⟩

/-- The regular canonical monomial of a maximal chart, viewed in the
common function field of the toric base. -/
def toricCanonicalChartFunction (i : MaximalChart) : F K :=
  branchLogFaceFieldMap K (maximalFace i) (toricCanonicalChartMonomial K i)

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular canonical monomial has precisely the canonical Cartier
transition relative to the monomial at chart zero. -/
theorem toricCanonicalChartFunction_common (i : MaximalChart) :
    toricCanonicalChartFunction K i =
      (toricFunctionFieldCartierFrame K (fun _ => -1) i : F K) * toricCanonicalChartFunction K 0 := by
  let s := torusFace
  let h (j : MaximalChart) : s.val ⊆ chartFacets j := Finset.empty_subset _
  have hKey (j : MaximalChart) :
      branchLogFaceFieldMap K s (restrictChartRing K (h j) (toricCanonicalChartMonomial K j)) =
        toricCanonicalChartFunction K j :=
    RingHom.congr_fun (affineFaceFunctionFieldMap_restriction K s (maximalFace j) (h j))
      (toricCanonicalChartMonomial K j)
  rw [← hKey i, ← hKey 0, toricCanonicalChartMonomial_transition K (h 0) (h i), map_mul] <;> rfl

variable [CharZero (F K)]

/-- Correcting the actual affine canonical monomial by the branch
product gives the cubed rational frame, with the fixed chart-zero
monomial as its common normalization. -/
theorem toricCanonicalChartFunction_cubed_branch_correction (i : MaximalChart) :
    (toricCanonicalChartFunction K i) ^ 3 / (∏ j : Fin 4, hBranchFunctionFieldValue K i j) ^ 2 =
      (toricCanonicalChartFunction K 0) ^ 3 * canonicalCubeRationalFrame K i := by
  rw [toricCanonicalChartFunction_common K i, mul_pow,
    mul_comm ((toricFunctionFieldCartierFrame K (fun _ => -1) i : F K) ^ 3)
      (toricCanonicalChartFunction K 0 ^ 3), mul_div_assoc] <;> rfl

end

end Uniruledness.AbelianCover
