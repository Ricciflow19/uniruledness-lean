import Uniruledness.AbelianCover.ToricAnalyticCechCover
import Uniruledness.AbelianCover.ToricCoordinateLaurentStep

/-!
# Mixed coordinate domains on the analytic Čech intersections
-/

namespace Uniruledness.AbelianCover

open Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Y := toricComplexPoints

/-- Coordinates of a vertex chart that must be nonzero on a given
intersection of the analytic vertex opens. -/
def toricCechPuncturedCoordinates (i : MaximalChart) (J : Finset MaximalChart) : Finset (Fin 3) :=
  Finset.univ.filter fun k => chartFacet i k ∉ cechCommonRays J

private theorem mem_toricAnalyticVertexInf (J : Finset MaximalChart) (q : Y) :
    q ∈ J.inf toricAnalyticVertexOpen ↔ ∀ j ∈ J, q ∈ toricAnalyticVertexOpen j := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj hJ => simp [Finset.inf_insert, hJ]

/-- An arbitrary finite analytic Čech intersection, expressed in a
vertex chart, is the coordinate domain for its missing rays. -/
theorem toricComplexVertexMap_mem_analyticCech_intersection (i : MaximalChart)
    (J : Finset MaximalChart) (z : V) :
    toricComplexVertexMap i z ∈ J.inf toricAnalyticVertexOpen ↔
      z ∈ puncturedCoordinates (toricCechPuncturedCoordinates i J) := by
  rw [mem_toricAnalyticVertexInf]
  simp_rw [toricComplexVertexMap_mem_toricAnalyticVertexOpen]
  constructor
  · intro h k hk
    have hOut : chartFacet i k ∉ cechCommonRays J := (Finset.mem_filter.mp hk).2
    rw [mem_cechCommonRays] at hOut
    push_neg at hOut
    obtain ⟨j, hj, hOut⟩ := hOut
    exact h j hj k hOut
  · intro h j hj k hk
    have hOut : chartFacet i k ∉ cechCommonRays J := fun hF => hk (mem_cechCommonRays.mp hF j hj)
    exact h k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hOut⟩)

end

end Uniruledness.AbelianCover
