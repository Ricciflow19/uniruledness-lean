import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Uniruledness.AppendixA.ChartGeneration
import Uniruledness.AppendixA.ChowIntersections

/-!
# Toric data used in the admissibility argument

This file records the real inequalities and the chart and wall statements
for the particular classes in (S1)–(S3).
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry

theorem hCharacter_eq_zero_on_boundaryZeroChart (i : MaximalChart) (hi : 0 ∈ chartFacets i) :
    divisorLocalCharacter (boundaryDivisor 5) i = 0 := by
  have h05 (i : MaximalChart) : 0 ∈ chartFacets i → 5 ∉ chartFacets i := by
    fin_cases i <;> decide
  apply divisorLocalCharacter_eq_of_zero_on_chart
  intro a ha
  have hn : (5 : Fin 6) ≠ a := fun he => h05 i hi (by rwa [he])
  simp [boundaryDivisor, hn]

theorem hCharacter_eq_zero_at_boundaryZero (R : Type*) [CommRing R] (i : MaximalChart)
    (x : faceScheme R (chartFacets i)) (hx : maximalChartInclusion R i x ∈ rayBoundarySet R 0) :
    divisorLocalCharacter (boundaryDivisor 5) i = 0 := by
  apply hCharacter_eq_zero_on_boundaryZeroChart
  by_contra hi
  have hz := (maximalChartInclusion_mem_rayBoundarySet_iff R 0 i x).mp hx
  rw [chartRayZero_eq_empty_of_notMem R Finset.Subset.rfl hi] at hz
  exact hz

theorem hTransition_eq_one_on_boundaryZeroCharts (R : Type*) [CommRing R] {i j : MaximalChart}
    (hi : 0 ∈ chartFacets i) (hj : 0 ∈ chartFacets j) :
    divisorTransition R (boundaryDivisor 5)
      (Finset.inter_subset_left : chartFacets i ∩ chartFacets j ⊆ chartFacets i) Finset.inter_subset_right = 1 := by
  unfold divisorTransition
  exact characterUnit_eq_one_of_zero R _ (by
    rw [hCharacter_eq_zero_on_boundaryZeroChart i hi, hCharacter_eq_zero_on_boundaryZeroChart j hj, sub_self]) _

theorem h_has_chart_generators (R : Type*) [CommRing R] [Nontrivial R] (i : MaximalChart) :
    ∃ σ : ToricSection R (boundaryDivisor 5), σ.onChart i = 1 := by
  apply (ToricSection.exists_one_on_each_chart_iff R _).mpr
  decide

/-- The cone spanned over the reals by the three effective boundary classes. -/
def realEffectiveBoundaryCone : Set (ℝ × ℝ × ℝ) :=
  {u | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ u = (-2 * a + c, a + b - c, -b + c)}

theorem mem_realEffectiveBoundaryCone_iff (x y z : ℝ) :
    (x, y, z) ∈ realEffectiveBoundaryCone ↔
      0 ≤ y + z ∧ 0 ≤ x + 2 * y + z ∧ 0 ≤ x + 2 * y + 2 * z := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hz⟩ := h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨y + z, x + 2 * y + z, x + 2 * y + 2 * z, ha, hb, hc, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

theorem l_notMem_realEffectiveBoundaryCone : (-1, 0, (2 : ℝ) / 3) ∉ realEffectiveBoundaryCone := by
  rw [mem_realEffectiveBoundaryCone_iff]
  norm_num

def realWallDegree (x y z : ℝ) (c : Ray) : ℝ :=
  (c.x : ℝ) * x + (c.y : ℝ) * y + (c.z : ℝ) * z

/-- Strict positivity on the real wall classes. -/
theorem realWallDegree_pos_iff (x y z : ℝ) :
    (∀ c ∈ invariantCurveClasses, 0 < realWallDegree x y z c) ↔ 0 < x ∧ 0 < y ∧ 0 < z := by
  rw [invariantCurveClasses_eq]
  constructor
  · intro h
    exact ⟨by simpa [realWallDegree] using h ⟨1, 0, 0⟩ (by simp),
      by simpa [realWallDegree] using h ⟨0, 1, 0⟩ (by simp),
      by simpa [realWallDegree] using h ⟨0, 0, 1⟩ (by simp)⟩
  · rintro ⟨hx, hy, hz⟩ c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [realWallDegree] <;> positivity

theorem l_intersectionPolynomial_pos (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < (2 / 3 : ℝ) * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z) := by
  positivity

theorem namedWallCurve_geometricDegrees (R : Type*) [CommRing R] [IsDomain R] :
    indexedWall 0 = (0, 2) ∧ indexedWall 3 = (1, 3) ∧
    wallBoundaryDegree R 0 0 = -2 ∧ wallCombinationDegree R (fun _ => 1) 0 = 1 ∧
    wallBoundaryDegree R 3 5 = 1 := by
  rw [wallBoundaryDegree_eq_coefficient, wallBoundaryDegree_eq_coefficient,
    wallCombinationDegree_eq_pairing, wallNumericalClass_eq_curveClass]
  decide

end Uniruledness.AppendixA
