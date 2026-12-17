import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Uniruledness.AppendixA.ComplexProjectiveCoordinateTopology

/-!
# Holomorphic changes of coordinates in complex projective space
-/

namespace Uniruledness.AppendixA

open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev V (i : I) := {k : I // k ≠ i} → ℂ

/-- The normalized ratios in a second projective coordinate chart. -/
def complexProjectiveCoordinateTransition (i j : I) (z : V i) : V j :=
  fun k => complexProjectiveChartVector i z k.val / complexProjectiveChartVector i z j

set_option backward.isDefEq.respectTransparency false in
/-- Normalizing in either of the two overlapping charts gives the same
projective point. -/
theorem complexProjectiveCoordinateMap_change (i j : I) (z : V i)
    (hj : complexProjectiveChartVector i z j ≠ 0) :
    complexProjectiveCoordinateMap j (complexProjectiveCoordinateTransition i j z) =
      complexProjectiveCoordinateMap i z := by
  let v := complexProjectiveChartVector i z
  unfold complexProjectiveCoordinateMap
  symm
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨v j, ?_⟩
  funext k
  change v j * complexProjectiveChartVector j (complexProjectiveCoordinateTransition i j z) k = v k
  by_cases hk : k = j
  · subst k
    simp [complexProjectiveChartVector]
  · rw [complexProjectiveChartVector, dif_neg hk]
    change v j * (v k / v j) = v k
    rw [mul_comm, div_mul_cancel₀ _ hj]

set_option backward.isDefEq.respectTransparency false in
theorem complexProjectiveCoordinateMap_mem_range_iff (i j : I) (z : V i) :
    complexProjectiveCoordinateMap i z ∈ Set.range (complexProjectiveCoordinateMap j) ↔
      complexProjectiveChartVector i z j ≠ 0 := by
  constructor
  · rintro ⟨w, hw⟩
    unfold complexProjectiveCoordinateMap at hw
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hw
    have h := congrFun ht j
    change t * complexProjectiveChartVector i z j = complexProjectiveChartVector j w j at h
    intro hZ
    rw [hZ, mul_zero] at h
    exact (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [complexProjectiveChartVector] using h)
  · intro h
    exact ⟨complexProjectiveCoordinateTransition i j z, complexProjectiveCoordinateMap_change i j z h⟩

private theorem complexProjectiveChartVector_analyticAt (i k : I) (z : V i) :
    AnalyticAt ℂ (fun w : V i => complexProjectiveChartVector i w k) z := by
  by_cases h : k = i
  · simpa only [complexProjectiveChartVector, dif_pos h] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : V i => (1 : ℂ)) z)
  · let L : V i →L[ℂ] ℂ := ContinuousLinearMap.proj ⟨k, h⟩
    simp only [complexProjectiveChartVector, dif_neg h]
    exact L.analyticAt z

/-- The change between two ordinary projective charts is holomorphic
on their overlap. -/
theorem complexProjectiveCoordinateTransition_analyticAt (i j : I) (z : V i)
    (hj : complexProjectiveChartVector i z j ≠ 0) :
    AnalyticAt ℂ (complexProjectiveCoordinateTransition i j) z := by
  apply AnalyticAt.pi
  intro k
  exact (complexProjectiveChartVector_analyticAt i k.val z).div
    (complexProjectiveChartVector_analyticAt i j z) hj

end

end Uniruledness.AppendixA
