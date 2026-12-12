import Uniruledness.AbelianCover.ExplicitBranchChartValues
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Mathlib.Analysis.Complex.Basic

/-!
# Branch intersections on an explicit affine slice
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

private def intercept : Fin 4 → ℂ := ![0, 2, 1, 3]
private def slope : Fin 4 → ℂ := ![0, 1, 2, 5]

set_option maxHeartbeats 5500000 in
private theorem branchSlice_value (x y : ℂ) (b : Fin 4) :
    MvPolynomial.aeval ![x, 1, y] (hBranchPolynomialSection ℂ 0 b) =
      y + intercept b + slope b * x := by
  let z : Fin 3 → ℂ := ![x, 1, y]
  let F : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval z).toRingHom
  change F (maximalChartRingEquiv ℂ 0 ((hBranchSection ℂ b).onChart 0)) = _
  rw [hBranchSection_map_chartValue]
  have hF : (fun j : Fin 3 => F (MvPolynomial.X j)) = z := by
    funext j
    exact MvPolynomial.aeval_X z j
  rw [hF]
  fin_cases b <;>
    norm_num [z, intercept, slope, hBranchChartValue, hBranchCoefficient, hBranchExponentTable,
      Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

/-- Every branch divisor has a complex point away from the other three. -/
theorem hBranchPolynomialSections_exists_exact_single_complexZero (a : Fin 4) :
    ∃ z : Fin 3 → ℂ, ∀ b : Fin 4,
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ 0 b) = 0 ↔ b = a := by
  refine ⟨![0, 1, -intercept a], fun b => ?_⟩
  rw [branchSlice_value]
  fin_cases a <;> fin_cases b <;> norm_num [intercept, slope]

set_option maxHeartbeats 7000000 in
/-- Every pair of distinct branches meets at a complex point avoiding the
other two branches. These points all lie on the same explicit affine slice. -/
theorem hBranchPolynomialSections_exists_exact_pair_complexZero (a b : Fin 4) (hab : a ≠ b) :
    ∃ z : Fin 3 → ℂ, ∀ j : Fin 4,
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ 0 j) = 0 ↔ j = a ∨ j = b := by
  let x := (intercept b - intercept a) / (slope a - slope b)
  let y := -(intercept a + slope a * x)
  have hDenom : slope a - slope b ≠ 0 := by
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | norm_num [slope]
  have hA : y + intercept a + slope a * x = 0 := by dsimp [y]; ring
  have hB : y + intercept b + slope b * x = 0 := by
    dsimp only [y, x]
    field_simp [hDenom]
    ring
  refine ⟨![x, 1, y], fun j => ?_⟩
  rw [branchSlice_value]
  constructor
  · intro h
    by_contra! hOther
    have hDet : (intercept j - intercept a) * (slope a - slope b) +
        (slope j - slope a) * (intercept b - intercept a) ≠ 0 := by
      fin_cases a <;> fin_cases b <;> fin_cases j <;>
        first | exact (hab rfl).elim | exact (hOther.1 rfl).elim | exact (hOther.2 rfl).elim |
          norm_num [intercept, slope]
    apply hDet
    dsimp only [y, x] at h
    field_simp [hDenom] at h
    linear_combination h
  · rintro (rfl | rfl)
    · exact hA
    · exact hB

end Uniruledness.AbelianCover
