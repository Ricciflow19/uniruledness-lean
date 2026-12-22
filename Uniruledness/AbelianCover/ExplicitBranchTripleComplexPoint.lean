import Mathlib.Analysis.Complex.Polynomial.Basic
import Uniruledness.AbelianCover.ExplicitBranchScrollCharts
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts

/-!
# A complex point where exactly three explicit branch sections vanish
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

set_option maxHeartbeats 4500000 in
/-- The first maximal chart contains a common zero of branch sections
0, 1 and 2. The fourth section does not vanish there. -/
theorem hBranchPolynomialSections_exists_triple_complexZero :
    ∃ z : Fin 3 → ℂ, ∀ b : Fin 4,
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ 0 b) = 0 ↔ b ≠ 3 := by
  let f : Polynomial ℂ := Polynomial.X ^ 3 + (Polynomial.X ^ 2 + Polynomial.C 1)
  have hlt : (Polynomial.X ^ 2 + Polynomial.C (1 : ℂ)).degree <
      ((Polynomial.X : Polynomial ℂ) ^ 3).degree := by
    rw [Polynomial.degree_X_pow_add_C (by decide), Polynomial.degree_X_pow]
    norm_num
  have hDegree : 0 < f.degree := by
    dsimp [f]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    norm_num
  obtain ⟨t, ht⟩ := Complex.exists_root hDegree
  have hT : t ^ 3 + (t ^ 2 + 1) = 0 := by
    simpa [f, Polynomial.IsRoot] using ht
  have ht₁ : t + 1 ≠ 0 := by
    intro h
    have h' : t = -1 := by linear_combination h
    norm_num [h'] at hT
  let x : ℂ := -1 / (t + 1)
  let z : Fin 3 → ℂ := ![x, t, 0]
  have h₁ : 1 + t ^ 2 + x * t = 0 := by
    dsimp [x]
    field_simp [ht₁]
    linear_combination hT
  have h₂ : 1 + x * (t + 1) = 0 := by
    dsimp [x]
    field_simp [ht₁] <;> ring
  have hZero (b : Fin 4) (hb : b ≠ 3) : hBranchChartValue 0 b z = 0 := by
    fin_cases b
    · norm_num [z, hBranchChartValue, hBranchCoefficient, hBranchExponentTable,
        Fin.sum_univ_succ, Fin.prod_univ_three]
    · norm_num [z, hBranchChartValue, hBranchCoefficient, hBranchExponentTable,
        Fin.sum_univ_succ, Fin.prod_univ_three]
      linear_combination h₁
    · norm_num [z, hBranchChartValue, hBranchCoefficient, hBranchExponentTable,
        Fin.sum_univ_succ, Fin.prod_univ_three]
      linear_combination h₂
    · exact (hb rfl).elim
  refine ⟨z, fun b => ?_⟩
  let F : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval z).toRingHom
  change F (maximalChartRingEquiv ℂ 0 ((hBranchSection ℂ b).onChart 0)) = 0 ↔ b ≠ 3
  rw [hBranchSection_map_chartValue]
  have hm : (fun j : Fin 3 => F (MvPolynomial.X j)) = z := by
    funext j
    exact MvPolynomial.aeval_X z j
  rw [hm]
  refine ⟨fun h hb => ?_, hZero b⟩
  subst b
  apply hBranchChartValue_no_commonZero 0 z
  intro b
  by_cases hb : b = 3
  · simpa [hb] using h
  · exact hZero b hb

end Uniruledness.AbelianCover
