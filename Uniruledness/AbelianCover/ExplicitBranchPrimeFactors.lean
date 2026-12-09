import Mathlib.Algebra.Polynomial.RingDivision
import Uniruledness.AbelianCover.ExplicitBranchChartValues

/-!
# The branch equations are distinct prime elements on the first maximal chart
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (K : Type*) [Field K] [CharZero K]

noncomputable def hBranchAffineConstant (b : Fin 4) : MvPolynomial (Fin 2) K :=
  let x := MvPolynomial.X (0 : Fin 2)
  let t := MvPolynomial.X (1 : Fin 2)
  ![0, 1 + t ^ 2 + x * t, 1 + x * (t + 1), 2 + t ^ 2 + x * (2 * t + 3)] b

noncomputable def hBranchMonicEquation (b : Fin 4) : Polynomial (MvPolynomial (Fin 2) K) :=
  Polynomial.X + Polynomial.C (hBranchAffineConstant K b)

theorem hBranchMonicEquation_chartValue (b : Fin 4) :
    hBranchChartValue 0 b
      ![Polynomial.C (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K),
        Polynomial.C (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K),
        Polynomial.X] = hBranchMonicEquation K b := by
  have h₂ : Polynomial.C (2 : MvPolynomial (Fin 2) K) = 2 := map_natCast Polynomial.C 2
  have h₃ : Polynomial.C (3 : MvPolynomial (Fin 2) K) = 3 := map_natCast Polynomial.C 3
  fin_cases b <;>
    norm_num [hBranchChartValue, hBranchCoefficient, hBranchExponentTable, Fin.sum_univ_succ,
      Fin.prod_univ_three, hBranchMonicEquation, hBranchAffineConstant, map_add, map_mul, map_pow,
      h₂, h₃] <;>
    ring

theorem hBranchAffineConstant_injective : Function.Injective (hBranchAffineConstant K) := by
  intro i j h
  have he := congrArg (MvPolynomial.eval ![(2 : K), 1]) h
  fin_cases i <;> fin_cases j <;> norm_num [hBranchAffineConstant] at he <;> decide

omit [CharZero K] in
theorem hBranchMonicEquation_prime (b : Fin 4) : Prime (hBranchMonicEquation K b) := by
  simpa [hBranchMonicEquation, sub_eq_add_neg] using
    Polynomial.prime_X_sub_C (-hBranchAffineConstant K b)

theorem hBranchMonicEquation_not_dvd (i j : Fin 4) (hij : i ≠ j) :
    ¬ hBranchMonicEquation K i ∣ hBranchMonicEquation K j := by
  intro h
  have hd : Polynomial.X - Polynomial.C (-hBranchAffineConstant K i) ∣ hBranchMonicEquation K j := by
    simpa [hBranchMonicEquation, sub_eq_add_neg] using h
  have hz := Polynomial.dvd_iff_isRoot.mp hd
  have hh : -hBranchAffineConstant K i + hBranchAffineConstant K j = 0 := by
    simpa [Polynomial.IsRoot, hBranchMonicEquation] using hz
  apply hij (hBranchAffineConstant_injective K ?_)
  linear_combination -hh

end Uniruledness.AbelianCover
