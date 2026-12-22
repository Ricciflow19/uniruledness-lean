import Mathlib.Algebra.MvPolynomial.Equiv
import Uniruledness.AbelianCover.ExplicitBranchPrimeFactors

/-!
# Transfer the monic prime equations to the first toric chart
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (K : Type*) [Field K] [CharZero K]

private noncomputable def branchVariableOrder : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![(1 : Fin 3), 2, 0] (by decide)

private noncomputable def branchPolynomialEquiv :
    MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  (MvPolynomial.renameEquiv K branchVariableOrder).trans (MvPolynomial.finSuccEquiv K 2)

private theorem branchPolynomialEquiv_X (j : Fin 3) :
    branchPolynomialEquiv K (MvPolynomial.X j) =
      ![Polynomial.C (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K),
        Polynomial.C (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K), Polynomial.X] j := by
  change MvPolynomial.finSuccEquiv K 2
    ((MvPolynomial.renameEquiv K branchVariableOrder) (MvPolynomial.X j)) = _
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  fin_cases j
  · exact MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 2))
  · exact MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 2))
  · exact MvPolynomial.finSuccEquiv_X_zero

noncomputable def hBranchFirstChartEquiv :
    ChartRing K (chartFacets 0) ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
  (maximalChartRingEquiv K 0).trans (branchPolynomialEquiv K)

theorem hBranchFirstChartEquiv_section (b : Fin 4) :
    hBranchFirstChartEquiv K ((hBranchSection K b).onChart 0) = hBranchMonicEquation K b := by
  change (branchPolynomialEquiv K).toRingHom
    (maximalChartRingEquiv K 0 ((hBranchSection K b).onChart 0)) = _
  rw [hBranchSection_map_chartValue]
  change hBranchChartValue 0 b (fun j => branchPolynomialEquiv K (MvPolynomial.X j)) = _
  simp only [branchPolynomialEquiv_X, hBranchMonicEquation_chartValue]

theorem hBranchSection_firstChart_prime (b : Fin 4) : Prime ((hBranchSection K b).onChart 0) := by
  apply (MulEquiv.prime_iff (hBranchFirstChartEquiv K)).mp
  rw [hBranchFirstChartEquiv_section]
  exact hBranchMonicEquation_prime K b

theorem hBranchSection_firstChart_not_dvd (i j : Fin 4) (h : i ≠ j) :
    ¬(hBranchSection K i).onChart 0 ∣ (hBranchSection K j).onChart 0 := by
  intro hd
  have hv := map_dvd (hBranchFirstChartEquiv K).toRingHom hd
  change hBranchFirstChartEquiv K ((hBranchSection K i).onChart 0) ∣
    hBranchFirstChartEquiv K ((hBranchSection K j).onChart 0) at hv
  rw [hBranchFirstChartEquiv_section, hBranchFirstChartEquiv_section] at hv
  exact hBranchMonicEquation_not_dvd K i j h hv

end Uniruledness.AbelianCover
