import Uniruledness.AbelianCover.ExplicitBranchSections

/-!
# Restrict the four branch sections to the ray-zero boundary
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable {K S : Type*} [CommRing K] [CommRing S]

theorem hBranchMonomial_map (f : MvPolynomial (Fin 3) K →+* S) (m : Fin 3 → ℕ) (c : K) :
    f (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) c) =
      f (MvPolynomial.C c) * ∏ j : Fin 3, f (MvPolynomial.X j) ^ m j := by
  simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]

/-- The four sections all restrict to one in the frame where the constant
Laurent monomial trivializes H along the ray-zero boundary. -/
theorem hBranchSection_map_eq_one_on_rayZero (b : Fin 4) (i : MaximalChart) (j : Fin 3)
    (hj : chartFacet i j = 0) (f : MvPolynomial (Fin 3) K →+* S) (hf : f (MvPolynomial.X j) = 0) :
    f (maximalChartRingEquiv K i ((hBranchSection K b).onChart i)) = 1 := by
  classical
  have hi : 0 ∈ chartFacets i := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hChar := hCharacter_eq_zero_on_boundaryZeroChart i hi
  rw [hBranchSection_polynomial, map_sum]
  simp only [hBranchMonomial_map]
  have hTerms (q : Fin 6) :
      f (MvPolynomial.C (hBranchCoefficient b q : K)) *
        ∏ a : Fin 3, f (MvPolynomial.X a) ^ chartNatCoordinates i (hBranchChartWeight i q) a =
        if q = 0 then 1 else 0 := by
    by_cases hq : q = 0
    · subst q
      have hC : hBranchCoefficient b 0 = 1 := by fin_cases b <;> decide
      have hW : hBranchChartWeight i 0 = 0 := by
        apply Subtype.ext
        change hBranchWeight 0 + divisorLocalCharacter (boundaryDivisor 5) i = 0
        rw [hChar, add_zero]
        funext a
        fin_cases a <;> decide
      simp [hC, hW]
    · have hExp : chartNatCoordinates i (hBranchChartWeight i q) j = 1 := by
        change (rayPairing (chartFacet i j)
          (hBranchWeight q + divisorLocalCharacter (boundaryDivisor 5) i)).toNat = 1
        rw [hj, hChar, add_zero]
        fin_cases q <;> first | exact (hq rfl).elim | decide
      have hProd : (∏ a : Fin 3,
          f (MvPolynomial.X a) ^ chartNatCoordinates i (hBranchChartWeight i q) a) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hExp, pow_one, hf])
      simp [hq, hProd]
  simp only [hTerms, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Uniruledness.AbelianCover
