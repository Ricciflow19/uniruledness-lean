import Mathlib.RingTheory.Kaehler.Polynomial
import Uniruledness.AbelianCover.ExplicitBranchChartValues

/-!
# Differential coefficients of the explicit sections
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA KaehlerDifferential

variable {K S : Type*} [CommRing K] [CommRing S]

/-- Evaluate the formal partial derivative of a local branch polynomial using
the certified exponent table. -/
def hBranchChartGradient (i : MaximalChart) (b : Fin 4) (p : Fin 3 → S) (j : Fin 3) : S :=
  ∑ q : Fin 6, (hBranchCoefficient b q : S) * (hBranchExponentTable i q j : S) *
    ∏ l : Fin 3, p l ^ (hBranchExponentTable i q l - if l = j then 1 else 0)

theorem hBranchSection_map_differential (f : MvPolynomial (Fin 3) K →+* S)
    (i : MaximalChart) (b : Fin 4) (j : Fin 3) :
    f ((mvPolynomialBasis K (Fin 3)).repr
      (D K (MvPolynomial (Fin 3) K) (maximalChartRingEquiv K i ((hBranchSection K b).onChart i))) j) =
      hBranchChartGradient i b (fun l => f (MvPolynomial.X l)) j := by
  classical
  have hExp (q : Fin 6) : chartNatCoordinates i (hBranchChartWeight i q) = hBranchExponentTable i q :=
    funext (hBranchExponentTable_eq i q)
  have hSub (q : Fin 6) :
      Finsupp.equivFunOnFinite.symm (hBranchExponentTable i q) - Finsupp.single j 1 =
        Finsupp.equivFunOnFinite.symm
          (fun l => hBranchExponentTable i q l - if l = j then 1 else 0) := by
    ext l
    simp [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
  rw [mvPolynomialBasis_repr_apply, hBranchSection_polynomial, hBranchChartGradient, map_sum, map_sum]
  simp only [hExp, MvPolynomial.pderiv_monomial, hSub, hBranchMonomial_map,
    Finsupp.equivFunOnFinite_symm_apply_apply, map_mul, map_intCast, map_natCast]

end Uniruledness.AbelianCover
