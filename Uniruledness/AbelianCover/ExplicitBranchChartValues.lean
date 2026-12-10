import Uniruledness.AbelianCover.ExplicitBranchBoundary

/-!
# Exponents of the six branch monomials on the eight maximal charts

Rows follow the order of the maximal cones. Within each row the six
triples are ordered as in `hBranchWeight`.
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

def hBranchExponentTable : MaximalChart → Fin 6 → Fin 3 → ℕ :=
  ![
    ![![0,0,1], ![0,0,0], ![0,1,0], ![0,2,0], ![1,0,0], ![1,1,0]],
    ![![0,0,1], ![0,2,0], ![0,1,0], ![0,0,0], ![1,1,0], ![1,0,0]],
    ![![0,0,1], ![1,0,0], ![1,1,0], ![1,2,0], ![0,0,0], ![0,1,0]],
    ![![0,0,1], ![1,2,0], ![1,1,0], ![1,0,0], ![0,1,0], ![0,0,0]],
    ![![0,0,0], ![1,0,0], ![1,0,1], ![1,0,2], ![1,1,0], ![1,1,1]],
    ![![0,0,0], ![1,0,2], ![1,0,1], ![1,0,0], ![1,1,1], ![1,1,0]],
    ![![0,0,0], ![1,0,2], ![1,1,1], ![1,2,0], ![1,0,1], ![1,1,0]],
    ![![0,0,0], ![1,0,2], ![1,1,1], ![1,2,0], ![0,0,1], ![0,1,0]]
  ]

set_option maxHeartbeats 2000000 in
theorem hBranchExponentTable_eq (i : MaximalChart) (q : Fin 6) (j : Fin 3) :
    chartNatCoordinates i (hBranchChartWeight i q) j = hBranchExponentTable i q j := by
  fin_cases i <;> fin_cases q <;> fin_cases j <;> decide

variable {K S : Type*} [CommRing K] [CommRing S]

def hBranchChartValue (i : MaximalChart) (b : Fin 4) (p : Fin 3 → S) : S :=
  ∑ q : Fin 6, (hBranchCoefficient b q : S) * ∏ j : Fin 3, p j ^ hBranchExponentTable i q j

/-- Under any ring map the four section values are obtained by substituting
the images of the three chart variables in the corresponding row. -/
theorem hBranchSection_map_chartValue (f : MvPolynomial (Fin 3) K →+* S)
    (i : MaximalChart) (b : Fin 4) :
    f (maximalChartRingEquiv K i ((hBranchSection K b).onChart i)) =
      hBranchChartValue i b (fun j => f (MvPolynomial.X j)) := by
  rw [hBranchSection_polynomial, hBranchChartValue, map_sum]
  simp only [hBranchMonomial_map, hBranchExponentTable_eq, map_intCast]

end Uniruledness.AbelianCover
