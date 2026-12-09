import Uniruledness.AppendixA.ToricBoundaryLineBundle

/-!
# Four sections of the toric branch line bundle

The six Laurent monomials are admissible for the divisor of ray 5. Local
exponents are obtained by adding the character of the chosen Cartier frame.
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

def hBranchWeight : Fin 6 → Character :=
  ![![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 1, 1]]

def hBranchCoefficient (b : Fin 4) : Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 1, 0, 1, 0, 1], ![1, 1, 0, 0, 1, 1],
    ![1, 2, 0, 1, 3, 2]] b

theorem hBranchWeight_admissible (a q : Fin 6) :
    0 ≤ rayPairing a (hBranchWeight q) + boundaryDivisor 5 a := by
  fin_cases a <;> fin_cases q <;> decide

def hBranchChartWeight (i : MaximalChart) (q : Fin 6) : characterMonoid (chartFacets i) :=
  ⟨hBranchWeight q + divisorLocalCharacter (boundaryDivisor 5) i, by
    intro a ha
    rw [map_add, divisorLocalCharacter_pairing _ i ha]
    exact hBranchWeight_admissible a q⟩

variable (K : Type*) [CommRing K]

noncomputable def hBranchOnChart (b : Fin 4) (i : MaximalChart) :
    ChartRing K (chartFacets i) :=
  ∑ q : Fin 6, AddMonoidAlgebra.single (hBranchChartWeight i q) (hBranchCoefficient b q : K)

theorem hBranchOnChart_torus (b : Fin 4) (i : MaximalChart) :
    sectionOnTorus K (boundaryDivisor 5) i (chartFacets i) (hBranchOnChart K b i) =
      ∑ q : Fin 6, AddMonoidAlgebra.single (hBranchWeight q) (hBranchCoefficient b q : K) := by
  rw [hBranchOnChart, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [sectionOnTorus_single]
  congr 1
  change hBranchWeight q + divisorLocalCharacter (boundaryDivisor 5) i -
    divisorLocalCharacter (boundaryDivisor 5) i = hBranchWeight q
  exact add_sub_cancel_right _ _

/-- The four Laurent polynomials glue in the Cartier charts of H. -/
noncomputable def hBranchSection (b : Fin 4) : ToricSection K (boundaryDivisor 5) where
  onChart := hBranchOnChart K b
  compatible i j := by
    let s := chartFacets i ∩ chartFacets j
    have hi : s ⊆ chartFacets i := Finset.inter_subset_left
    have hj : s ⊆ chartFacets j := Finset.inter_subset_right
    apply sectionOnTorus_injective K (boundaryDivisor 5) i s
    rw [sectionOnTorus_transition K (boundaryDivisor 5) hi hj,
      sectionOnTorus_restrict, sectionOnTorus_restrict, hBranchOnChart_torus,
      hBranchOnChart_torus]

/-- Polynomial coordinates for the four sections, in every maximal chart. -/
theorem hBranchSection_polynomial (b : Fin 4) (i : MaximalChart) :
    maximalChartRingEquiv K i ((hBranchSection K b).onChart i) =
      ∑ q : Fin 6, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (chartNatCoordinates i (hBranchChartWeight i q)))
        (hBranchCoefficient b q : K) := by
  simp only [hBranchSection, hBranchOnChart, map_sum, maximalChartRingEquiv_single]

end Uniruledness.AbelianCover
