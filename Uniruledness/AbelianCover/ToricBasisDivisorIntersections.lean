import Uniruledness.AbelianCover.ToricGeometricDivisorProducts

/-!
# Proper geometric representatives for every product of the three
nef divisor basis classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

private abbrev B (i : Fin 6) := boundaryDivisor i

/-- Effective boundary representatives of the first basis divisor
for each pair, chosen with no component in common with the second. -/
def basisPairLeftDivisor (i j : Fin 3) : InvariantDivisor :=
  ![![B 2,B 2,B 2],
    ![B 1 + B 5,B 1 + B 5,B 0 + 2 • B 2],
    ![B 5,B 5,B 5]] i j

/-- Effective boundary representatives of the second basis divisor. -/
def basisPairRightDivisor (i j : Fin 3) : InvariantDivisor :=
  ![![B 1 + B 3,B 1 + B 5,B 5],
    ![B 2,B 0 + 2 • B 2,B 5],
    ![B 2,B 0 + 2 • B 2,B 0 + B 2 + B 3]] i j

/-- The coordinate vector of the ith divisor basis class. -/
def divisorBasisRay (i : Fin 3) : Ray :=
  ⟨if i = 0 then 1 else 0,if i = 1 then 1 else 0,if i = 2 then 1 else 0⟩

theorem basisPairLeftDivisor_coordinates (i j : Fin 3) :
    classCoordinates (basisPairLeftDivisor i j) = divisorBasisRay i := by
  fin_cases i <;> fin_cases j <;> decide

theorem basisPairRightDivisor_coordinates (i j : Fin 3) :
    classCoordinates (basisPairRightDivisor i j) = divisorBasisRay j := by
  fin_cases i <;> fin_cases j <;> decide

theorem basisPairDivisors_disjoint (i j : Fin 3) (a : Fin 6) :
    basisPairLeftDivisor i j a * basisPairRightDivisor i j a = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> decide

theorem basisPairDivisors_effective (i j : Fin 3) (a : Fin 6) :
    0 ≤ basisPairLeftDivisor i j a ∧ 0 ≤ basisPairRightDivisor i j a := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> decide

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance basisProductIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance basisProductProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance basisProductNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- The geometric Weil divisor basis P, Q, H. -/
def toricGeometricDivisorBasis (i : Fin 3) : WeilDivisorClassGroup (X := toricScheme K) :=
  invariantWeilClass K (liftCoordinates (divisorBasisRay i))

theorem toricGeometricDivisorBasis_fan (i : Fin 3) :
    (toricWeilFanChowEquiv K (toricGeometricDivisorBasis K i)).val = chowGenerator i := by
  rw [toricGeometricDivisorBasis,toricWeilFanChowEquiv_invariant,classCoordinates_lift]
  exact chowClass_basisRay i

theorem basisPairLeftDivisor_class (i j : Fin 3) :
    invariantWeilClass K (basisPairLeftDivisor i j) = toricGeometricDivisorBasis K i := by
  apply (toricWeilFanChowEquiv K).injective
  apply Subtype.ext
  rw [toricWeilFanChowEquiv_invariant,basisPairLeftDivisor_coordinates,toricGeometricDivisorBasis_fan]
  exact chowClass_basisRay i

theorem basisPairRightDivisor_class (i j : Fin 3) :
    invariantWeilClass K (basisPairRightDivisor i j) = toricGeometricDivisorBasis K j := by
  apply (toricWeilFanChowEquiv K).injective
  apply Subtype.ext
  rw [toricWeilFanChowEquiv_invariant,basisPairRightDivisor_coordinates,toricGeometricDivisorBasis_fan]
  exact chowClass_basisRay j

/-- Each basis product, including the self-intersections, is the
actual proper intersection of effective disjoint boundary
representatives of its two Weil divisor classes. -/
theorem toricGeometricDivisorProduct_basis_geometry (i j : Fin 3) :
    toricGeometricDivisorProduct K (toricGeometricDivisorBasis K i) (toricGeometricDivisorBasis K j) =
      toricBoundaryCombinationIntersection K (basisPairLeftDivisor i j) (basisPairRightDivisor i j) := by
  rw [← basisPairLeftDivisor_class K i j,← basisPairRightDivisor_class K i j]
  exact toricGeometricDivisorProduct_disjoint_boundaries K _ _ (basisPairDivisors_disjoint i j)

end

end Uniruledness.AbelianCover
