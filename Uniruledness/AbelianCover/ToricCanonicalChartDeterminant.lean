import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Uniruledness.AbelianCover.ToricLogarithmicCotangentCharts
import Uniruledness.AppendixA.CartierTransitions

/-!
# The determinant of the regular cotangent module in the torus frame
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA KaehlerDifferential
open scoped BigOperators

variable (R : Type*) [CommRing R]

private def standardRay : Fin 3 → Fin 6 := ![0, 2, 3]

private theorem rayPairing_standardRay (j : Fin 3) (m : Character) :
    rayPairing (standardRay j) m = m j := by
  fin_cases j <;> simp [standardRay, rayPairing, ray, v0, v2, v3]

/-- Use the three fixed lattice directions to measure logarithmic
coefficients in the same frame on all the affine faces. -/
noncomputable def toricStandardLogCotangent (s : Finset (Fin 6)) :
    Ω[ChartRing R s⁄R] →ₗ[ChartRing R s] (Fin 3 → ChartRing R s) :=
  LinearMap.pi (fun j => toricRayCotangent R s (standardRay j))

private def chartDualMatrix (i : MaximalChart) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun j k => dualCharacter i k j

set_option maxRecDepth 4000 in
private theorem chartDualMatrix_det_isUnit (i : MaximalChart) :
    IsUnit (chartDualMatrix i).det := by
  rw [Matrix.det_fin_three]
  fin_cases i <;> decide

set_option backward.isDefEq.respectTransparency false in
theorem toricStandardLogCotangent_matrix (i : MaximalChart) :
    let A := ChartRing R (chartFacets i)
    LinearMap.toMatrix (maximalChartCotangentBasis R i) (Pi.basisFun A (Fin 3))
        (toricStandardLogCotangent R (chartFacets i)) =
      (Int.castRingHom A).mapMatrix (chartDualMatrix i) *
        Matrix.diagonal (chartCoordinateMonomial R i) := by
  let A := ChartRing R (chartFacets i)
  apply Matrix.ext
  intro j k
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, maximalChartCotangentBasis_apply]
  change toricRayCotangent R (chartFacets i) (standardRay j)
      (D R A (chartCoordinateMonomial R i k)) = _
  rw [toricRayCotangent_D, Matrix.mul_diagonal]
  change _ = (dualCharacter i k j : A) * chartCoordinateMonomial R i k
  rw [← map_intCast (algebraMap R A), ← Algebra.smul_def]
  simp only [chartCoordinateMonomial, toricRayDerivation_single, rayPairing_standardRay]
  exact (AddMonoidAlgebra.smul_single' _ _ _).symm

/-- In the common logarithmic frame, the determinant of the regular
cotangent basis generates the product of the three toric boundary equations
on that chart. -/
theorem toricStandardLogCotangent_determinantIdeal (i : MaximalChart) :
    let A := ChartRing R (chartFacets i)
    Ideal.span ({(LinearMap.toMatrix (maximalChartCotangentBasis R i) (Pi.basisFun A (Fin 3))
        (toricStandardLogCotangent R (chartFacets i))).det} : Set A) =
      Ideal.span {∏ j, chartCoordinateMonomial R i j} := by
  let A := ChartRing R (chartFacets i)
  let f := Int.castRingHom A
  have hUnit : IsUnit (f.mapMatrix (chartDualMatrix i)).det := by
    rw [← RingHom.map_det]
    exact (chartDualMatrix_det_isUnit i).map f
  have hMatrix := toricStandardLogCotangent_matrix R i
  dsimp only at hMatrix ⊢
  rw [hMatrix, Matrix.det_mul, Matrix.det_diagonal]
  exact Ideal.span_singleton_mul_left_unit hUnit (∏ j, chartCoordinateMonomial R i j)

/-- The local monomial frame for the invariant canonical divisor, expressed
relative to the common torus logarithmic volume form. -/
noncomputable def toricCanonicalChartMonomial (i : MaximalChart) :
    ChartRing R (chartFacets i) :=
  AddMonoidAlgebra.single ⟨-divisorLocalCharacter (fun _ => -1) i, by
    intro a ha
    rw [map_neg, divisorLocalCharacter_pairing _ i ha]
    decide⟩ 1

theorem toricCanonicalChartMonomial_eq_product (i : MaximalChart) :
    toricCanonicalChartMonomial R i = ∏ j, chartCoordinateMonomial R i j := by
  let m (j : Fin 3) : characterMonoid (chartFacets i) := ⟨dualCharacter i j, by
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    rw [dualCharacter_pairing]
    split <;> decide⟩
  have hProd (J : Finset (Fin 3)) :
      (∏ j ∈ J, AddMonoidAlgebra.single (m j) (1 : R)) =
        AddMonoidAlgebra.single (∑ j ∈ J, m j) 1 := by
    classical
    induction J using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert j J hj ih =>
      rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, AddMonoidAlgebra.single_mul_single, mul_one]
  change toricCanonicalChartMonomial R i = ∏ j, AddMonoidAlgebra.single (m j) 1
  rw [hProd, toricCanonicalChartMonomial]
  congr 1
  apply Subtype.ext
  change -divisorLocalCharacter (fun _ => -1) i = ((∑ j, m j) : characterMonoid (chartFacets i))
  rw [show (((∑ j, m j) : characterMonoid (chartFacets i)) : Character) = ∑ j, ↑(m j) from
    map_sum (characterMonoid (chartFacets i)).subtype m Finset.univ]
  simp [divisorLocalCharacter, fromChartCoordinates, m, Finset.sum_neg_distrib]

/-- The determinant generators on common faces obey the canonical Cartier
transition for the all-minus-one invariant divisor. -/
theorem toricCanonicalChartMonomial_transition {s : Finset (Fin 6)} {i j : MaximalChart}
    (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) :
    restrictChartRing R hj (toricCanonicalChartMonomial R j) =
      (divisorTransition R (fun _ => -1) hi hj : ChartRing R s) *
        restrictChartRing R hi (toricCanonicalChartMonomial R i) := by
  rw [toricCanonicalChartMonomial, toricCanonicalChartMonomial, restrictChartRing_single,
    restrictChartRing_single, divisorTransition, characterUnit_val, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  apply Subtype.ext
  change -divisorLocalCharacter (fun _ => -1) j =
    divisorLocalCharacter (fun _ => -1) i - divisorLocalCharacter (fun _ => -1) j +
      -divisorLocalCharacter (fun _ => -1) i
  abel

end Uniruledness.AbelianCover
