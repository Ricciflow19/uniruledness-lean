import Mathlib.RingTheory.Ideal.Operations
import Uniruledness.AbelianCover.CubeChart

/-!
# Multiplicities of the branch equations and the Jacobian on a cubic chart
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

/-- A cubed coordinate pulls back its principal ideal with multiplicity three. -/
theorem cubeChartBranchIdeal_map (B : Finset (Fin 3)) (i : Fin 3) (hi : i ∈ B) :
    Ideal.map (cubeChartAlgHom R B).toRingHom (Ideal.span {MvPolynomial.X i}) =
      (Ideal.span ({MvPolynomial.X i} : Set (CubeChartRing R))) ^ 3 := by
  have h : (cubeChartAlgHom R B).toRingHom (MvPolynomial.X i) = MvPolynomial.X i ^ 3 := by
    change MvPolynomial.aeval (cubeChartCoordinate R B) (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
    simp [cubeChartCoordinate, hi]
  rw [Ideal.map_span, Set.image_singleton, h, Ideal.span_singleton_pow]

/-- With 3 invertible, the Jacobian ideal is the product of the squares of the
principal ideals of the ramified coordinates. -/
theorem cubeChartJacobianIdeal (B : Finset (Fin 3)) (hThree : IsUnit (3 : R)) :
    Ideal.span {Matrix.det (fun i j => MvPolynomial.pderiv i (cubeChartCoordinate R B j))} =
      ∏ i ∈ B, (Ideal.span ({MvPolynomial.X i} : Set (CubeChartRing R))) ^ 2 := by
  have hC : MvPolynomial.C (3 : R) = (3 : CubeChartRing R) := map_natCast MvPolynomial.C 3
  have hUnit : IsUnit (3 : CubeChartRing R) := hC ▸ hThree.map MvPolynomial.C
  rw [cubeChartJacobian_det]
  classical
  induction B using Finset.induction_on with
  | empty => simp [Ideal.span_singleton_eq_top]
  | insert i B hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_left_unit hUnit, ih, Ideal.span_singleton_pow]

end

end Uniruledness.AbelianCover
