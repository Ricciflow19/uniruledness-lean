import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Kaehler.Polynomial
import Uniruledness.AbelianCover.CubeChartRamification

/-!
# The cotangent pullback on a cubic chart
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential TensorProduct

noncomputable section

variable (R : Type*) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- In the polynomial differential bases, the actual pullback on
Kähler differentials has the usual Jacobian matrix. -/
theorem cubeChartCotangentPullback_matrix (B : Finset (Fin 3)) :
    let P := CubeChartRing R
    let f := cubeChartAlgHom R B
    letI : Algebra P P := f.toRingHom.toAlgebra
    letI : IsScalarTower R P P :=
      IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
    let b := KaehlerDifferential.mvPolynomialBasis R (Fin 3)
    LinearMap.toMatrix (b.baseChange P) b (KaehlerDifferential.mapBaseChange R P P) =
      (fun i j => MvPolynomial.pderiv i (cubeChartCoordinate R B j)) := by
  let P := CubeChartRing R
  let f := cubeChartAlgHom R B
  letI : Algebra P P := f.toRingHom.toAlgebra
  letI : IsScalarTower R P P :=
    IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  let b := KaehlerDifferential.mvPolynomialBasis R (Fin 3)
  change LinearMap.toMatrix (b.baseChange P) b (KaehlerDifferential.mapBaseChange R P P) = _
  ext i j
  rw [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  change b.repr (KaehlerDifferential.map R R P P (b j)) i = _
  rw [KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
  change b.repr (D R P (MvPolynomial.aeval (cubeChartCoordinate R B) (MvPolynomial.X j))) i = _
  rw [MvPolynomial.aeval_X, KaehlerDifferential.mvPolynomialBasis_repr_apply]

/-- The determinant of cotangent pullback in the coordinate frames
generates the ramification ideal with multiplicity two on each cubic branch. -/
theorem cubeChartCotangentPullback_determinantIdeal (B : Finset (Fin 3)) (hThree : IsUnit (3 : R)) :
    let P := CubeChartRing R
    let f := cubeChartAlgHom R B
    letI : Algebra P P := f.toRingHom.toAlgebra
    letI : IsScalarTower R P P :=
      IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
    let b := KaehlerDifferential.mvPolynomialBasis R (Fin 3)
    Ideal.span {Matrix.det
      (LinearMap.toMatrix (b.baseChange P) b (KaehlerDifferential.mapBaseChange R P P))} =
      ∏ i ∈ B, (Ideal.span ({MvPolynomial.X i} : Set P)) ^ 2 := by
  rw [cubeChartCotangentPullback_matrix]
  exact cubeChartJacobianIdeal R B hThree

end

end Uniruledness.AbelianCover
