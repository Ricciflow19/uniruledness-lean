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

/-- Relabel the source variables so that the cube map and the identity
algebra structures never share the same source and target types. -/
abbrev CubeChartSource := MvPolynomial (ULift.{0} (Fin 3)) R

def cubeChartRelabelledAlgHom (B : Finset (Fin 3)) :
    CubeChartSource R →ₐ[R] CubeChartRing R :=
  MvPolynomial.aeval fun j => cubeChartCoordinate R B j.down

def cubeChartSourceBasis : Module.Basis (Fin 3) (CubeChartSource R) Ω[CubeChartSource R⁄R] :=
  (KaehlerDifferential.mvPolynomialBasis R (ULift.{0} (Fin 3))).reindex Equiv.ulift

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the polynomial differential bases, the pullback on Kähler
differentials has the Jacobian matrix of the cubic coordinates. -/
theorem cubeChartCotangentPullback_matrix (B : Finset (Fin 3)) :
    let P := CubeChartSource R
    let Q := CubeChartRing R
    let f := cubeChartRelabelledAlgHom R B
    letI : Algebra P Q := f.toRingHom.toAlgebra
    letI : IsScalarTower R P Q :=
      IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
    LinearMap.toMatrix ((cubeChartSourceBasis R).baseChange Q)
      (KaehlerDifferential.mvPolynomialBasis R (Fin 3))
      (KaehlerDifferential.mapBaseChange R P Q) =
      (fun i j => MvPolynomial.pderiv i (cubeChartCoordinate R B j)) := by
  let P := CubeChartSource R
  let Q := CubeChartRing R
  let f := cubeChartRelabelledAlgHom R B
  letI : Algebra P Q := f.toRingHom.toAlgebra
  letI : IsScalarTower R P Q :=
    IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  let b := KaehlerDifferential.mvPolynomialBasis R (Fin 3)
  change LinearMap.toMatrix ((cubeChartSourceBasis R).baseChange Q) b
    (KaehlerDifferential.mapBaseChange R P Q) = _
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]
  change b.repr (KaehlerDifferential.map R R P Q (cubeChartSourceBasis R j)) i = _
  rw [cubeChartSourceBasis, Module.Basis.reindex_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.map_D]
  change b.repr (D R Q (MvPolynomial.aeval
    (fun j : ULift.{0} (Fin 3) => cubeChartCoordinate R B j.down)
    (MvPolynomial.X (ULift.up j)))) i = _
  rw [MvPolynomial.aeval_X, KaehlerDifferential.mvPolynomialBasis_repr_apply]

/-- The coordinate-frame determinant of cotangent pullback generates the
ramification ideal, of order two along every cubic branch. -/
theorem cubeChartCotangentPullback_determinantIdeal (B : Finset (Fin 3)) (hThree : IsUnit (3 : R)) :
    let P := CubeChartSource R
    let Q := CubeChartRing R
    let f := cubeChartRelabelledAlgHom R B
    letI : Algebra P Q := f.toRingHom.toAlgebra
    letI : IsScalarTower R P Q :=
      IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
    Ideal.span ({(LinearMap.toMatrix ((cubeChartSourceBasis R).baseChange Q)
      (KaehlerDifferential.mvPolynomialBasis R (Fin 3))
      (KaehlerDifferential.mapBaseChange R P Q)).det} : Set Q) =
      ∏ i ∈ B, (Ideal.span ({MvPolynomial.X i} : Set Q)) ^ 2 := by
  dsimp only
  have h := cubeChartCotangentPullback_matrix R B
  dsimp only at h
  rw [h]
  exact cubeChartJacobianIdeal R B hThree

end

end Uniruledness.AbelianCover
