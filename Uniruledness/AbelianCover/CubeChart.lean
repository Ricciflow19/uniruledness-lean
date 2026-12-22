import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The local model for independent cubic branch equations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits
open scoped BigOperators

universe u

variable (R : Type u) [CommRing R]

abbrev CubeChartRing := MvPolynomial (Fin 3) R

/-- The branch coordinates are cubed, and the other coordinates are unchanged. -/
noncomputable def cubeChartCoordinate (B : Finset (Fin 3)) (i : Fin 3) : CubeChartRing R :=
  if i ∈ B then MvPolynomial.X i ^ 3 else MvPolynomial.X i

/-- The coordinate homomorphism for the independent cubic branch equations. -/
noncomputable def cubeChartAlgHom (B : Finset (Fin 3)) : CubeChartRing R →ₐ[R] CubeChartRing R :=
  MvPolynomial.aeval (cubeChartCoordinate R B)

noncomputable def cubeChartStructureMap :
    Spec (CommRingCat.of (CubeChartRing R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (CubeChartRing R)))

noncomputable def cubeChartMorphism (B : Finset (Fin 3)) :
    Spec (CommRingCat.of (CubeChartRing R)) ⟶ Spec (CommRingCat.of (CubeChartRing R)) :=
  Spec.map (CommRingCat.ofHom (cubeChartAlgHom R B).toRingHom)

@[reassoc (attr := simp)]
theorem cubeChartMorphism_comp_structureMap (B : Finset (Fin 3)) :
    cubeChartMorphism R B ≫ cubeChartStructureMap R = cubeChartStructureMap R := by
  unfold cubeChartMorphism cubeChartStructureMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (cubeChartAlgHom R B).commutes

theorem cubeChartStructureMap_smoothOfRelativeDimension : SmoothOfRelativeDimension 3 (cubeChartStructureMap R) := by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)).mpr
  apply RingHom.locally_of (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 3))
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 3).mpr inferInstance

theorem cubeChartStructureMap_smooth : Smooth (cubeChartStructureMap R) := by
  letI := cubeChartStructureMap_smoothOfRelativeDimension R
  exact SmoothOfRelativeDimension.smooth 3 _

/-- The cubic model over an étale chart is smooth over the base ring. -/
theorem cubeChartPullback_smooth {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of (CubeChartRing R))) [Etale g] (B : Finset (Fin 3)) :
    Smooth (pullback.snd g (cubeChartMorphism R B) ≫ cubeChartStructureMap R) := by
  let _ := cubeChartStructureMap_smooth R
  infer_instance

theorem cubeChartCoordinate_pderiv (B : Finset (Fin 3)) (i j : Fin 3) :
    MvPolynomial.pderiv i (cubeChartCoordinate R B j) =
      if i = j then (if i ∈ B then 3 * MvPolynomial.X i ^ 2 else 1) else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hb : i ∈ B <;> simp [cubeChartCoordinate, hb, MvPolynomial.pderiv_pow]
  · by_cases hb : j ∈ B <;>
      simp [cubeChartCoordinate, hb, hij, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]

/-- The Jacobian determinant is the product of the quadratic factors from the cubed coordinates. -/
theorem cubeChartJacobian_det (B : Finset (Fin 3)) :
    Matrix.det (fun i j => MvPolynomial.pderiv i (cubeChartCoordinate R B j)) =
      ∏ i ∈ B, (3 : CubeChartRing R) * MvPolynomial.X i ^ 2 := by
  let d (i : Fin 3) : CubeChartRing R := if i ∈ B then 3 * MvPolynomial.X i ^ 2 else 1
  have h : (fun i j => MvPolynomial.pderiv i (cubeChartCoordinate R B j)) = Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    rw [cubeChartCoordinate_pderiv, Matrix.diagonal_apply]
  rw [h, Matrix.det_diagonal]
  simp only [d, Finset.prod_ite_mem, Finset.univ_inter]

end Uniruledness.AbelianCover
