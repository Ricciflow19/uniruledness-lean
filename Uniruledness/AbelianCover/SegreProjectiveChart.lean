import Uniruledness.AbelianCover.SegreAffineChart
import Uniruledness.AppendixA.PolynomialProjectiveFieldPoint

/-!
# The Segre projective coordinate maps on standard affine products
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable {I J : Type u} [DecidableEq I] [DecidableEq J]
variable (R : Type u) [CommRing R] (i : I) (j : J)

private abbrev P := MvPolynomial (SegreProductVariables i j) R
private abbrev Q := MvPolynomial (SegreTargetVariables i j) R

/-- The Segre coordinates on the product of two standard affine charts. -/
def segreProjectiveChartMap :
    Spec (CommRingCat.of (P R i j)) ⟶ polynomialProjectiveSpace (I × J) R :=
  Spec.map (CommRingCat.ofHom (segreAffineChartMap R i j).toRingHom) ≫
    projectiveCoordinateInclusion R (i, j)

set_option backward.isDefEq.respectTransparency false in
theorem segreProjectiveChartMap_comp_structureMap :
    segreProjectiveChartMap R i j ≫ polynomialProjectiveStructureMap (I × J) R =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P R i j)) := by
  rw [segreProjectiveChartMap, Category.assoc, projectiveCoordinateInclusion_comp_structureMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (segreAffineChartMap R i j).commutes r

variable {F : Type u} [Field F] [Algebra R F]

/-- Evaluate the two affine coordinate lists at the ratios of the
homogeneous coordinates in their respective factors. -/
def segreProductEvaluation (w : I → F) (v : J → F) : P R i j →ₐ[R] F :=
  MvPolynomial.aeval (Sum.elim (fun a : SegreLeftVariables i => w a.val / w i)
    (fun b : SegreRightVariables j => v b.val / v j))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projective Segre point is given by pairwise products of
homogeneous coordinates from the factors. -/
theorem segreProjectiveChartMap_evaluation (w : I → F) (v : J → F)
    (hi : w i ≠ 0) (hj : v j ≠ 0) (a : I) (b : J) (ha : w a ≠ 0) (hb : v b ≠ 0) :
    Spec.map (CommRingCat.ofHom (segreProductEvaluation R i j w v).toRingHom) ≫
      segreProjectiveChartMap R i j =
      polynomialProjectivePoint R (fun p : I × J => w p.1 * v p.2)
        (i := (a, b)) (mul_ne_zero ha hb) := by
  let f := segreProductEvaluation R i j w v
  let c : SegreProductVariables i j → F := Sum.elim (fun a => w a.val / w i) (fun b => v b.val / v j)
  have hc : f = MvPolynomial.aeval c := rfl
  let h : Q R i j →ₐ[R] F :=
    MvPolynomial.aeval (fun p : SegreTargetVariables i j => (w p.val.1 * v p.val.2) / (w i * v j))
  have hL (a : I) : f (segreLeftCoordinate R i j a) = w a / w i := by
    by_cases hA : a = i
    · subst a
      simp [segreLeftCoordinate, div_self hi]
    · rw [segreLeftCoordinate, dif_neg hA, hc, MvPolynomial.aeval_X] <;> rfl
  have hR (b : J) : f (segreRightCoordinate R i j b) = v b / v j := by
    by_cases hB : b = j
    · subst b
      simp [segreRightCoordinate, div_self hj]
    · rw [segreRightCoordinate, dif_neg hB, hc, MvPolynomial.aeval_X] <;> rfl
  have he : f.comp (segreAffineChartMap R i j) = h := by
    apply MvPolynomial.algHom_ext
    intro p
    change f (segreAffineChartMap R i j (MvPolynomial.X p)) = h (MvPolynomial.X p)
    rw [segreAffineChartMap_X, map_mul, hL, hR]
    exact (div_mul_div_comm _ _ _ _).trans
      (MvPolynomial.aeval_X (fun p : SegreTargetVariables i j => (w p.val.1 * v p.val.2) / (w i * v j)) p).symm
  have he' : f.toRingHom.comp (segreAffineChartMap R i j).toRingHom = h.toRingHom :=
    congrArg AlgHom.toRingHom he
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (segreAffineChartMap R i j).toRingHom) ≫
      projectiveCoordinateInclusion R (i, j) = _
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, he']
  exact (polynomialProjectivePoint_eq_coordinateInclusion R (fun p : I × J => w p.1 * v p.2)
    (mul_ne_zero ha hb) (i, j) (mul_ne_zero hi hj)).symm

end

end Uniruledness.AbelianCover
