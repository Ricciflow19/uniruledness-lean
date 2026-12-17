import Uniruledness.AppendixA.ProjectiveCoordinateChart
import Uniruledness.AppendixA.ProjectiveFieldEvaluation

/-!
# Homogeneous coordinate tuples over a field
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

noncomputable section

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {I : Type u} [DecidableEq I] (R : Type u) [CommRing R]
variable {F : Type u} [Field F] [Algebra R F]

private abbrev G := MvPolynomial.homogeneousSubmodule I R
private abbrev eval (w : I → F) := MvPolynomial.eval₂Hom (algebraMap R F) w

private theorem polynomialProjectiveEvaluation_irrelevant (w : I → F) {i : I}
    (hi : w i ≠ 0) :
    (HomogeneousIdeal.irrelevant (G (I := I) R)).toIdeal.map
      (projectiveFieldSectionEvaluation (eval R w)) = ⊤ := by
  have hX : MvPolynomial.X i ∈ HomogeneousIdeal.irrelevant (G R) :=
    HomogeneousIdeal.mem_irrelevant_of_mem (G R) (by decide : 0 < 1)
      (MvPolynomial.isHomogeneous_X R i)
  have hu : IsUnit (projectiveFieldSectionEvaluation (eval R w) (MvPolynomial.X i)) := by
    change IsUnit ((Scheme.ΓSpecIso (CommRingCat.of F)).inv (eval R w (MvPolynomial.X i)))
    rw [MvPolynomial.eval₂Hom_X']
    exact (isUnit_iff_ne_zero.mpr hi).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hX) hu

/-- A nonzero homogeneous tuple over the extension field defines a point of projective space. -/
def polynomialProjectivePoint (w : I → F) {i : I} (hi : w i ≠ 0) :
    Spec (CommRingCat.of F) ⟶ polynomialProjectiveSpace I R :=
  Proj.fromOfGlobalSections (G R) (projectiveFieldSectionEvaluation (eval R w))
    (polynomialProjectiveEvaluation_irrelevant R w hi)

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveCoordinateConstant_mk (j : I) (r : R) :
    projectiveCoordinateConstant R j r =
      Away.mk (G R) (MvPolynomial.isHomogeneous_X R j) 0 (MvPolynomial.C r)
        (MvPolynomial.isHomogeneous_C I r) := by
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk]
  exact congrArg (Localization.mk (MvPolynomial.C r))
    (show (1 : Submonoid.powers (MvPolynomial.X j : MvPolynomial I R)) =
      ⟨(MvPolynomial.X j) ^ 0, ⟨0, rfl⟩⟩ from Subtype.ext (pow_zero (MvPolynomial.X j)).symm)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For every nonzero coordinate, the field point lies in the standard
chart and its affine coordinates are the normalized homogeneous ratios. -/
theorem polynomialProjectivePoint_eq_coordinateInclusion (w : I → F) {i : I} (hi : w i ≠ 0)
    (j : I) (hj : w j ≠ 0) :
    polynomialProjectivePoint R w hi =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval (fun k : {k : I // k ≠ j} => w k.val / w j)).toRingHom) ≫
        projectiveCoordinateInclusion R j := by
  let g := eval R w
  let t : MvPolynomial I R := MvPolynomial.X j
  have ht : IsUnit (g t) := by
    change IsUnit (MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.X j))
    rw [MvPolynomial.eval₂Hom_X']
    exact isUnit_iff_ne_zero.mpr hj
  let e := projectiveCoordinateRingEquiv R j
  let h := projectiveFieldAwayEvaluation (G R) g t ht
  let v := fun k : {k : I // k ≠ j} => w k.val / w j
  let f : MvPolynomial {k : I // k ≠ j} R →ₐ[R] F := MvPolynomial.aeval v
  have hE : h.comp e.toRingHom = f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change h (projectiveCoordinateRingEquiv R j (MvPolynomial.C r)) = f (MvPolynomial.C r)
      rw [projectiveCoordinateRingEquiv_C, projectiveCoordinateConstant_mk]
      have hC := projectiveFieldAwayEvaluation_mk (G R) g t ht (MvPolynomial.isHomogeneous_X R j)
        0 (MvPolynomial.C r) (MvPolynomial.isHomogeneous_C I r)
      rw [pow_zero, div_one] at hC
      exact hC.trans ((MvPolynomial.eval₂Hom_C _ _ _).trans (MvPolynomial.aeval_C v r).symm)
    · intro k
      change h (projectiveCoordinateRingEquiv R j (MvPolynomial.X k)) = f (MvPolynomial.X k)
      rw [projectiveCoordinateRingEquiv_X, projectiveCoordinateRatio]
      have hX := projectiveFieldAwayEvaluation_mk (G R) g t ht (MvPolynomial.isHomogeneous_X R j)
        1 (MvPolynomial.X k.val) (MvPolynomial.isHomogeneous_X R k.val)
      change _ = MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.X k.val) /
        (MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.X j)) ^ 1 at hX
      rw [pow_one, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X'] at hX
      exact hX.trans (MvPolynomial.aeval_X v k).symm
  have hComp : f.toRingHom.comp e.symm.toRingHom = h := by
    apply RingHom.ext
    intro x
    have he := DFunLike.congr_fun hE (e.symm x)
    change h (e (e.symm x)) = f (e.symm x) at he
    rw [RingEquiv.apply_symm_apply] at he
    exact he.symm
  have hChart := projectiveFieldPoint_eq_awayι (G R) g
    (polynomialProjectiveEvaluation_irrelevant R w hi) t (MvPolynomial.isHomogeneous_X R j)
    (by decide : 0 < 1) ht
  change _ = Spec.map (CommRingCat.ofHom f.toRingHom) ≫
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Proj.awayι (G R) t (MvPolynomial.isHomogeneous_X R j) (by decide : 0 < 1)
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hComp]
  exact hChart

set_option backward.isDefEq.respectTransparency false in
/-- The projective field point respects the ground coefficient map. -/
theorem polynomialProjectivePoint_comp_structureMap (w : I → F) {i : I} (hi : w i ≠ 0) :
    polynomialProjectivePoint R w hi ≫ polynomialProjectiveStructureMap I R =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
  rw [polynomialProjectivePoint_eq_coordinateInclusion R w hi i hi, Category.assoc,
    projectiveCoordinateInclusion_comp_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact MvPolynomial.aeval_C (fun k : {k : I // k ≠ i} => w k.val / w i) r

end

end Uniruledness.AppendixA
