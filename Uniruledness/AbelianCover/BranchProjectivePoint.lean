import Uniruledness.AbelianCover.BranchProjectiveIncidenceScheme

/-!
# Projective points from homogeneous coordinate tuples
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 4) R

variable {F : Type u} [Field F] [Algebra R F]

private def branchPointEvaluation (w : Fin 4 → F) :
    MvPolynomial (Fin 4) R →+* Γ(Spec (CommRingCat.of F), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom.comp (MvPolynomial.eval₂Hom (algebraMap R F) w)

private theorem branchPointEvaluation_X (w : Fin 4 → F) (i : Fin 4) :
    branchPointEvaluation R w (MvPolynomial.X i) = (Scheme.ΓSpecIso (CommRingCat.of F)).inv (w i) := by
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of F)).inv (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem branchPointEvaluation_irrelevant (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    (HomogeneousIdeal.irrelevant (G R)).toIdeal.map (branchPointEvaluation R w) = ⊤ := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin 4) R) ∈ HomogeneousIdeal.irrelevant (G R) := by
    have hOne : (MvPolynomial.X i : MvPolynomial (Fin 4) R) ∈ G R 1 := MvPolynomial.isHomogeneous_X _ _
    simp [-ZeroMemClass.coe_eq_zero, DirectSum.decompose_of_mem_ne (G R) hOne (by decide : 1 ≠ 0)]
  have hUnit : IsUnit (branchPointEvaluation R w (MvPolynomial.X i)) := by
    rw [branchPointEvaluation_X]
    exact (isUnit_iff_ne_zero.mpr hi).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hX) hUnit

/-- The point of projective space given by a nonzero homogeneous coordinate
vector over the extension field. -/
def branchProjectivePoint (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    Spec (CommRingCat.of F) ⟶ branchProjectiveSpace R :=
  Proj.fromOfGlobalSections (G R) (branchPointEvaluation R w) (branchPointEvaluation_irrelevant R w hi)

set_option backward.isDefEq.respectTransparency false in
theorem branchProjectivePoint_preimage_coordinateOpen (w : Fin 4 → F)
    {i j : Fin 4} (hi : w i ≠ 0) (hj : w j ≠ 0) :
    branchProjectivePoint R w hi ⁻¹ᵁ Proj.basicOpen (G R) (MvPolynomial.X j) = ⊤ := by
  rw [branchProjectivePoint, Proj.fromOfGlobalSections_preimage_basicOpen _ _ _
    (by decide : 0 < 1) (MvPolynomial.isHomogeneous_X _ _), branchPointEvaluation_X]
  exact Scheme.basicOpen_of_isUnit _ ((isUnit_iff_ne_zero.mpr hj).map
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom)

set_option backward.isDefEq.respectTransparency false in
theorem branchProjectivePoint_comp_structureMap (w : Fin 4 → F) {i : Fin 4} (hi : w i ≠ 0) :
    branchProjectivePoint R w hi ≫ branchProjectiveStructureMap R =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) := by
  unfold branchProjectivePoint branchProjectiveStructureMap
  rw [Proj.fromOfGlobalSections_toSpecZero_assoc]
  change (Spec (CommRingCat.of F)).isoSpec.hom ≫ _ = _
  rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  let e := Scheme.ΓSpecIso (CommRingCat.of F)
  change e.hom (e.inv (MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.C r))) = algebraMap R F r
  rw [MvPolynomial.eval₂Hom_C]
  exact ConcreteCategory.congr_hom e.inv_hom_id _

end

end Uniruledness.AbelianCover
