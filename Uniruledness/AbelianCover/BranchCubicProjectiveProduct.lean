import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Uniruledness.AbelianCover.AffinePolynomialBaseChange
import Uniruledness.AbelianCover.BranchProjectiveIncidenceScheme

/-!
# Cubic branch charts in a product with absolute projective space
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

variable (K R : Type u) [CommRing K] [CommRing R] [Algebra K R]

private abbrev P := MvPolynomial (Fin 3) R

private abbrev base := Spec.map (CommRingCat.ofHom (algebraMap K R))

private abbrev polynomialGroundMap : MvPolynomial (Fin 3) K →+* P R :=
  MvPolynomial.map (algebraMap K R)

/-- Evaluating the three affine radical coordinates gives a morphism to
absolute projective space in the chart for the chosen denominator. -/
def branchCubicToProjective (s : Fin 4 → R) (π : Equiv.Perm (Fin 4)) :
    Spec (CommRingCat.of (BranchCubicQuotient (s ∘ π))) ⟶ branchProjectiveSpace K :=
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp (polynomialGroundMap K R))) ≫
    branchProjectiveCoordinateAffineInclusion K π

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cubic equations define an immersion into the product of the
coefficient spectrum and absolute projective three-space. -/
theorem branchCubicQuotient_projectiveProductImmersion (s : Fin 4 → R) (π : Equiv.Perm (Fin 4)) :
    ∃ j : Spec (CommRingCat.of (BranchCubicQuotient (s ∘ π))) ⟶
        pullback (base K R) (branchProjectiveStructureMap K),
      IsImmersion j ∧
      j ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap R (BranchCubicQuotient (s ∘ π)))) ∧
      j ≫ pullback.snd _ _ = branchCubicToProjective K R s π := by
  let c := branchProjectiveCoordinateAffineInclusion K π
  let v := branchProjectiveStructureMap K
  let f := base K R
  let g := Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (Fin 3) K))
  let t := Spec.map (CommRingCat.ofHom (polynomialGroundMap K R))
  let p := Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* P R))
  let I : Ideal (P R) := Ideal.span (Set.range (branchCubicRelation (s ∘ π)))
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hc : c ≫ v = g := branchProjectiveCoordinateAffineInclusion_comp_structureMap K π
  let h : IsPullback p t f g :=
    mvPolynomial_baseChange_isPullback (Fin 3) (CommRingCat.ofHom (algebraMap K R))
  let e := h.isoPullback
  let d := pullback.congrHom (rfl : f = f) hc.symm
  let b := pullbackLeftPullbackSndIso f v c
  let j := q ≫ e.hom ≫ d.hom ≫ b.inv ≫ pullback.fst (pullback.snd f v) c
  letI : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk I))
    Ideal.Quotient.mk_surjective
  have hD {g₀ g₁ : Spec (CommRingCat.of (MvPolynomial (Fin 3) K)) ⟶ Spec (CommRingCat.of K)}
      (hg : g₀ = g₁) :
      (pullback.congrHom (rfl : f = f) hg).hom ≫ pullback.fst f g₁ = pullback.fst f g₀ ∧
      (pullback.congrHom (rfl : f = f) hg).hom ≫ pullback.snd f g₁ = pullback.snd f g₀ := by
    subst g₁
    simp [pullback.congrHom]
  refine ⟨j, inferInstance, ?_, ?_⟩
  · simp only [j, b, Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
    rw [← Category.assoc d.hom, (hD hc.symm).1, ← Category.assoc e.hom, h.isoPullback_hom_fst]
    rw [← Spec.map_comp]
    rfl
  · simp only [j, b, Category.assoc, pullbackLeftPullbackSndIso_inv_fst_snd]
    rw [← Category.assoc d.hom, (hD hc.symm).2, ← Category.assoc e.hom, h.isoPullback_hom_snd]
    change q ≫ t ≫ c = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl

end

end Uniruledness.AbelianCover
