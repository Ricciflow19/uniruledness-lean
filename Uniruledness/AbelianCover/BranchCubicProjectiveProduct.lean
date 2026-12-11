import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Uniruledness.AbelianCover.AffinePolynomialBaseChange
import Uniruledness.AbelianCover.BranchAlgebraRelabeling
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
    mvPolynomial_baseChange_isPullback (Fin 3) (K := CommRingCat.of K) (R := CommRingCat.of R)
      (CommRingCat.ofHom (algebraMap K R))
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
  · have hb : b.inv ≫ pullback.fst (pullback.snd f v) c ≫ pullback.fst f v =
        pullback.fst f (c ≫ v) := pullbackLeftPullbackSndIso_inv_fst f v c
    calc
      j ≫ pullback.fst f v = q ≫ e.hom ≫ d.hom ≫
          (b.inv ≫ pullback.fst (pullback.snd f v) c ≫ pullback.fst f v) := by
        simp only [j, Category.assoc]
      _ = q ≫ e.hom ≫ (d.hom ≫ pullback.fst f (c ≫ v)) := by rw [hb]
      _ = q ≫ (e.hom ≫ pullback.fst f g) := by rw [(hD hc.symm).1]
      _ = _ := by
        rw [h.isoPullback_hom_fst, ← Spec.map_comp]
        rfl
  · have hb : b.inv ≫ pullback.fst (pullback.snd f v) c ≫ pullback.snd f v =
        pullback.snd f (c ≫ v) ≫ c := pullbackLeftPullbackSndIso_inv_fst_snd f v c
    calc
      j ≫ pullback.snd f v = q ≫ e.hom ≫ d.hom ≫
          (b.inv ≫ pullback.fst (pullback.snd f v) c ≫ pullback.snd f v) := by
        simp only [j, Category.assoc]
      _ = q ≫ e.hom ≫ (d.hom ≫ pullback.snd f (c ≫ v)) ≫ c := by
        rw [hb] <;> simp only [Category.assoc]
      _ = q ≫ (e.hom ≫ pullback.snd f g) ≫ c := by
        rw [(hD hc.symm).2] <;> simp only [Category.assoc]
      _ = _ := by
        rw [h.isoPullback_hom_snd, ← Category.assoc, ← Spec.map_comp]
        rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the chosen denominator is a unit, the cubic chart is finite over
its coefficient ring and its immersion into the projective product is closed. -/
theorem branchCubicQuotient_projectiveProductClosedImmersion
    (s : Fin 4 → R) (π : Equiv.Perm (Fin 4)) (u : Rˣ) (hu : s (π 3) = ↑u) :
    ∃ j : Spec (CommRingCat.of (BranchCubicQuotient (s ∘ π))) ⟶
        pullback (base K R) (branchProjectiveStructureMap K),
      IsClosedImmersion j ∧
      j ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap R (BranchCubicQuotient (s ∘ π)))) ∧
      j ≫ pullback.snd _ _ = branchCubicToProjective K R s π := by
  obtain ⟨j, hJ, hF, hS⟩ := branchCubicQuotient_projectiveProductImmersion K R s π
  letI : IsImmersion j := hJ
  let B := BranchCubicQuotient (s ∘ π)
  let e := branchCubicQuotientRelabelEquiv s π u hu
  letI : Module.Finite R (BranchAlgebra s) :=
    Module.Finite.of_surjective (branchAlgebraCoordinates s).symm.toLinearMap
      (branchAlgebraCoordinates s).symm.surjective
  letI : Module.Finite R B := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let g := pullback.fst (base K R) (branchProjectiveStructureMap K)
  letI : IsSeparated (branchProjectiveStructureMap K) := by
    unfold branchProjectiveStructureMap
    infer_instance
  letI : IsFinite (j ≫ g) := by
    change IsFinite (j ≫ pullback.fst (base K R) (branchProjectiveStructureMap K))
    rw [hF, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  letI : IsProper j := IsProper.of_comp j g
  exact ⟨j, IsClosedImmersion.of_isPreimmersion j j.isClosedMap.isClosed_range, hF, hS⟩

end

end Uniruledness.AbelianCover
