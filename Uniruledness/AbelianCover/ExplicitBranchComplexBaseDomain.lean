import Uniruledness.AbelianCover.ComplexAffineEvaluationOpens
import Uniruledness.AbelianCover.ExplicitBranchComplexEvaluations
import Uniruledness.AppendixA.AffineExtensionFieldPoints

/-!
# The complex domain of a transverse affine normalization chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA

noncomputable section

local instance branchDomainIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance branchDomainCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev A := MvPolynomial (Fin 3) ℂ
private abbrev V := Fin 3 → ℂ
private abbrev K := Spec (CommRingCat.of ℂ)

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the polynomial affine chart to the selected transverse
affine open gives an open immersion. -/
theorem ExplicitBranchTransverseChart.complexPolynomialRestriction_isOpenImmersion :
    IsOpenImmersion (Spec.map C.polyRestriction) := by
  letI := C.chartOpenImmersion
  letI : IsOpenImmersion (Spec.map C.polyRestriction ≫ hBranchPolynomialChart ℂ i) := by
    rw [C.polyRestriction_comp]
    infer_instance
  exact IsOpenImmersion.of_comp (Spec.map C.polyRestriction) (hBranchPolynomialChart ℂ i)

/-- The subset of the original polynomial coordinates over which
this transverse affine chart is defined. -/
def ExplicitBranchTransverseChart.complexBaseDomain : Set V :=
  complexAffineEvaluationPrime ⁻¹' range (Spec.map C.polyRestriction)

/-- This affine chart has an open domain in the ordinary complex
topology. -/
theorem ExplicitBranchTransverseChart.isOpen_complexBaseDomain :
    IsOpen C.complexBaseDomain := by
  letI := C.complexPolynomialRestriction_isOpenImmersion
  exact (Spec.map C.polyRestriction).isOpenEmbedding.isOpen_range.preimage
    complexAffineEvaluationPrime_continuous

set_option backward.isDefEq.respectTransparency false in
theorem ExplicitBranchTransverseChart.complexBaseEvaluation_morphism :
    letI := C.ground
    ∀ g : C.ring →ₐ[ℂ] ℂ,
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map C.polyRestriction =
        complexAffinePoint (C.complexPolynomialCoordinates g) := by
  letI := C.ground
  intro g
  rw [complexAffinePoint, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (C.eval_polynomialRestriction g)

set_option backward.isDefEq.respectTransparency false in
/-- The coordinates of a valid complex evaluation belong to the
actual affine chart domain. -/
theorem ExplicitBranchTransverseChart.complexPolynomialCoordinates_mem_complexBaseDomain :
    letI := C.ground
    ∀ g : C.ring →ₐ[ℂ] ℂ, C.complexPolynomialCoordinates g ∈ C.complexBaseDomain := by
  letI := C.ground
  intro g
  let t := IsLocalRing.closedPoint ℂ
  have hEq := congrArg (fun f : K ⟶ Spec (CommRingCat.of A) => f t)
    (C.complexBaseEvaluation_morphism g)
  change (Spec.map C.polyRestriction) (Spec.map (CommRingCat.ofHom g.toRingHom) t) =
    complexAffinePoint (C.complexPolynomialCoordinates g) t at hEq
  rw [complexAffinePoint_closedPoint] at hEq
  exact ⟨Spec.map (CommRingCat.ofHom g.toRingHom) t, hEq⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every complex base coordinate in the open domain lifts to
exactly one complex evaluation of the localized chart ring. -/
theorem ExplicitBranchTransverseChart.complexBaseDomain_iff_existsUnique :
    letI := C.ground
    ∀ z : V, z ∈ C.complexBaseDomain ↔
      ∃! g : C.ring →ₐ[ℂ] ℂ, C.complexPolynomialCoordinates g = z := by
  letI := C.ground
  letI := C.complexPolynomialRestriction_isOpenImmersion
  let j := Spec.map C.polyRestriction
  intro z
  constructor
  · intro hz
    have hRange : range (complexAffinePoint z) ⊆ range j := by
      rintro _ ⟨t, rfl⟩
      have ht : t = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      rw [ht, complexAffinePoint_closedPoint]
      exact hz
    let a := IsOpenImmersion.lift j (complexAffinePoint z) hRange
    have ha : a ≫ j = complexAffinePoint z := IsOpenImmersion.lift_fac _ _ _
    have hMap : j ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ C.ring)) := by
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext C.complexPolynomialRestriction.commutes
    have hg : a ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ C.ring)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
      rw [← hMap, ← Category.assoc, ha]
      exact ((affineExtensionFieldPointEquiv ℂ ℂ A).symm (MvPolynomial.aeval z)).property
    let E := affineExtensionFieldPointEquiv ℂ ℂ C.ring
    let g := E ⟨a, hg⟩
    have hG : Spec.map (CommRingCat.ofHom g.toRingHom) = a := by
      rw [← affineExtensionFieldPointEquiv_symm_val ℂ ℂ C.ring]
      exact congrArg Subtype.val (E.symm_apply_apply ⟨a, hg⟩)
    have hCoords : complexAffinePoint (C.complexPolynomialCoordinates g) = complexAffinePoint z := by
      rw [← C.complexBaseEvaluation_morphism g, hG, ha]
    have hCoordEq : C.complexPolynomialCoordinates g = z := by
      unfold complexAffinePoint at hCoords
      have hPoly := Spec.map_injective hCoords
      funext k
      have hAt := ConcreteCategory.congr_hom hPoly (MvPolynomial.X k)
      change MvPolynomial.aeval (C.complexPolynomialCoordinates g) (MvPolynomial.X k) =
        MvPolynomial.aeval z (MvPolynomial.X k) at hAt
      simpa only [MvPolynomial.aeval_X] using hAt
    refine ⟨g, hCoordEq, fun b hb => ?_⟩
    have hSpec : Spec.map (CommRingCat.ofHom b.toRingHom) = Spec.map (CommRingCat.ofHom g.toRingHom) := by
      apply (cancel_mono j).mp
      rw [C.complexBaseEvaluation_morphism b, C.complexBaseEvaluation_morphism g, hb, hCoordEq]
    exact AlgHom.ext (fun t => ConcreteCategory.congr_hom (Spec.map_injective hSpec) t)
  · rintro ⟨g, rfl, _⟩
    exact C.complexPolynomialCoordinates_mem_complexBaseDomain g

end

end Uniruledness.AbelianCover
