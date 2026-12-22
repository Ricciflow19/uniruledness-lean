import Uniruledness.AbelianCover.ExplicitBranchComplexEvaluations
import Uniruledness.AbelianCover.ExplicitNormalizationLocalProjective
import Uniruledness.AppendixA.AffineExtensionFieldPoints

/-!
# Complex evaluations cover the actual normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

local instance evaluationCoverIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance evaluationCoverCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev p := toricStructureMap ℂ
private abbrev k := Spec (CommRingCat.of ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every complex point of the constructed normalization is
represented by evaluation on an affine character chart over the
ground field. -/
theorem hBranchComplexKummer_complexPoint_has_chartEvaluation
    (x : k ⟶ Z) (hx : x ≫ n ≫ p = 𝟙 k) :
    ∃ (i : MaximalChart) (C : ExplicitBranchTransverseChart ℂ i),
      letI := C.ground
      letI := C.chartOpenImmersion
      let U := C.chart ''ᵁ ⊤
      let V := n ⁻¹ᵁ U
      ∃ (e : V.toScheme ≅ Spec (CommRingCat.of (BranchAlgebra C.branchSections)))
        (g : BranchAlgebra C.branchSections →ₐ[ℂ] ℂ),
        x = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ e.inv ≫ V.ι ∧
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (BranchAlgebra C.branchSections))) =
          V.ι ≫ n ≫ p := by
  let s := IsLocalRing.closedPoint ℂ
  obtain ⟨i, a, ha⟩ := hBranchPolynomialCharts_cover ℂ ((x ≫ n) s)
  obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood ℂ i a
    hBranchComplexCubeRoot_primitive
  letI := C.ground
  letI := C.chartOpenImmersion
  let U := C.chart ''ᵁ ⊤
  let V := n ⁻¹ᵁ U
  let B := BranchAlgebra C.branchSections
  obtain ⟨e, he⟩ := ExplicitBranchTransverseChart.has_characterSpecChart ℂ C
  have he' : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap C.ring B)) ≫ C.chart = V.ι ≫ n := by
    rw [morphismRestrict_ι] at he
    exact he
  have hGround : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) = V.ι ≫ n ≫ p := by
    have h := congrArg (fun f => f ≫ p) he'
    simp only [Category.assoc] at h
    rw [C.overGround, ← Spec.map_comp] at h
    exact h
  have hxV : x s ∈ V := by
    change (x ≫ n) s ∈ U
    rw [← ha]
    exact hC
  have hxRange : Set.range x ⊆ Set.range V.ι := by
    rintro _ ⟨t, rfl⟩
    have ht : t = s := Subsingleton.elim _ _
    rw [ht]
    exact ⟨⟨x s, hxV⟩, rfl⟩
  let x' := IsOpenImmersion.lift V.ι x hxRange
  have hX : x' ≫ V.ι = x := IsOpenImmersion.lift_fac _ _ _
  have hE : (x' ≫ e.hom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
    rw [Category.assoc, hGround, ← Category.assoc, ← Category.assoc, hX]
    simpa only [Category.assoc, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using hx
  let E := affineExtensionFieldPointEquiv ℂ ℂ B
  let g := E ⟨x' ≫ e.hom, hE⟩
  have hG : Spec.map (CommRingCat.ofHom g.toRingHom) = x' ≫ e.hom := by
    rw [← affineExtensionFieldPointEquiv_symm_val ℂ ℂ B]
    exact congrArg Subtype.val (E.symm_apply_apply ⟨x' ≫ e.hom, hE⟩)
  refine ⟨i, C, e, g, ?_, hGround⟩
  rw [hG, Category.assoc, Iso.hom_inv_id_assoc, hX]

end

end Uniruledness.AbelianCover
