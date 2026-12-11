import Uniruledness.AbelianCover.BranchCubicProjectiveProduct
import Uniruledness.AbelianCover.ExplicitNormalizationLocalProjective

/-!
# The actual normalized cover in local products with absolute projective space
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance productModelBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A transverse chart of the normalization embeds into the product of
the affine base and absolute projective three-space by its normalized roots. -/
theorem ExplicitBranchTransverseChart.has_projectiveProductModel {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) :
    letI := C.chartOpenImmersion
    letI := C.ground
    let n := toricKummerCoverMap K (hBranchRatio K)
    let U := C.chart ''ᵁ ⊤
    let k := Spec.map (CommRingCat.ofHom (algebraMap K C.ring))
    let s := C.branchSections
    let D := BranchCubicQuotient (s ∘ C.perm)
    ∃ e : (n ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of D),
      ∃ j : (n ⁻¹ᵁ U).toScheme ⟶ pullback k (branchProjectiveStructureMap K),
        IsClosedImmersion j ∧
        j ≫ pullback.fst _ _ ≫ C.chart = (n ∣_ U) ≫ U.ι ∧
        j ≫ pullback.snd _ _ = e.hom ≫ branchCubicToProjective K C.ring s C.perm := by
  letI := C.chartOpenImmersion
  letI := C.ground
  let s := C.branchSections
  obtain ⟨e, he⟩ := ExplicitBranchTransverseChart.has_characterSpecChart K C
  let f := branchCubicQuotientRelabelEquiv s C.perm C.denominator C.denominator_eq
  let E := Scheme.Spec.mapIso f.toRingEquiv.toCommRingCatIso.op
  obtain ⟨j, hJ, hF, hS⟩ :=
    branchCubicQuotient_projectiveProductClosedImmersion K C.ring s C.perm C.denominator C.denominator_eq
  letI : IsClosedImmersion j := hJ
  refine ⟨e ≪≫ E, e.hom ≫ E.hom ≫ j, inferInstance, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← Category.assoc j, hF]
    have hP : E.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap C.ring (BranchCubicQuotient (s ∘ C.perm)))) =
        Spec.map (CommRingCat.ofHom (algebraMap C.ring (BranchAlgebra s))) := by
      change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1
      apply CommRingCat.hom_ext
      exact RingHom.ext f.commutes
    rw [← Category.assoc E.hom, hP]
    exact he
  · simp only [Category.assoc, hS, Iso.trans_hom, s]

end

end Uniruledness.AbelianCover
