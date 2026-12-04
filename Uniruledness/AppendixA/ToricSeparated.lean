import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Uniruledness.AppendixA.OverlapGeneration

/-!
# The diagonal on pairs of maximal charts

On a pair of affine charts, the diagonal is the common-face inclusion
into the fiber product over the base. It is a closed immersion by
surjectivity of the overlap tensor map.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u
variable (R : Type u) [CommRing R]

/-- The common face as a subscheme of the fiber product of the maximal charts over the base. -/
noncomputable def overlapToChartProduct (i j : MaximalChart) :
    faceScheme R (chartOverlap i j) ⟶
      pullback (faceStructureMap R (chartFacets i)) (faceStructureMap R (chartFacets j)) :=
  pullback.lift (faceMap R Finset.inter_subset_left) (faceMap R Finset.inter_subset_right)
    ((faceMap_comp_structureMap R Finset.inter_subset_left).trans
      (faceMap_comp_structureMap R Finset.inter_subset_right).symm)

set_option backward.isDefEq.respectTransparency false in
theorem overlapToChartProduct_isClosedImmersion (i j : MaximalChart) :
    IsClosedImmersion (overlapToChartProduct R i j) := by
  let e := pullbackSpecIso R (ChartRing R (chartFacets i)) (ChartRing R (chartFacets j))
  let g := CommRingCat.ofHom (overlapTensorMap R i j).toRingHom
  have he : overlapToChartProduct R i j = Spec.map g ≫ e.inv := by
    apply pullback.hom_ext
    · rw [overlapToChartProduct, pullback.lift_fst]
      change faceMap R Finset.inter_subset_left = (Spec.map g ≫ e.inv) ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing R (chartFacets i)))))
          (Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing R (chartFacets j)))))
      dsimp only [e]
      rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, faceMap]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change _ = overlapTensorMap R i j (a ⊗ₜ[R] 1)
      simp [overlapTensorMap]
    · rw [overlapToChartProduct, pullback.lift_snd]
      change faceMap R Finset.inter_subset_right = (Spec.map g ≫ e.inv) ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing R (chartFacets i)))))
          (Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing R (chartFacets j)))))
      dsimp only [e]
      rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, faceMap]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change _ = overlapTensorMap R i j (1 ⊗ₜ[R] a)
      simp [overlapTensorMap]
  rw [he]
  apply (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion (Spec.map g) e.inv).mpr
  exact IsClosedImmersion.spec_of_surjective g (overlapTensorMap_surjective R i j)

set_option backward.isDefEq.respectTransparency false in
theorem toricStructureMap_separated : IsSeparated (toricStructureMap R) := by
  constructor
  let f := toricStructureMap R
  let C := maximalChartCover R
  let U := Scheme.Pullback.openCoverOfLeftRight C C f f
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) U).mpr
  intro ij
  let i : MaximalChart := ij.1
  let j : MaximalChart := ij.2
  let a := maximalChartInclusion R i
  let b := maximalChartInclusion R j
  let s := overlapFace i j
  let ι := toricFaceInclusion R s
  let l := faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
  let r := faceMap R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
  have hl : l ≫ a = ι := faceMap_comp_maximalChartInclusion R s i Finset.inter_subset_left
  have hr : r ≫ b = ι := faceMap_comp_maximalChartInclusion R s j Finset.inter_subset_right
  have hw : l ≫ (a ≫ f) = r ≫ (b ≫ f) := by simp only [← Category.assoc, hl, hr]
  let p : faceScheme R (chartOverlap i j) ⟶ pullback (a ≫ f) (b ≫ f) := pullback.lift l r hw
  let j₀ : pullback (a ≫ f) (b ≫ f) ⟶ pullback f f := U.f ij
  have hj : j₀ = pullback.map _ _ _ _ a b (𝟙 _) (Category.comp_id _) (Category.comp_id _) := by
    simp only [j₀, U, Scheme.Pullback.openCoverOfLeftRight_f]
    rfl
  let e := pullback.congrHom (maximalChartInclusion_comp_structureMap R i)
    (maximalChartInclusion_comp_structureMap R j)
  have he : p ≫ e.hom = overlapToChartProduct R i j := by
    apply pullback.hom_ext <;> simp [e, p, overlapToChartProduct, l, r, pullback.congrHom_hom]
    · exact pullback.lift_fst l r hw
    · exact pullback.lift_snd l r hw
  have hp : IsClosedImmersion p := by
    rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion p e.hom, he]
    exact overlapToChartProduct_isClosedImmersion R i j
  have hface : IsPullback l r a b :=
    IsPullback.of_iso_pullback ⟨commonFace_comp_eq R i j⟩ (commonFacePullbackIso R i j)
      (commonFaceToPullback_fst R i j) (commonFaceToPullback_snd R i j)
  have hcomm : CommSq ι p (pullback.diagonal f) j₀ := ⟨by
    apply pullback.hom_ext <;> simp [hj, p, hl, hr]⟩
  have h₁ (t : PullbackCone (pullback.diagonal f) j₀) :
      t.snd ≫ pullback.fst (a ≫ f) (b ≫ f) ≫ a = t.fst := by
    simpa [hj, Category.assoc] using
      (congrArg (fun k => k ≫ pullback.fst f f) t.condition).symm
  have h₂ (t : PullbackCone (pullback.diagonal f) j₀) :
      t.snd ≫ pullback.snd (a ≫ f) (b ≫ f) ≫ b = t.fst := by
    simpa [hj, Category.assoc] using
      (congrArg (fun k => k ≫ pullback.snd f f) t.condition).symm
  let lift (t : PullbackCone (pullback.diagonal f) j₀) := hface.lift
    (t.snd ≫ pullback.fst _ _) (t.snd ≫ pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, h₁ t, h₂ t])
  have h : IsPullback ι p (pullback.diagonal f) j₀ := by
    apply IsPullback.of_isLimit' hcomm
    refine PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_
    · intro t
      rw [← hl, ← Category.assoc]
      dsimp only [lift]
      rw [hface.lift_fst, Category.assoc, h₁]
    · intro t
      apply pullback.hom_ext
      · simp [p, lift]
      · simp [p, lift]
    · intro t m _ hm
      apply hface.hom_ext
      · simpa [p, lift, Category.assoc] using congrArg (fun k => k ≫ pullback.fst _ _) hm
      · simpa [p, lift, Category.assoc] using congrArg (fun k => k ≫ pullback.snd _ _) hm
  rw [Scheme.Cover.pullbackHom, ← h.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
  exact hp

end Uniruledness.AppendixA
