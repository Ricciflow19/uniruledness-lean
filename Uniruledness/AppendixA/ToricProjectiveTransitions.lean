import Uniruledness.AppendixA.ToricProjectiveOverlaps

/-!
# Comparing projective chart maps on common faces

The homogeneous localization at the product of two vertex monomials
maps to the common-face ring. Its two restrictions are the chart maps
for the original toric gluing.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

variable (R : Type u) [CommRing R]

private noncomputable abbrev vertexMonomial (i : MaximalChart) := toricHomogeneousMonomial R (Sum.inl i)

private theorem vertex_mem (i : MaximalChart) :
    vertexMonomial R i ∈ toricHomogeneousGrading R 1 :=
  toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)

private abbrev vertexProductAway (i j : MaximalChart) :=
  Away (toricHomogeneousGrading R) (vertexMonomial R i * vertexMonomial R j)

private noncomputable def vertexLeftMap (i j : MaximalChart) :
    ToricVertexAway R i →+* vertexProductAway R i j :=
  HomogeneousLocalization.awayMap (toricHomogeneousGrading R) (vertex_mem R j) rfl

private noncomputable def vertexRightMap (i j : MaximalChart) :
    ToricVertexAway R j →+* vertexProductAway R i j :=
  HomogeneousLocalization.awayMap (toricHomogeneousGrading R) (vertex_mem R i)
    (mul_comm (vertexMonomial R i) (vertexMonomial R j))

set_option backward.isDefEq.respectTransparency false in
private theorem vertexFraction_change (i j : MaximalChart) (n : ℕ)
    (a : ToricHomogeneousRing R) (ha : a ∈ toricHomogeneousGrading R (n • (1 : ℕ))) :
    vertexLeftMap R i j (Away.mk (toricHomogeneousGrading R) (vertex_mem R i) n a ha) =
      vertexRightMap R i j (Away.mk (toricHomogeneousGrading R) (vertex_mem R j) n a ha) *
        (vertexLeftMap R i j (toricProjectiveVertexRatio R i j)) ^ n := by
  apply HomogeneousLocalization.val_injective
  simp only [vertexLeftMap, vertexRightMap, toricProjectiveVertexRatio, Away.isLocalizationElem,
    awayMap_mk, val_mul, val_pow, Away.val_mk, Localization.mk_pow, Localization.mk_mul]
  simp only [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq', SubmonoidClass.coe_pow,
    Submonoid.coe_mul, Subtype.coe_mk, pow_one, mul_pow,
    pow_right_comm (vertexMonomial R j) 2 n]
  congr 1 <;> ring

private noncomputable def faceLeftMap (i j : MaximalChart) :
    ToricVertexAway R i →+* ChartRing R (chartOverlap i j) :=
  (restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)).toRingHom.comp
    (toricDehomogenizeAway R i)

private noncomputable def faceRightMap (i j : MaximalChart) :
    ToricVertexAway R j →+* ChartRing R (chartOverlap i j) :=
  (restrictChartRing R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)).toRingHom.comp
    (toricDehomogenizeAway R j)

private theorem faceLeftMap_vertexRatio (i j : MaximalChart) :
    faceLeftMap R i j (toricProjectiveVertexRatio R i j) =
      restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
        (vertexChangeMonomial R i j) := by
  change restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
    (toricDehomogenizeAway R i (toricProjectiveVertexRatio R i j)) = _
  rw [toricDehomogenizeAway_vertexRatio]

private theorem faceLeftMap_vertexRatio_isUnit (i j : MaximalChart) :
    IsUnit (faceLeftMap R i j (toricProjectiveVertexRatio R i j)) := by
  rw [faceLeftMap_vertexRatio]
  exact isUnit_iff_exists_inv.mpr ⟨_, vertexChangeMonomial_mul_reverse R i j⟩

private noncomputable def toricProjectiveOverlapFaceMap (i j : MaximalChart) :
    vertexProductAway R i j →+* ChartRing R (chartOverlap i j) := by
  letI := (vertexLeftMap R i j).toAlgebra
  letI : IsLocalization.Away (toricProjectiveVertexRatio R i j) (vertexProductAway R i j) :=
    Away.isLocalization_mul (vertex_mem R i) (vertex_mem R j) rfl (by decide)
  exact IsLocalization.Away.lift (toricProjectiveVertexRatio R i j) (faceLeftMap_vertexRatio_isUnit R i j)

private theorem toricProjectiveOverlapFaceMap_left (i j : MaximalChart) :
    (toricProjectiveOverlapFaceMap R i j).comp (vertexLeftMap R i j) = faceLeftMap R i j := by
  letI := (vertexLeftMap R i j).toAlgebra
  letI : IsLocalization.Away (toricProjectiveVertexRatio R i j) (vertexProductAway R i j) :=
    Away.isLocalization_mul (vertex_mem R i) (vertex_mem R j) rfl (by decide)
  exact IsLocalization.Away.lift_comp (toricProjectiveVertexRatio R i j) _

set_option backward.isDefEq.respectTransparency false in
private theorem toricProjectiveOverlapFaceMap_right (i j : MaximalChart) :
    (toricProjectiveOverlapFaceMap R i j).comp (vertexRightMap R i j) = faceRightMap R i j := by
  let h := toricProjectiveOverlapFaceMap R i j
  have hLeft (x : ToricVertexAway R i) : h (vertexLeftMap R i j x) = faceLeftMap R i j x :=
    DFunLike.congr_fun (toricProjectiveOverlapFaceMap_left R i j) x
  apply RingHom.ext
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (toricHomogeneousGrading R) (vertex_mem R j) z
  have hFraction := congrArg h (vertexFraction_change R i j n a ha)
  rw [map_mul, map_pow] at hFraction
  simp only [hLeft] at hFraction
  have hCompare := toricDehomogenize_compare_on_face R i j n a (by simpa [nsmul_eq_mul] using ha)
  have hExpected : faceLeftMap R i j (Away.mk (toricHomogeneousGrading R) (vertex_mem R i) n a ha) =
    faceRightMap R i j (Away.mk (toricHomogeneousGrading R) (vertex_mem R j) n a ha) *
      faceLeftMap R i j (toricProjectiveVertexRatio R i j) ^ n := by
    change restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
      (toricDehomogenizeAway R i (Away.mk (toricHomogeneousGrading R) (vertex_mem R i) n a ha)) =
        restrictChartRing R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
          (toricDehomogenizeAway R j (Away.mk (toricHomogeneousGrading R) (vertex_mem R j) n a ha)) *
          faceLeftMap R i j (toricProjectiveVertexRatio R i j) ^ n
    rw [toricDehomogenizeAway_mk, toricDehomogenizeAway_mk, faceLeftMap_vertexRatio]
    exact hCompare
  exact ((faceLeftMap_vertexRatio_isUnit R i j).pow n).mul_right_cancel
    (hFraction.symm.trans hExpected)

/-- The map from the common face to the standard open of the vertex product. -/
private noncomputable def projectiveFaceInclusion (i j : MaximalChart) :
    Spec (CommRingCat.of (vertexProductAway R i j)) ⟶ toricProjectiveModel R :=
  Proj.awayι (toricHomogeneousGrading R) (vertexMonomial R i * vertexMonomial R j)
    (SetLike.mul_mem_graded (vertex_mem R i) (vertex_mem R j)) (by decide)

private noncomputable def projectiveAwayInclusion (i : MaximalChart) :
    Spec (CommRingCat.of (ToricVertexAway R i)) ⟶ toricProjectiveModel R :=
  Proj.awayι (toricHomogeneousGrading R) (vertexMonomial R i) (vertex_mem R i) (by decide)

private noncomputable def projectiveOverlapToSpec (i j : MaximalChart) :
    faceScheme R (chartOverlap i j) ⟶ Spec (CommRingCat.of (vertexProductAway R i j)) :=
  Spec.map (CommRingCat.ofHom (toricProjectiveOverlapFaceMap R i j))

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveFaceLeft_spec (i j : MaximalChart) :
    faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i) ≫
      Spec.map (CommRingCat.ofHom (toricDehomogenizeAway R i)) =
    projectiveOverlapToSpec R i j ≫ Spec.map (CommRingCat.ofHom (vertexLeftMap R i j)) := by
  unfold faceMap projectiveOverlapToSpec
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    toricProjectiveOverlapFaceMap_left] <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveFaceRight_spec (i j : MaximalChart) :
    faceMap R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j) ≫
      Spec.map (CommRingCat.ofHom (toricDehomogenizeAway R j)) =
    projectiveOverlapToSpec R i j ≫ Spec.map (CommRingCat.ofHom (vertexRightMap R i j)) := by
  unfold faceMap projectiveOverlapToSpec
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    toricProjectiveOverlapFaceMap_right] <;> rfl

private theorem projectiveFaceLeft_away (i j : MaximalChart) :
    Spec.map (CommRingCat.ofHom (vertexLeftMap R i j)) ≫ projectiveAwayInclusion R i =
      projectiveFaceInclusion R i j :=
  Proj.SpecMap_awayMap_awayι (toricHomogeneousGrading R)
    (vertex_mem R i) (by decide) (vertex_mem R j) rfl

private theorem awayι_mul_right {A S : Type u} [CommRing A] [SetLike S A]
    [AddSubgroupClass S A] (B : ℕ → S) [GradedRing B]
    {a b : A} (ha : a ∈ B 1) (hb : b ∈ B 1) :
    Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap B ha (mul_comm a b))) ≫
      Proj.awayι B b hb (by decide) =
        Proj.awayι B (a * b) (SetLike.mul_mem_graded ha hb) (by decide) :=
  Proj.SpecMap_awayMap_awayι B hb (by decide) ha (mul_comm a b)

private theorem projectiveFaceRight_away (i j : MaximalChart) :
    Spec.map (CommRingCat.ofHom (vertexRightMap R i j)) ≫ projectiveAwayInclusion R j =
      projectiveFaceInclusion R i j :=
  awayι_mul_right (toricHomogeneousGrading R) (vertex_mem R i) (vertex_mem R j)

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveFaceLeft_comp (i j : MaximalChart) :
    faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i) ≫
      toricProjectiveVertexChart R i = projectiveOverlapToSpec R i j ≫ projectiveFaceInclusion R i j := by
  change _ ≫ Spec.map (CommRingCat.ofHom (toricDehomogenizeAway R i)) ≫ projectiveAwayInclusion R i = _
  rw [← Category.assoc, projectiveFaceLeft_spec, Category.assoc, projectiveFaceLeft_away]

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveFaceRight_comp (i j : MaximalChart) :
    faceMap R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j) ≫
      toricProjectiveVertexChart R j = projectiveOverlapToSpec R i j ≫ projectiveFaceInclusion R i j := by
  change _ ≫ Spec.map (CommRingCat.ofHom (toricDehomogenizeAway R j)) ≫ projectiveAwayInclusion R j = _
  rw [← Category.assoc, projectiveFaceRight_spec, Category.assoc, projectiveFaceRight_away]

/-- The two maps from a common toric face to the projective spectrum agree. -/
theorem toricProjectiveVertexChart_compatible (i j : MaximalChart) :
    faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i) ≫
      toricProjectiveVertexChart R i =
    faceMap R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j) ≫
      toricProjectiveVertexChart R j :=
  (projectiveFaceLeft_comp R i j).trans (projectiveFaceRight_comp R i j).symm

end Uniruledness.AppendixA
