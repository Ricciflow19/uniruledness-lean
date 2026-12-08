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
  congr 1
  ring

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

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two maps from a common toric face to the projective spectrum agree. -/
theorem toricProjectiveVertexChart_compatible (i j : MaximalChart) :
    faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i) ≫
      toricProjectiveVertexChart R i =
    faceMap R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j) ≫
      toricProjectiveVertexChart R j := by
  let A := toricHomogeneousGrading R
  let hi := vertex_mem R i
  let hj := vertex_mem R j
  let h := toricProjectiveOverlapFaceMap R i j
  let u := Spec.map (CommRingCat.ofHom h)
  let f := faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
  let g := faceMap R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
  let e := (Scheme.Spec.mapIso (toricVertexAwayRingEquiv R i).toCommRingCatIso.op).hom
  let d := (Scheme.Spec.mapIso (toricVertexAwayRingEquiv R j).toCommRingCatIso.op).hom
  let p : Spec (CommRingCat.of (ToricVertexAway R i)) ⟶ toricProjectiveModel R :=
    Proj.awayι A (vertexMonomial R i) hi (by decide)
  let q : Spec (CommRingCat.of (ToricVertexAway R j)) ⟶ toricProjectiveModel R :=
    Proj.awayι A (vertexMonomial R j) hj (by decide)
  have hL : f ≫ e = u ≫ Spec.map (CommRingCat.ofHom (vertexLeftMap R i j)) := by
    change Spec.map (CommRingCat.ofHom (restrictChartRing R
        (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (toricDehomogenizeAway R i)) =
        Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom (vertexLeftMap R i j))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      toricProjectiveOverlapFaceMap_left] <;> rfl
  have hR : g ≫ d = u ≫ Spec.map (CommRingCat.ofHom (vertexRightMap R i j)) := by
    change Spec.map (CommRingCat.ofHom (restrictChartRing R
        (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (toricDehomogenizeAway R j)) =
        Spec.map (CommRingCat.ofHom h) ≫ Spec.map (CommRingCat.ofHom (vertexRightMap R i j))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      toricProjectiveOverlapFaceMap_right] <;> rfl
  change f ≫ e ≫ p = g ≫ d ≫ q
  rw [← Category.assoc f e, ← Category.assoc g d, hL, hR, Category.assoc, Category.assoc]
  have hLeft : Spec.map (CommRingCat.ofHom (vertexLeftMap R i j)) ≫ p =
      Proj.awayι A (vertexMonomial R i * vertexMonomial R j)
        (SetLike.mul_mem_graded hi hj) (by decide) :=
    Proj.SpecMap_awayMap_awayι A hi (by decide) hj rfl
  have hRight : Spec.map (CommRingCat.ofHom (vertexRightMap R i j)) ≫ q =
      Proj.awayι A (vertexMonomial R i * vertexMonomial R j)
        (SetLike.mul_mem_graded hi hj) (by decide) :=
    Proj.SpecMap_awayMap_awayι A hj (by decide) hi (mul_comm _ _)
  rw [hLeft, hRight]

end Uniruledness.AppendixA
