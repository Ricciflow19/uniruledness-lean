import Uniruledness.AppendixA.ToricProjectiveTransitions

/-!
# The projective model of the toric scheme

Both schemes have the same maximal affine charts and common-face
overlaps. The respective chart inclusions glue to inverse morphisms.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable (R : Type u) [CommRing R]

private theorem projectiveFaceRange_eq_pullbackFst (i j : MaximalChart) :
    Set.range (faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)) =
      Set.range (pullback.fst (toricProjectiveVertexChart R i) (toricProjectiveVertexChart R j)) := by
  rw [IsOpenImmersion.range_pullbackFst, toricProjectiveVertexChart_opensRange,
    toricProjectiveVertexChart_preimage_vertex]
  exact faceMap_range R (Finset.Subset.rfl : chartFacets i ⊆ _) Finset.inter_subset_left

/-- A common face is the pullback of the two vertex chart maps to `Proj`. -/
noncomputable def toricProjectiveFacePullbackIso (i j : MaximalChart) :
    faceScheme R (chartOverlap i j) ≅
      pullback (toricProjectiveVertexChart R i) (toricProjectiveVertexChart R j) := by
  let _ : IsOpenImmersion (faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)) :=
    faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) Finset.inter_subset_left
  exact IsOpenImmersion.isoOfRangeEq _ _ (projectiveFaceRange_eq_pullbackFst R i j)

@[reassoc, simp]
theorem toricProjectiveFacePullbackIso_hom_fst (i j : MaximalChart) :
    (toricProjectiveFacePullbackIso R i j).hom ≫
      pullback.fst (toricProjectiveVertexChart R i) (toricProjectiveVertexChart R j) =
        faceMap R Finset.inter_subset_left := by
  let _ : IsOpenImmersion (faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)) :=
    faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) Finset.inter_subset_left
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ (projectiveFaceRange_eq_pullbackFst R i j)

@[reassoc, simp]
theorem toricProjectiveFacePullbackIso_hom_snd (i j : MaximalChart) :
    (toricProjectiveFacePullbackIso R i j).hom ≫
      pullback.snd (toricProjectiveVertexChart R i) (toricProjectiveVertexChart R j) =
        faceMap R Finset.inter_subset_right := by
  apply (cancel_mono (toricProjectiveVertexChart R j)).mp
  rw [Category.assoc, ← pullback.condition, ← Category.assoc,
    toricProjectiveFacePullbackIso_hom_fst, toricProjectiveVertexChart_compatible]

set_option backward.isDefEq.respectTransparency false in
private theorem toricToProjective_gluing (i j : MaximalChart) :
    pullback.fst (maximalChartInclusion R i) (maximalChartInclusion R j) ≫ toricProjectiveVertexChart R i =
      pullback.snd (maximalChartInclusion R i) (maximalChartInclusion R j) ≫ toricProjectiveVertexChart R j := by
  apply (cancel_epi (commonFacePullbackIso R i j).hom).mp
  change commonFaceToPullback R i j ≫ _ = commonFaceToPullback R i j ≫ _
  rw [← Category.assoc, ← Category.assoc, commonFaceToPullback_fst, commonFaceToPullback_snd]
  exact toricProjectiveVertexChart_compatible R i j

set_option backward.isDefEq.respectTransparency false in
private theorem projectiveToToric_gluing (i j : MaximalChart) :
    pullback.fst (toricProjectiveVertexChart R i) (toricProjectiveVertexChart R j) ≫ maximalChartInclusion R i =
      pullback.snd (toricProjectiveVertexChart R i) (toricProjectiveVertexChart R j) ≫ maximalChartInclusion R j := by
  apply (cancel_epi (toricProjectiveFacePullbackIso R i j).hom).mp
  rw [← Category.assoc, ← Category.assoc, toricProjectiveFacePullbackIso_hom_fst,
    toricProjectiveFacePullbackIso_hom_snd]
  exact commonFace_comp_eq R i j

private noncomputable def toricToProjective : toricScheme R ⟶ toricProjectiveModel R :=
  (maximalChartCover R).glueMorphisms (toricProjectiveVertexChart R) (toricToProjective_gluing R)

private noncomputable def projectiveToToric : toricProjectiveModel R ⟶ toricScheme R :=
  (toricProjectiveVertexCover R).glueMorphisms (maximalChartInclusion R) (projectiveToToric_gluing R)

@[reassoc, simp]
private theorem maximalChartInclusion_toricToProjective (i : MaximalChart) :
    maximalChartInclusion R i ≫ toricToProjective R = toricProjectiveVertexChart R i :=
  (maximalChartCover R).ι_glueMorphisms _ _ i

@[reassoc, simp]
private theorem toricProjectiveVertexChart_projectiveToToric (i : MaximalChart) :
    toricProjectiveVertexChart R i ≫ projectiveToToric R = maximalChartInclusion R i :=
  (toricProjectiveVertexCover R).ι_glueMorphisms _ _ i

set_option backward.isDefEq.respectTransparency false in
/-- The toric scheme constructed from the fan is the projective spectrum of its homogeneous coordinate ring. -/
noncomputable def toricProjectiveModelIso : toricScheme R ≅ toricProjectiveModel R where
  hom := toricToProjective R
  inv := projectiveToToric R
  hom_inv_id := by
    apply (maximalChartCover R).hom_ext
    intro i
    change maximalChartInclusion R i ≫ toricToProjective R ≫ projectiveToToric R =
      maximalChartInclusion R i ≫ 𝟙 _
    simp only [maximalChartInclusion_toricToProjective_assoc,
      toricProjectiveVertexChart_projectiveToToric, Category.comp_id]
  inv_hom_id := by
    apply (toricProjectiveVertexCover R).hom_ext
    intro i
    change toricProjectiveVertexChart R i ≫ projectiveToToric R ≫ toricToProjective R =
      toricProjectiveVertexChart R i ≫ 𝟙 _
    simp only [toricProjectiveVertexChart_projectiveToToric_assoc,
      maximalChartInclusion_toricToProjective, Category.comp_id]

@[reassoc, simp]
theorem maximalChartInclusion_toricProjectiveModelIso (i : MaximalChart) :
    maximalChartInclusion R i ≫ (toricProjectiveModelIso R).hom = toricProjectiveVertexChart R i :=
  maximalChartInclusion_toricToProjective R i

/-- The projective model has the coefficient ring as its base. -/
noncomputable def toricProjectiveStructureMap :
    toricProjectiveModel R ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (toricHomogeneousGrading R) ≫
    Spec.map (CommRingCat.ofHom (toricHomogeneousConstant R))

set_option backward.isDefEq.respectTransparency false in
theorem toricProjectiveVertexChart_comp_structureMap (i : MaximalChart) :
    toricProjectiveVertexChart R i ≫ toricProjectiveStructureMap R =
      faceStructureMap R (chartFacets i) := by
  have h : (toricDehomogenizeAway R i).comp (toricVertexAwayConstant R i) =
      algebraMap R (ChartRing R (chartFacets i)) :=
    RingHom.ext (toricDehomogenizeAway_constant R i)
  change (Spec.map (CommRingCat.ofHom (toricDehomogenizeAway R i)) ≫
      Proj.awayι (toricHomogeneousGrading R) (toricHomogeneousMonomial R (Sum.inl i))
        (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)) (by decide)) ≫
      Proj.toSpecZero (toricHomogeneousGrading R) ≫
      Spec.map (CommRingCat.ofHom (toricHomogeneousConstant R)) = _
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom ((toricDehomogenizeAway R i).comp
    (toricVertexAwayConstant R i))) = _
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem toricProjectiveModelIso_comp_structureMap :
    (toricProjectiveModelIso R).hom ≫ toricProjectiveStructureMap R = toricStructureMap R := by
  apply (maximalChartCover R).hom_ext
  intro i
  change maximalChartInclusion R i ≫ (toricProjectiveModelIso R).hom ≫
    toricProjectiveStructureMap R = maximalChartInclusion R i ≫ toricStructureMap R
  rw [← Category.assoc, maximalChartInclusion_toricProjectiveModelIso,
    toricProjectiveVertexChart_comp_structureMap, maximalChartInclusion_comp_structureMap]

end Uniruledness.AppendixA
