import Mathlib.Analysis.Complex.Basic
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Uniruledness.AppendixA.ProjectiveCoordinateChart
import Uniruledness.AppendixA.ToricProjectiveEmbedding

/-!
# Polynomial charts for the embedded toric scheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

local instance toricAffineChartOpenImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i

private abbrev A := MvPolynomial (Fin 3) ℂ
private abbrev I := ToricHomogeneousIndex
private abbrev J (i : MaximalChart) := {j : I // j ≠ Sum.inl i}
private abbrev p := toricProjectiveEmbedding ℂ
private abbrev v (i : MaximalChart) := projectiveCoordinateInclusion ℂ (Sum.inl i : I)

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the standard projective vertex chart is the
corresponding maximal affine chart of the toric scheme. -/
theorem toricProjectiveEmbedding_preimage_vertex (i : MaximalChart) :
    p ⁻¹ᵁ (v i).opensRange = (maximalChartInclusion ℂ i).opensRange := by
  have hX : toricPolynomialQuotient ℂ (MvPolynomial.X (Sum.inl i : I)) =
      toricHomogeneousMonomial ℂ (Sum.inl i) := by
    change MvPolynomial.aeval (toricHomogeneousMonomial ℂ) (MvPolynomial.X (Sum.inl i)) = _
    exact MvPolynomial.aeval_X _ _
  rw [projectiveCoordinateInclusion_opensRange]
  show toricProjectiveEmbedding ℂ ⁻¹ᵁ Proj.basicOpen (toricPolynomialGrading ℂ)
      (MvPolynomial.X (Sum.inl i : I)) = _
  rw [toricProjectiveEmbedding, Scheme.Hom.comp_preimage, Proj.map_preimage_basicOpen, hX,
    ← toricProjectiveVertexChart_opensRange]
  apply TopologicalSpace.Opens.ext
  let e := (toricProjectiveModelIso ℂ).hom
  change e ⁻¹' Set.range (toricProjectiveVertexChart ℂ i) = Set.range (maximalChartInclusion ℂ i)
  have hRange : Set.range (toricProjectiveVertexChart ℂ i) =
      Set.range (maximalChartInclusion ℂ i ≫ e) :=
    congrArg (fun f : faceScheme ℂ (chartFacets i) ⟶ toricProjectiveModel ℂ => Set.range f)
      (maximalChartInclusion_toricProjectiveModelIso ℂ i).symm
  rw [hRange]
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, e.isOpenEmbedding.injective hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The polynomial affine chart is a closed subscheme of the
corresponding affine chart of the ambient projective space. -/
theorem toricProjectiveEmbedding_has_affinePolynomialChart (i : MaximalChart) :
    ∃ f : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (MvPolynomial (J i) ℂ)),
      IsClosedImmersion f ∧ f ≫ v i = hBranchPolynomialChart ℂ i ≫ p ∧
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (J i) ℂ))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
  letI : IsClosedImmersion p := toricProjectiveEmbedding_isClosedImmersion ℂ
  let j := hBranchPolynomialChart ℂ i
  let l := pullback.fst p (v i)
  have hr : j.opensRange = (maximalChartInclusion ℂ i).opensRange := by
    unfold j hBranchPolynomialChart
    let e := (maximalChartRingEquiv ℂ i).toRingEquiv.toCommRingCatIso
    change ((Scheme.Spec.mapIso e.op).hom ≫ maximalChartInclusion ℂ i).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
  have hRange : Set.range j = Set.range l := by
    rw [IsOpenImmersion.range_pullbackFst]
    change (j.opensRange : Set (toricScheme ℂ)) = (p ⁻¹ᵁ (v i).opensRange : Set (toricScheme ℂ))
    rw [hr, toricProjectiveEmbedding_preimage_vertex]
  let e := IsOpenImmersion.isoOfRangeEq j l hRange
  let f := e.hom ≫ pullback.snd p (v i)
  have hl : e.hom ≫ l = j := IsOpenImmersion.isoOfRangeEq_hom_fac j l hRange
  have hComp : f ≫ v i = j ≫ p := by
    change (e.hom ≫ pullback.snd p (v i)) ≫ v i = j ≫ p
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, show pullback.fst p (v i) = l from rfl, hl]
  refine ⟨f, inferInstance, hComp, ?_⟩
  have h := congrArg (fun a => a ≫ polynomialProjectiveStructureMap I ℂ) hComp
  rw [Category.assoc, Category.assoc, projectiveCoordinateInclusion_comp_structureMap] at h
  change f ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (J i) ℂ)) =
    j ≫ (toricProjectiveEmbedding ℂ ≫ toricAmbientProjectiveStructureMap ℂ) at h
  rw [toricProjectiveEmbedding_comp_structureMap, hBranchPolynomialChart_comp] at h
  exact h

end

end Uniruledness.AbelianCover
