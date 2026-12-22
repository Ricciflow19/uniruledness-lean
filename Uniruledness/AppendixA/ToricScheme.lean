import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.CategoryTheory.Category.Preorder
import Uniruledness.AppendixA.AffineCharts

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- The face poset of the eight maximal cones, ordered by ray-set inclusion. -/
abbrev FanFace := {s : Finset (Fin 6) // ∃ i : MaximalChart, s ⊆ chartFacets i}

abbrev maximalFace (i : MaximalChart) : FanFace := ⟨chartFacets i, i, Finset.Subset.rfl⟩

variable (R : Type u) [CommRing R]

/-- The diagram of affine toric charts and their face inclusions. -/
noncomputable def fanDiagram : FanFace ⥤ Scheme.{u} where
  obj s := faceScheme R s.val
  map f := faceMap R (leOfHom f)
  map_id _ := faceMap_id R
  map_comp f g := faceMap_comp R (leOfHom g) (leOfHom f)

instance fanDiagram_open {s t : FanFace} (f : s ⟶ t) : IsOpenImmersion ((fanDiagram R).map f) := by
  obtain ⟨i, ht⟩ := t.property
  exact faceMap_isOpenImmersion R ht (leOfHom f)

private abbrev commonFace (s t : FanFace) : FanFace :=
  ⟨s.val ∩ t.val, by
    obtain ⟨i, hs⟩ := s.property
    exact ⟨i, Finset.inter_subset_left.trans hs⟩⟩

private theorem commonFace_le_left (s t : FanFace) : commonFace s t ≤ s := Finset.inter_subset_left
private theorem commonFace_le_right (s t : FanFace) : commonFace s t ≤ t := Finset.inter_subset_right

instance fanDiagram_locallyDirected : ((fanDiagram R) ⋙ Scheme.forget).IsLocallyDirected where
  cond {s t q} f g x y h := by
    change faceMap R (leOfHom f) x = faceMap R (leOfHom g) y at h
    obtain ⟨i, hq⟩ := q.property
    have hx : faceMap R (leOfHom f) x ∈
        Set.range (faceMap R (leOfHom f) : faceScheme R s.val → faceScheme R q.val) ∩
        Set.range (faceMap R (leOfHom g) : faceScheme R t.val → faceScheme R q.val) :=
      ⟨⟨x, rfl⟩, ⟨y, h.symm⟩⟩
    rw [← faceMap_range_inter R hq (leOfHom f) (leOfHom g)] at hx
    obtain ⟨z, hz⟩ := hx
    refine ⟨commonFace s t, homOfLE (commonFace_le_left s t), homOfLE (commonFace_le_right s t), z, ?_, ?_⟩
    · let _ := faceMap_isOpenImmersion R hq (leOfHom f)
      apply (faceMap R (leOfHom f)).isOpenEmbedding.injective
      exact (faceMap_comp_apply R (leOfHom f) (commonFace_le_left s t) z).trans hz
    · let _ := faceMap_isOpenImmersion R hq (leOfHom g)
      apply (faceMap R (leOfHom g)).isOpenEmbedding.injective
      exact (faceMap_comp_apply R (leOfHom g) (commonFace_le_right s t) z).trans (hz.trans h)

/-- The toric scheme obtained by gluing the affine charts of the Appendix A fan. -/
noncomputable def toricScheme : Scheme.{u} := colimit (fanDiagram R)

/-- An inclusion of one of the eight maximal-cone charts into the toric scheme. -/
noncomputable def maximalChartInclusion (i : MaximalChart) :
    faceScheme R (chartFacets i) ⟶ toricScheme R := colimit.ι (fanDiagram R) (maximalFace i)

theorem maximalChartInclusion_isOpenImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion R i) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (fanDiagram R) (maximalFace i)))

theorem maximalCharts_jointlySurjective (x : toricScheme R) :
    ∃ (i : MaximalChart) (y : faceScheme R (chartFacets i)), maximalChartInclusion R i y = x := by
  obtain ⟨s, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (fanDiagram R) x
  obtain ⟨i, hs⟩ := s.property
  let f : s ⟶ maximalFace i := homOfLE hs
  refine ⟨i, (fanDiagram R).map f y, ?_⟩
  change colimit.ι (fanDiagram R) (maximalFace i) ((fanDiagram R).map f y) = x
  simpa only [← Scheme.Hom.comp_apply, colimit.w] using hy

/-- The open cover of the toric scheme by the maximal cones. -/
noncomputable def maximalChartCover : (toricScheme R).OpenCover where
  I₀ := MaximalChart
  X i := faceScheme R (chartFacets i)
  f := maximalChartInclusion R
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨maximalCharts_jointlySurjective R, maximalChartInclusion_isOpenImmersion R⟩

/-- The structure morphism of an affine chart is induced by its constant coefficients. -/
noncomputable def faceStructureMap (s : Finset (Fin 6)) :
    faceScheme R s ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing R s)))

theorem faceMap_comp_structureMap {s t : Finset (Fin 6)} (h : t ⊆ s) :
    faceMap R h ≫ faceStructureMap R s = faceStructureMap R t := by
  have hR : (restrictChartRing R h).toRingHom.comp (algebraMap R (ChartRing R s)) =
      algebraMap R (ChartRing R t) := RingHom.ext ((restrictChartRing R h).commutes)
  change Spec.map (CommRingCat.ofHom (restrictChartRing R h).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing R s))) = _
  exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.ofHom_comp _ _)).symm.trans
    (congrArg (fun k : R →+* ChartRing R t => Spec.map (CommRingCat.ofHom k)) hR))

private noncomputable def fanStructureCocone : Cocone (fanDiagram R) where
  pt := Spec (CommRingCat.of R)
  ι := ⟨fun s => faceStructureMap R s.val, fun s _ f => by
    change faceMap R (leOfHom f) ≫ faceStructureMap R _ = faceStructureMap R _ ≫ 𝟙 _
    rw [Category.comp_id]
    exact faceMap_comp_structureMap R (leOfHom f)⟩

/-- The structure map to the spectrum of the coefficient ring. -/
noncomputable def toricStructureMap : toricScheme R ⟶ Spec (CommRingCat.of R) :=
  colimit.desc (fanDiagram R) (fanStructureCocone R)

theorem maximalChartInclusion_comp_structureMap (i : MaximalChart) :
    maximalChartInclusion R i ≫ toricStructureMap R = faceStructureMap R (chartFacets i) :=
  colimit.ι_desc (fanStructureCocone R) (maximalFace i)

/-- Two points in maximal charts are identified exactly when they come from the chart
of the common face. -/
theorem maximalChartInclusion_eq_iff {i j : MaximalChart}
    (x : faceScheme R (chartFacets i)) (y : faceScheme R (chartFacets j)) :
    maximalChartInclusion R i x = maximalChartInclusion R j y ↔
      ∃ z : faceScheme R (chartFacets i ∩ chartFacets j),
        faceMap R Finset.inter_subset_left z = x ∧ faceMap R Finset.inter_subset_right z = y := by
  have hiff := Scheme.IsLocallyDirected.ι_eq_ι_iff (fanDiagram R)
    (i := maximalFace i) (j := maximalFace j) (xi := x) (xj := y)
  constructor
  · intro heq
    obtain ⟨s, f, g, z, hf, hg⟩ := hiff.mp heq
    have hs : s.val ⊆ chartFacets i ∩ chartFacets j := fun _ ha =>
      Finset.mem_inter.mpr ⟨leOfHom f ha, leOfHom g ha⟩
    exact ⟨faceMap R hs z, (faceMap_comp_apply R Finset.inter_subset_left hs z).trans hf,
      (faceMap_comp_apply R Finset.inter_subset_right hs z).trans hg⟩
  · rintro ⟨z, hf, hg⟩
    apply hiff.mpr
    exact ⟨commonFace (maximalFace i) (maximalFace j), homOfLE Finset.inter_subset_left,
      homOfLE Finset.inter_subset_right, z, hf, hg⟩

end Uniruledness.AppendixA
