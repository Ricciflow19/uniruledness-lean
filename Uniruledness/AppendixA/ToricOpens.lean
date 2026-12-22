import Mathlib.AlgebraicGeometry.Properties
import Uniruledness.AppendixA.CartierCocycles

/-!
# The overlaps and the dense torus

The common-face affine scheme is the actual scheme-theoretic overlap of
two chart inclusions. The empty-face chart is open and dense in the glued
scheme.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable (R : Type u) [CommRing R]

/-- The inclusion of an arbitrary face chart into the glued scheme. -/
noncomputable def toricFaceInclusion (s : FanFace) : faceScheme R s.val ⟶ toricScheme R :=
  colimit.ι (fanDiagram R) s

theorem toricFaceInclusion_isOpenImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (fanDiagram R) s))

theorem faceMap_comp_maximalChartInclusion (s : FanFace) (i : MaximalChart)
    (h : s.val ⊆ chartFacets i) :
    faceMap R h ≫ maximalChartInclusion R i = toricFaceInclusion R s :=
  colimit.w (fanDiagram R) (homOfLE (show s ≤ maximalFace i from h))

abbrev overlapFace (i j : MaximalChart) : FanFace := ⟨chartOverlap i j, i, Finset.inter_subset_left⟩

theorem commonFace_comp_eq (i j : MaximalChart) :
    faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i) ≫ maximalChartInclusion R i =
      faceMap R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j) ≫ maximalChartInclusion R j :=
  (faceMap_comp_maximalChartInclusion R (overlapFace i j) i Finset.inter_subset_left).trans
    (faceMap_comp_maximalChartInclusion R (overlapFace i j) j Finset.inter_subset_right).symm

noncomputable def commonFaceToPullback (i j : MaximalChart) :
    faceScheme R (chartOverlap i j) ⟶ pullback (maximalChartInclusion R i) (maximalChartInclusion R j) :=
  pullback.lift (faceMap R Finset.inter_subset_left) (faceMap R Finset.inter_subset_right) (commonFace_comp_eq R i j)

@[reassoc, simp] theorem commonFaceToPullback_fst (i j : MaximalChart) :
    commonFaceToPullback R i j ≫ pullback.fst (maximalChartInclusion R i) (maximalChartInclusion R j) =
      faceMap R Finset.inter_subset_left := pullback.lift_fst _ _ _

@[reassoc, simp] theorem commonFaceToPullback_snd (i j : MaximalChart) :
    commonFaceToPullback R i j ≫ pullback.snd (maximalChartInclusion R i) (maximalChartInclusion R j) =
      faceMap R Finset.inter_subset_right := pullback.lift_snd _ _ _

theorem commonFaceToPullback_isIso (i j : MaximalChart) : IsIso (commonFaceToPullback R i j) := by
  let f := maximalChartInclusion R i
  let g := maximalChartInclusion R j
  let p := commonFaceToPullback R i j
  let _ : IsOpenImmersion g := maximalChartInclusion_isOpenImmersion R j
  let _ : IsOpenImmersion (p ≫ pullback.fst f g) := by
    rw [commonFaceToPullback_fst]
    exact faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) Finset.inter_subset_left
  let _ : IsOpenImmersion p := IsOpenImmersion.of_comp p (pullback.fst f g)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top p
  apply TopologicalSpace.Opens.ext
  change Set.range p = Set.univ
  apply Set.eq_univ_of_forall
  intro x
  have hx := congrArg (fun h : pullback f g ⟶ toricScheme R => h x) (pullback.condition (f := f) (g := g))
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hx
  obtain ⟨z, hz, _⟩ := (maximalChartInclusion_eq_iff R (pullback.fst f g x) (pullback.snd f g x)).mp hx
  refine ⟨z, (pullback.fst f g).isOpenEmbedding.injective ?_⟩
  change (p ≫ pullback.fst f g) z = _
  rw [commonFaceToPullback_fst]
  exact hz

/-- The affine chart for the intersection of two maximal charts. -/
noncomputable def commonFacePullbackIso (i j : MaximalChart) :
    faceScheme R (chartOverlap i j) ≅ pullback (maximalChartInclusion R i) (maximalChartInclusion R j) :=
  let _ := commonFaceToPullback_isIso R i j
  asIso (commonFaceToPullback R i j)

abbrev emptyFanFace : FanFace := ⟨∅, 0, Finset.empty_subset _⟩

/-- The open torus coming from the empty face. -/
noncomputable def torusInclusion : faceScheme R ∅ ⟶ toricScheme R :=
  toricFaceInclusion R emptyFanFace

theorem torusInclusion_isOpenImmersion : IsOpenImmersion (torusInclusion R) :=
  toricFaceInclusion_isOpenImmersion R emptyFanFace

theorem faceMap_empty_comp (i : MaximalChart) :
    faceMap R (Finset.empty_subset (chartFacets i)) ≫ maximalChartInclusion R i = torusInclusion R :=
  faceMap_comp_maximalChartInclusion R emptyFanFace i (Finset.empty_subset _)

theorem torusInclusion_range_preimage_chart (i : MaximalChart) :
    maximalChartInclusion R i ⁻¹' Set.range (torusInclusion R) =
      Set.range (faceMap R (Finset.empty_subset (chartFacets i))) := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    let _ := maximalChartInclusion_isOpenImmersion R i
    refine ⟨y, (maximalChartInclusion R i).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, faceMap_empty_comp]
    exact hy
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [← Scheme.Hom.comp_apply, faceMap_empty_comp]⟩

theorem faceMap_denseRange {s t : Finset (Fin 6)} (h : t ⊆ s) :
    DenseRange (faceMap R h : faceScheme R t → faceScheme R s) := by
  change DenseRange (PrimeSpectrum.comap (restrictChartRing R h).toRingHom)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  have hker : RingHom.ker (restrictChartRing R h).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (restrictChartRing_injective R h)
  rw [hker]
  exact bot_le

theorem torusInclusion_denseRange : DenseRange (torusInclusion R) := by
  intro x
  obtain ⟨i, y, rfl⟩ := maximalCharts_jointlySurjective R x
  let f : faceScheme R (chartFacets i) → toricScheme R := maximalChartInclusion R i
  let A := Set.range (faceMap R (Finset.empty_subset (chartFacets i)))
  have hy : y ∈ closure A := faceMap_denseRange R (Finset.empty_subset (chartFacets i)) y
  have hi : f '' A ⊆ Set.range (torusInclusion R) := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨z, ?_⟩
    change torusInclusion R z = (faceMap R _ ≫ maximalChartInclusion R i) z
    rw [faceMap_empty_comp]
  exact closure_mono hi (image_closure_subset_closure_image (maximalChartInclusion R i).continuous ⟨y, hy, rfl⟩)

theorem faceScheme_isIntegral [IsDomain R] (s : Finset (Fin 6)) : IsIntegral (faceScheme R s) := by
  change IsIntegral (Spec (CommRingCat.of (ChartRing R s)))
  infer_instance

theorem toricScheme_isIrreducible [IsDomain R] : IrreducibleSpace (toricScheme R) := by
  let _ := faceScheme_isIntegral R ∅
  have h := (IrreducibleSpace.isIrreducible_univ (faceScheme R ∅)).image
    (torusInclusion R) (torusInclusion R).continuous.continuousOn
  rw [Set.image_univ] at h
  apply (irreducibleSpace_def (toricScheme R)).mpr
  change IsIrreducible (Set.univ : Set (toricScheme R))
  rw [← denseRange_iff_closure_range.mp (torusInclusion_denseRange R)]
  exact h.closure

theorem toricScheme_isReduced [IsDomain R] : AlgebraicGeometry.IsReduced (toricScheme R) := by
  let _ (i : (maximalChartCover R).I₀) : IsIntegral ((maximalChartCover R).X i) :=
    faceScheme_isIntegral R (chartFacets i)
  exact AlgebraicGeometry.IsReduced.of_openCover (toricScheme R) (maximalChartCover R)

theorem toricScheme_isIntegral [IsDomain R] : IsIntegral (toricScheme R) :=
  (isIntegral_iff_irreducibleSpace_and_isReduced (toricScheme R)).mpr
    ⟨toricScheme_isIrreducible R, toricScheme_isReduced R⟩

end Uniruledness.AppendixA
