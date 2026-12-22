import Uniruledness.AbelianCover.ExplicitBranchSections
import Uniruledness.AppendixA.BoundaryDivisors

/-!
# The reduced zero scheme of a toric Cartier section
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Uniruledness.AppendixA

universe u

variable (R : Type u) [CommRing R]
variable {d : InvariantDivisor} (σ : ToricSection R d)

noncomputable def toricSectionChartZero (i : MaximalChart) : Set (faceScheme R (chartFacets i)) :=
  PrimeSpectrum.zeroLocus {σ.onChart i}

private theorem toricSectionChartZero_overlap (i j : MaximalChart)
    (x : faceScheme R (chartFacets i ∩ chartFacets j)) :
    faceMap R (Finset.inter_subset_left : chartFacets i ∩ chartFacets j ⊆ _) x ∈
        toricSectionChartZero R σ i ↔
      faceMap R (Finset.inter_subset_right : chartFacets i ∩ chartFacets j ⊆ _) x ∈
        toricSectionChartZero R σ j := by
  let p : PrimeSpectrum (ChartRing R (chartFacets i ∩ chartFacets j)) := x
  change PrimeSpectrum.comap (restrictChartRing R Finset.inter_subset_left).toRingHom p ∈
    PrimeSpectrum.zeroLocus {σ.onChart i} ↔
      PrimeSpectrum.comap (restrictChartRing R Finset.inter_subset_right).toRingHom p ∈
        PrimeSpectrum.zeroLocus {σ.onChart j}
  simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change restrictChartRing R Finset.inter_subset_left (σ.onChart i) ∈ p.asIdeal ↔
    restrictChartRing R Finset.inter_subset_right (σ.onChart j) ∈ p.asIdeal
  rw [← σ.compatible i j]
  let v := divisorTransition R d
    (Finset.inter_subset_left : chartFacets i ∩ chartFacets j ⊆ chartFacets i) Finset.inter_subset_right
  let t := restrictChartRing R
    (Finset.inter_subset_right : chartFacets i ∩ chartFacets j ⊆ chartFacets j) (σ.onChart j)
  change (v : ChartRing R (chartFacets i ∩ chartFacets j)) * t ∈ p.asIdeal ↔ t ∈ p.asIdeal
  constructor
  · intro ht
    have h := p.asIdeal.mul_mem_left (↑v⁻¹ : ChartRing R (chartFacets i ∩ chartFacets j)) ht
    simpa [← mul_assoc] using h
  · exact p.asIdeal.mul_mem_left _

noncomputable def toricSectionZeroSet : Set (toricScheme R) :=
  ⋃ i : MaximalChart, maximalChartInclusion R i '' toricSectionChartZero R σ i

theorem maximalChartInclusion_mem_toricSectionZeroSet_iff (i : MaximalChart)
    (x : faceScheme R (chartFacets i)) :
    maximalChartInclusion R i x ∈ toricSectionZeroSet R σ ↔
      x ∈ toricSectionChartZero R σ i := by
  constructor
  · intro hx
    obtain ⟨j, y, hy, hyx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, hzy, hzx⟩ := (maximalChartInclusion_eq_iff R y x).mp hyx
    have hz := (toricSectionChartZero_overlap R σ j i z).mp (by simpa only [hzy] using hy)
    simpa only [hzx] using hz
  · intro hx
    exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

theorem toricSectionZeroSet_isClosed : IsClosed (toricSectionZeroSet R σ) := by
  have h : (toricSectionZeroSet R σ)ᶜ = ⋃ i : MaximalChart,
      maximalChartInclusion R i '' (toricSectionChartZero R σ i)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, y, rfl⟩ := maximalCharts_jointlySurjective R x
      exact Set.mem_iUnion.mpr
        ⟨i, y, fun hy => hx ((maximalChartInclusion_mem_toricSectionZeroSet_iff R σ i y).mpr hy), rfl⟩
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact fun hz => hy ((maximalChartInclusion_mem_toricSectionZeroSet_iff R σ i y).mp hz)
  apply isOpen_compl_iff.mp
  rw [h]
  apply isOpen_iUnion
  intro i
  let _ := maximalChartInclusion_isOpenImmersion R i
  exact (maximalChartInclusion R i).isOpenEmbedding.isOpenMap _
    (show IsClosed (toricSectionChartZero R σ i) from PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

noncomputable def toricSectionZeroIdeal : (toricScheme R).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨toricSectionZeroSet R σ, toricSectionZeroSet_isClosed R σ⟩

/-- The zero set with its reduced induced scheme structure. -/
noncomputable def toricSectionZeroScheme : Scheme.{u} := (toricSectionZeroIdeal R σ).subscheme

noncomputable def toricSectionZeroInclusion : toricSectionZeroScheme R σ ⟶ toricScheme R :=
  (toricSectionZeroIdeal R σ).subschemeι

set_option backward.isDefEq.respectTransparency false in
theorem toricSectionZero_has_chart (i : MaximalChart) :
    let f := maximalChartInclusion R i
    let g := toricSectionZeroInclusion R σ
    let I := (Ideal.span {σ.onChart i}).radical
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (ChartRing R (chartFacets i) ⧸ I)),
      pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  let f := maximalChartInclusion R i
  let g := toricSectionZeroInclusion R σ
  let I := Ideal.span {σ.onChart i}
  letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion R i
  letI : AlgebraicGeometry.IsReduced (toricSectionZeroScheme R σ) :=
    vanishingSubscheme_isReduced ⟨toricSectionZeroSet R σ, toricSectionZeroSet_isClosed R σ⟩
  have hClosed : IsClosedImmersion g :=
    inferInstanceAs (IsClosedImmersion (toricSectionZeroIdeal R σ).subschemeι)
  have hRange : Set.range (⇑g) = toricSectionZeroSet R σ :=
    Scheme.IdealSheafData.range_subschemeι (toricSectionZeroIdeal R σ)
  apply reducedClosedPullback_specQuotient f g hClosed I.radical I.radical_isRadical
  rw [hRange, PrimeSpectrum.zeroLocus_radical, PrimeSpectrum.zeroLocus_span]
  ext x
  exact maximalChartInclusion_mem_toricSectionZeroSet_iff R σ i x

variable (K : Type u) [Field K] [CharZero K]

/-- The four reduced branch zero schemes used in the explicit cover. -/
noncomputable def hBranchZeroScheme (b : Fin 4) : Scheme.{u} :=
  toricSectionZeroScheme K (hBranchSection K b)

noncomputable def hBranchZeroInclusion (b : Fin 4) : hBranchZeroScheme K b ⟶ toricScheme K :=
  toricSectionZeroInclusion K (hBranchSection K b)

theorem hBranchZero_has_chart (b : Fin 4) (i : MaximalChart) :
    let f := maximalChartInclusion K i
    let g := hBranchZeroInclusion K b
    let I := (Ideal.span {(hBranchSection K b).onChart i}).radical
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (ChartRing K (chartFacets i) ⧸ I)),
      pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
  toricSectionZero_has_chart K (hBranchSection K b) i

end Uniruledness.AbelianCover
