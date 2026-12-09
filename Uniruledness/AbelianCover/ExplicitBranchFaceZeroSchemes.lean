import Mathlib.RingTheory.Localization.Ideal
import Uniruledness.AbelianCover.ExplicitBranchReducedCharts

/-!
# Principal quotient charts of the branch divisors on every toric face
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance branchFaceBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option backward.isDefEq.respectTransparency false in
/-- Localizing the squarefree branch equation gives the radical principal
ideal of the branch on every affine face. -/
theorem hBranchFaceIdeal_isRadical (b : Fin 4) (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) :
    (Ideal.span {restrictChartRing K hi ((hBranchSection K b).onChart i)}).IsRadical := by
  let A := ChartRing K (chartFacets i)
  let B := ChartRing K s.val
  let p := restrictChartRing K hi
  let I : Ideal A := Ideal.span {(hBranchSection K b).onChart i}
  let J : Ideal B := Ideal.span {p ((hBranchSection K b).onChart i)}
  let f := faceMonomial K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) s.val
  letI : Algebra A B := p.toRingHom.toAlgebra
  letI : IsLocalization.Away f B := faceIsLocalization K Finset.Subset.rfl hi
  have hMap : I.map p.toRingHom = J := by
    simp only [I, J, Ideal.map_span, Set.image_singleton]
    rfl
  have hRad := IsLocalization.map_radical (Submonoid.powers f) B I
  change I.radical.map p.toRingHom = (I.map p.toRingHom).radical at hRad
  rw [(hBranchChartIdeal_isRadical K i b).radical, hMap] at hRad
  exact hRad.ge

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back any of the four actual reduced branch schemes to a common
toric face gives the spectrum of the quotient by the restricted equation. -/
theorem hBranchZero_has_principalFaceChart (b : Fin 4) (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) :
    let f := toricFaceInclusion K s
    let g := hBranchZeroInclusion K b
    let I := Ideal.span {restrictChartRing K hi ((hBranchSection K b).onChart i)}
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (ChartRing K s.val ⧸ I)),
      pullback.fst f g = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  let σ := hBranchSection K b
  let f := toricFaceInclusion K s
  let g := hBranchZeroInclusion K b
  let I := Ideal.span {restrictChartRing K hi (σ.onChart i)}
  letI : IsOpenImmersion f := toricFaceInclusion_isOpenImmersion K s
  letI : AlgebraicGeometry.IsReduced (hBranchZeroScheme K b) :=
    vanishingSubscheme_isReduced ⟨toricSectionZeroSet K σ, toricSectionZeroSet_isClosed K σ⟩
  have hClosed : IsClosedImmersion g :=
    inferInstanceAs (IsClosedImmersion (toricSectionZeroIdeal K σ).subschemeι)
  have hRange : Set.range (⇑g) = toricSectionZeroSet K σ :=
    Scheme.IdealSheafData.range_subschemeι (toricSectionZeroIdeal K σ)
  apply reducedClosedPullback_specQuotient f g hClosed I (hBranchFaceIdeal_isRadical K b i s hi)
  rw [hRange, PrimeSpectrum.zeroLocus_span]
  ext x
  change f x ∈ toricSectionZeroSet K σ ↔ x ∈ PrimeSpectrum.zeroLocus {restrictChartRing K hi (σ.onChart i)}
  rw [show f = faceMap K hi ≫ maximalChartInclusion K i from
    (faceMap_comp_maximalChartInclusion K s i hi).symm, Scheme.Hom.comp_apply,
    maximalChartInclusion_mem_toricSectionZeroSet_iff]
  let y : PrimeSpectrum (ChartRing K s.val) := x
  change PrimeSpectrum.comap (restrictChartRing K hi).toRingHom y ∈ PrimeSpectrum.zeroLocus {σ.onChart i} ↔
    y ∈ PrimeSpectrum.zeroLocus {restrictChartRing K hi (σ.onChart i)}
  simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] <;> rfl

end Uniruledness.AbelianCover
