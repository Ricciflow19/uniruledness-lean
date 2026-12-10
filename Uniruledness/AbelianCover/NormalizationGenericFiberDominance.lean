import Uniruledness.AbelianCover.GenericBranchScrollFiberCoordinates
import Uniruledness.AbelianCover.BranchAlgebraLocalization
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts

/-!
# The generic scroll fiber chart maps dominantly to the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance genericFiberBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance genericFiberMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

private abbrev R := ChartRing K (chartFacets 0)
private abbrev F := RatFunc K
private abbrev P := MvPolynomial (Fin 2) (F K)
private abbrev a := branchScrollForward (algebraMap (Polynomial K) (F K) Polynomial.X)
private abbrev D := BranchScrollFiberBaseOpen (a K)

private def genericFiberMap : R K →+* P K :=
  (branchScrollGenericFiberMap K).comp (maximalChartRingEquiv K 0).toRingHom

private theorem genericFiberMap_sections :
    genericFiberMap K ∘ hBranchChartSections K 0 = branchScrollFiberPolynomial (a K) :=
  funext fun i => hBranchSection_zero_genericFiberMap K i

private theorem fourthBranchPolynomial_ne_zero :
    branchScrollFiberPolynomial (a K) 3 ≠ 0 := by
  have h (z : F K) : MvPolynomial.eval ![0, z] (branchScrollFiberPolynomial (a K) 3) =
      z + (a K 3).1 := by
    simp [branchScrollFiberPolynomial, branchScrollValue, branchScrollMapCoefficients]
  intro hz
  have h₀ : (a K 3).1 = 0 := by simpa [hz] using (h 0).symm
  have h₁ : (1 : F K) = 0 := by simpa [hz, h₀] using (h 1).symm
  exact one_ne_zero h₁

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first affine character algebra injects into its generic scroll
fiber presentation after inverting the fourth branch equation. -/
theorem hBranchNormalization_genericFiberChart_ringHom :
    ∃ g : BranchAlgebra (hBranchChartSections K 0) →+* BranchScrollFiberCubicChart (a K),
      Function.Injective g := by
  let f := (algebraMap (P K) (D K)).comp (genericFiberMap K)
  have hf : Function.Injective f :=
    (IsLocalization.injective (D K) (powers_le_nonZeroDivisors_of_noZeroDivisors (fourthBranchPolynomial_ne_zero K))).comp
      ((branchScrollGenericFiberMap_injective K).comp (maximalChartRingEquiv K 0).injective)
  have hs : f ∘ hBranchChartSections K 0 = branchScrollLocalizedSection (a K) := by
    funext i
    change algebraMap (P K) (D K) (genericFiberMap K (hBranchChartSections K 0 i)) = _
    exact congrArg (algebraMap (P K) (D K)) (congrFun (genericFiberMap_sections K) i)
  let S := (IsLocalization.Away.algebraMap_isUnit (branchScrollFiberPolynomial (a K) 3)).unit
  have hS : branchScrollLocalizedSection (a K) 3 = ↑S := (IsUnit.unit_spec _).symm
  let E := (branchCubicQuotientEquiv (branchScrollLocalizedSection (a K)) S hS).symm
  have h : ∃ e : BranchAlgebra (hBranchChartSections K 0) →+* BranchAlgebra (f ∘ hBranchChartSections K 0),
      Function.Injective e :=
    ⟨branchAlgebraMap f (hBranchChartSections K 0), branchAlgebraMap_injective f (hBranchChartSections K 0) hf⟩
  rw [hs] at h
  obtain ⟨e, he⟩ := h
  exact ⟨E.toRingHom.comp e, E.injective.comp he⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized generic fiber chart is dominant in the actual
normalization through the first maximal affine chart. -/
theorem hBranchNormalization_genericFiberChart_isDominant {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    ∃ j : Spec (CommRingCat.of (BranchScrollFiberCubicChart (a K))) ⟶ toricKummerCover K (hBranchRatio K),
      IsDominant j := by
  let X := toricScheme K
  let L := KummerField (hBranchRatio K)
  let Z := toricKummerCover K (hBranchRatio K)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let q := maximalChartInclusion K 0
  let U := q ''ᵁ ⊤
  let V := p ⁻¹ᵁ U
  letI : Nonempty U := by
    letI : IsIntegral (faceScheme K (chartFacets 0)) := faceScheme_isIntegral K _
    obtain ⟨x⟩ : Nonempty (faceScheme K (chartFacets 0)) := inferInstance
    exact ⟨⟨q x, ⟨x, trivial, rfl⟩⟩⟩
  letI : Nonempty V := fieldNormalization_preimage_nonempty X L U
  letI : IsDominant V.ι := by
    constructor
    rw [Scheme.Opens.range_ι]
    obtain ⟨y⟩ : Nonempty V := inferInstance
    exact V.isOpen.dense ⟨y.val, y.property⟩
  obtain ⟨e, _⟩ := hBranchNormalization_has_characterChart K 0 hζ
  obtain ⟨g, hg⟩ := hBranchNormalization_genericFiberChart_ringHom K
  let f := Spec.map (CommRingCat.ofHom g)
  letI : IsDominant f := by
    constructor
    change DenseRange (PrimeSpectrum.comap g)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hg]
    exact bot_le
  exact ⟨f ≫ e.inv ≫ V.ι, inferInstance⟩

end

end Uniruledness.AbelianCover
