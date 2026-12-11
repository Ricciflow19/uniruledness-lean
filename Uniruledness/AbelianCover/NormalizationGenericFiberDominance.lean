import Uniruledness.AbelianCover.GenericBranchScrollFiberCoordinates
import Uniruledness.AbelianCover.BranchAlgebraLocalization
import Uniruledness.AbelianCover.BranchAlgebraGround
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts

/-!
# The generic scroll fiber chart maps dominantly to the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance genericFiberBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance genericFiberMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

private abbrev R := ChartRing K (chartFacets 0)
private abbrev F := RatFunc K

variable (E : Type u) [Field E] [CharZero E] [Algebra (F K) E]
  [Algebra K E] [IsScalarTower K (F K) E]

private abbrev P := MvPolynomial (Fin 2) E
private abbrev a := branchScrollForward (branchScrollParameterOver K E)
private abbrev D := BranchScrollFiberBaseOpen (a K E)

private def genericFiberMap : R K →+* P E :=
  (branchScrollGenericFiberMapOver K E).comp (maximalChartRingEquiv K 0).toRingHom

private theorem genericFiberMap_sections :
    genericFiberMap K E ∘ hBranchChartSections K 0 = branchScrollFiberPolynomial (a K E) :=
  funext fun i => hBranchSection_zero_genericFiberMapOver K E i

private theorem fourthBranchPolynomial_ne_zero :
    branchScrollFiberPolynomial (a K E) 3 ≠ 0 := by
  have h (z : E) : MvPolynomial.eval ![0, z] (branchScrollFiberPolynomial (a K E) 3) =
      z + (a K E 3).1 := by
    simp [branchScrollFiberPolynomial, branchScrollValue, branchScrollMapCoefficients]
  intro hz
  have h₀ : (a K E 3).1 = 0 := by simpa [hz] using (h 0).symm
  have h₁ : (1 : E) = 0 := by simpa [hz, h₀] using (h 1).symm
  exact one_ne_zero h₁

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first affine character algebra injects into its generic scroll
fiber presentation after inverting the fourth branch equation. -/
theorem hBranchNormalization_genericFiberChart_algHom :
    ∃ g : BranchAlgebra (hBranchChartSections K 0) →ₐ[K] BranchScrollFiberCubicChart (a K E),
      Function.Injective g := by
  let f := (algebraMap (P E) (D K E)).comp (genericFiberMap K E)
  have hf : Function.Injective f :=
    (IsLocalization.injective (D K E) (powers_le_nonZeroDivisors_of_noZeroDivisors
      (fourthBranchPolynomial_ne_zero K E))).comp
      ((branchScrollGenericFiberMapOver_injective K E).comp (maximalChartRingEquiv K 0).injective)
  have hs : f ∘ hBranchChartSections K 0 = branchScrollLocalizedSection (a K E) := by
    funext i
    change algebraMap (P E) (D K E) (genericFiberMap K E (hBranchChartSections K 0 i)) = _
    exact congrArg (algebraMap (P E) (D K E)) (congrFun (genericFiberMap_sections K E) i)
  let S : (D K E)ˣ :=
    (IsLocalization.Away.algebraMap_isUnit (S := D K E) (branchScrollFiberPolynomial (a K E) 3)).unit
  have hS : branchScrollLocalizedSection (a K E) 3 = ↑S := (IsUnit.unit_spec _).symm
  let φ := (branchCubicQuotientEquiv (branchScrollLocalizedSection (a K E)) S hS).symm
  have hF (x : K) : f (algebraMap K (R K) x) = algebraMap K (D K E) x := by
    change algebraMap (P E) (D K E) (branchScrollGenericFiberMapOver K E
      (maximalChartRingEquiv K 0 (algebraMap K (R K) x))) = _
    rw [AlgEquiv.commutes, branchScrollGenericFiberMapOver_algebraMap,
      ← IsScalarTower.algebraMap_apply K (P E) (D K E)]
  have h : ∃ e : BranchAlgebra (hBranchChartSections K 0) →+* BranchAlgebra (f ∘ hBranchChartSections K 0),
      Function.Injective e ∧
        ∀ x : K, e (algebraMap K _ x) = algebraMap K _ x := by
    refine ⟨branchAlgebraMap f (hBranchChartSections K 0),
      branchAlgebraMap_injective f (hBranchChartSections K 0) hf, fun x => ?_⟩
    rw [IsScalarTower.algebraMap_apply K (R K), branchAlgebraMap_algebraMap, hF,
      ← IsScalarTower.algebraMap_apply K (D K E)]
  rw [hs] at h
  obtain ⟨e, he, hE⟩ := h
  refine ⟨{ __ := φ.toRingHom.comp e, commutes' := fun x => ?_ }, φ.injective.comp he⟩
  change φ (e (algebraMap K _ x)) = _
  rw [hE, IsScalarTower.algebraMap_apply K (D K E), φ.commutes,
    ← IsScalarTower.algebraMap_apply K (D K E)]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized generic fiber chart is dominant in the actual
normalization through the first maximal affine chart. -/
theorem hBranchNormalization_genericFiberChart_isDominant {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    ∃ j : Spec (CommRingCat.of (BranchScrollFiberCubicChart (a K E))) ⟶ toricKummerCover K (hBranchRatio K),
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
    change Dense (Set.range V.ι)
    rw [Scheme.Opens.range_ι]
    obtain ⟨y⟩ : Nonempty V := inferInstance
    exact V.isOpen.dense ⟨y.val, y.property⟩
  obtain ⟨e, _⟩ := hBranchNormalization_has_characterChart K 0 hζ
  obtain ⟨g, hg⟩ := hBranchNormalization_genericFiberChart_algHom K E
  let f := Spec.map (CommRingCat.ofHom g.toRingHom)
  letI : IsDominant f := by
    constructor
    change DenseRange (PrimeSpectrum.comap g.toRingHom)
    have hg' : Function.Injective g.toRingHom := hg
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp hg']
    exact bot_le
  exact ⟨f ≫ e.inv ≫ V.ι, inferInstance⟩

end

end Uniruledness.AbelianCover
