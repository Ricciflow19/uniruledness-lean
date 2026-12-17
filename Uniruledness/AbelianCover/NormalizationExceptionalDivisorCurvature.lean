import Uniruledness.AbelianCover.ExceptionalSheetAffineFrames
import Uniruledness.AbelianCover.NormalizationAnalyticAffineRefinement
import Uniruledness.AbelianCover.NormalizationAnalyticPartition
import Uniruledness.AbelianCover.NormalizationDisjointDivisorCurvature
import Uniruledness.AbelianCover.NormalizationDeRhamAtlasRefinement
import Uniruledness.AbelianCover.SeparatedAffineCoverIntersections
import Uniruledness.AppendixA.ToricSeparated

/-!
# The twenty-seven exceptional divisor lines in the real de Rham atlas
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

local instance exceptionalCurvatureBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance exceptionalCurvatureBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev f := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev G := ULift CoverCharacter

/-- A common finite analytic refinement of affine frames for the
exceptional divisors, with a smooth partition of unity. -/
structure NormalizationExceptionalDivisorAtlas where
  sheet : G → (rayBoundary ℂ 0 ⟶ Z)
  closed : ∀ a, IsClosedImmersion (sheet a)
  overBoundary : ∀ a, sheet a ≫ f = rayBoundaryInclusion ℂ 0
  productIdeal : (∏ a, (sheet a).ker) = (rayBoundaryIdeal ℂ 0).comap f
  disjointSupport : Pairwise (fun a b => Disjoint ((sheet a).ker.support : Set Z) ((sheet b).ker.support : Set Z))
  indices : Finset M
  analyticChart : indices → NormalizationComplexAnalyticChart
  algebraicOpen : indices → Z.Opens
  affineIntersection : ∀ S : Finset indices, S.Nonempty → IsAffineOpen (S.inf algebraicOpen)
  cover : ∀ q : M, ∃ i, q ∈ (analyticChart i).chart.source
  subordinate : ∀ i q, q ∈ (analyticChart i).chart.source → normalizationComplexPointSupport q ∈ algebraicOpen i
  frame : ∀ a i, SchemeLineFrame (closedSubschemeIdealModule (sheet a).ker) (algebraicOpen i)
  weight : indices → M → ℝ
  weight_nonneg : ∀ i q, 0 ≤ weight i q
  weight_sum : ∀ q, ∑ i, weight i q = 1
  weight_support : ∀ i, tsupport (weight i) ⊆ (analyticChart i).chart.source
  weight_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => weight j ((analyticChart i).chart.symm x)) (analyticChart i).chart.target

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- All exceptional divisors admit compatible algebraic frames and
analytic charts on a single finite partition. -/
theorem normalizationExceptionalDivisorAtlas_exists_toricRefinement :
    ∃ R : NormalizationExceptionalDivisorAtlas, ∃ ρ : R.indices → MaximalChart,
      ∀ i, R.algebraicOpen i ≤ f ⁻¹ᵁ toricCechChartOpen ℂ (ρ i) := by
  classical
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨s, hs, hBase, hDisjoint, hProduct, hFrame⟩ :=
    hBranchNormalization_exceptionalSheetIdeal_hasLocalFrames_withProduct ℂ
      hζ hBranchComplexCubeRoot_primitive
  let L (a : G) := closedSubschemeIdealModule (s a).ker
  obtain ⟨n, U, ρ, hU, hAff, hRef, hTriv⟩ := hBranchNormalization_finiteAffineRefinement_trivializes ℂ L hFrame
  obtain ⟨S, A, k, hCover, hSub⟩ := normalizationComplexPoint_finiteAnalyticRefinement U hU
  obtain ⟨w, hPos, hSum, hSupp, hSmooth⟩ := normalizationComplexAnalyticChart_exists_smoothPartition A hCover
  letI : IsFinite f := toricKummerCoverMap_isFinite ℂ (hBranchRatio ℂ)
  letI : IsSeparated (toricStructureMap ℂ) := toricStructureMap_separated ℂ
  letI : IsSeparated (f ≫ toricStructureMap ℂ) := inferInstance
  let W (i : S) := U (k i)
  have hW := isAffineOpen_finsetInf_of_separated (f ≫ toricStructureMap ℂ) W (fun i => hAff (k i))
  let E (a : G) (i : S) : SchemeLineFrame (L a) (W i) :=
    schemeLineFrameOfTrivialization (L a) (W i) (Classical.choice (hTriv a (k i)))
  let R : NormalizationExceptionalDivisorAtlas :=
    ⟨s, hs, hBase, hProduct, hDisjoint, S, A, W, hW, hCover, hSub, E, w, hPos, hSum, hSupp, hSmooth⟩
  exact ⟨R, (fun i => ρ (k i)), fun i => hRef (k i)⟩

/-- The common finite atlas with frames for all exceptional sheets exists. -/
theorem normalizationExceptionalDivisorAtlas_nonempty : Nonempty NormalizationExceptionalDivisorAtlas := by
  obtain ⟨R, _, _⟩ := normalizationExceptionalDivisorAtlas_exists_toricRefinement
  exact ⟨R⟩

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

local instance : DecidableEq R.indices := Classical.decEq _

private abbrev c (i : R.indices) := (R.analyticChart i).chart
private abbrev B (i j : R.indices) (x : V) := fderiv ℂ ((c R i).symm.trans (c R j)) x

private theorem transition_analyticAt (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

/-- The real curvature class attached to each actual exceptional divisor. -/
def curvatureClass (a : G) : AtlasDeRhamTwo (c R) (B R) :=
  normalizationAnalyticIdealDivisorCurvatureClass R.algebraicOpen R.affineIntersection R.analyticChart
    R.subordinate R.weight R.weight_nonneg R.weight_sum R.weight_support R.weight_smooth
    (R.sheet a).ker (R.frame a)

/-- The exceptional divisor class expressed in the ordinary normalization atlas. -/
def curvatureClassOrdinary (a : G) :=
  (normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover).symm (R.curvatureClass a)

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- All mixed terms between different exceptional divisors vanish in
the integrated pairing with any real closed two-form. -/
theorem mixedPairing_eq_zero (basis : Module.Basis (Fin 6) ℝ V) {μ : Measure V} [IsAddHaarMeasure μ]
    (C : closedChartTwoForms (c R) (B R)) {a b : G} (hab : a ≠ b) :
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) basis (c R) (B R) R.weight R.weight_sum R.weight_support
      (fun i j => (R.weight_smooth i j).of_le (by simp))
      (fun i j x hx => (R.transition_analyticAt i j x hx).contDiffAt)
      (fun i j x hx => (R.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
      (Submodule.Quotient.mk C) (R.curvatureClass a) (R.curvatureClass b) = 0 := by
  let vertex : V → toricComplexPoints := (toricComplexPoints_has_vertex_chart (0 : MaximalChart)).choose
  let q : M := (normalizationComplexProjection_surjective (vertex 0)).choose
  letI : Nonempty M := ⟨q⟩
  exact normalizationAnalyticIdealDivisorCurvaturePairing_disjoint (μ := μ) R.algebraicOpen R.affineIntersection
    R.analyticChart R.subordinate R.weight R.weight_nonneg R.weight_sum R.weight_support R.weight_smooth
    basis R.cover (R.sheet a).ker (R.sheet b).ker (R.disjointSupport hab) (R.frame a) (R.frame b) C

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The square pairing of a background class and a combination of the
exceptional classes has no cross terms between distinct exceptional divisors. -/
theorem curvatureSquareExpansion (basis : Module.Basis (Fin 6) ℝ V) {μ : Measure V} [IsAddHaarMeasure μ]
    (C : closedChartTwoForms (c R) (B R)) (β : AtlasDeRhamTwo (c R) (B R)) (u : G → ℝ) :
    let Q := atlasDeRhamTwoCurvatureSquarePairing (μ := μ) basis (c R) (B R) R.weight R.weight_sum
      R.weight_support (fun i j => (R.weight_smooth i j).of_le (by simp))
      (fun i j x hx => (R.transition_analyticAt i j x hx).contDiffAt)
      (fun i j x hx => (R.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
      (Submodule.Quotient.mk C)
    let T := atlasDeRhamTwoMixedCurvaturePairing (μ := μ) basis (c R) (B R) R.weight R.weight_sum
      R.weight_support (fun i j => (R.weight_smooth i j).of_le (by simp))
      (fun i j x hx => (R.transition_analyticAt i j x hx).contDiffAt)
      (fun i j x hx => (R.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
      (Submodule.Quotient.mk C)
    Q (β + ∑ a, u a • R.curvatureClass a) =
      Q β + 2 * (∑ a, u a * T (R.curvatureClass a) β) + ∑ a, u a ^ 2 * Q (R.curvatureClass a) :=
  atlasDeRhamTwoCurvatureSquarePairing_add_weighted_disjoint (μ := μ) basis (c R) (B R) R.weight R.weight_sum
    R.weight_support (fun i j => (R.weight_smooth i j).of_le (by simp))
    (fun i j x hx => (R.transition_analyticAt i j x hx).contDiffAt)
    (fun i j x hx => (R.transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (Submodule.Quotient.mk C) β R.curvatureClass u (fun _ _ hab => R.mixedPairing_eq_zero (μ := μ) basis C hab)

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
