import Uniruledness.AbelianCover.AtlasMixedCurvaturePairingChartChange
import Uniruledness.AbelianCover.NormalizationCanonicalCoordinatePositivity
import Uniruledness.AbelianCover.NormalizationScalarToricCurvaturePairing

/-!
# The sign of the scalar integral for a represented Kähler class
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Matrix MeasureTheory Set Uniruledness.AppendixA
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise

noncomputable section

local instance scalarCoordinateBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance scalarCoordinateBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ
local instance scalarCoordinateNormalizationCharted : ChartedSpace (Fin 3 → ℂ) normalizationComplexPoints :=
  normalizationComplexAnalyticChartedSpace

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev G := ULift CoverCharacter
private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c
private abbrev d (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev D (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (d R)
private abbrev Rm (R : NormalizationExceptionalDivisorAtlas) :=
  normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover

namespace NormalizationExceptionalDivisorAtlas

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The square pairing computed in the ordinary atlas agrees with
the mixed pairing on a square computed in the adapted atlas. -/
theorem normalizationCurvaturePairingLinearLeft_eq_adapted (R : NormalizationExceptionalDivisorAtlas)
    (b : Module.Basis (Fin 6) ℝ V) (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c (i : Z)).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c (i : Z)).symm x)) (c (i : Z)).target)
    (η C : AtlasDeRhamTwo c A) :
    normalizationCurvaturePairingLinearLeft (μ := volume) b t w hwOne hwSupp hwSmooth η C =
      R.adaptedMixedCurvaturePairing b (Rm R C) (Rm R η) (Rm R η) := by
  let e (i : t) := c (i : Z)
  let r := atlasDeRhamTwo_restrictLinear c A (fun i : t => (i : Z))
  have hCover (x : Z) : ∃ i : t, x ∈ (e i).source := by
    by_contra! hn
    have hz (i : t) : w i x = 0 := by
      by_contra hv
      exact hn i ((hwSupp i) (subset_tsupport _ hv))
    have := hwOne x
    simp [hz] at this
  let s (x : Z) := (hCover x).choose
  have hs (x : Z) : x ∈ (e (s x)).source := (hCover x).choose_spec
  let f (x : Z) := (R.cover x).choose
  have hf (x : Z) : x ∈ (d R (f x)).source := (R.cover x).choose_spec
  have hc (x : Z) : x ∈ (c x).source := mem_chart_source V x
  let hCC := normalizationComplexPoints_chartTransition_analyticAt
  let hDD (i j : R.indices) (x : V) (hx : x ∈ ((d R i).symm.trans (d R j)).source) :=
    (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2
  let hEE (i j : t) := hCC (i : Z) (j : Z)
  let hDC (i : R.indices) (j : Z) (x : V) (hx : x ∈ ((d R i).symm.trans (c j)).source) :=
    (R.analyticChart i).transition_analyticAt (normalizationComplexPoint_has_analyticChart j).choose x hx.1 hx.2
  let hDE (i : R.indices) (j : t) := hDC i (j : Z)
  let hED (i : t) (j : R.indices) (x : V) (hx : x ∈ ((e i).symm.trans (d R j)).source) :=
    (normalizationComplexPoint_has_analyticChart (i : Z)).choose.transition_analyticAt
      (R.analyticChart j) x hx.1 hx.2
  have hClass (α : AtlasDeRhamTwo c A) :
      atlasDeRhamTwo_change hDD hEE hDE hs (r α) = Rm R α := by
    change atlasDeRhamTwo_change hDD hEE hDE hs (r α) =
      atlasDeRhamTwo_change (s := id) hDD hCC hDC hc α
    rw [← atlasDeRhamTwo_change_eq_restrict (fun i : t => (i : Z)) (s := id) hCC hc α]
    exact atlasDeRhamTwo_change_comp hDD hEE hDE hs hCC hDC (fun i => hCC (i : Z)) hc α
  have hPair := atlasDeRhamTwoMixedCurvaturePairing_changeAtlas (μ := volume)
    b R.weight w R.weight_sum hwOne R.weight_support hwSupp
    (fun i j => (R.weight_smooth i j).of_le (by simp)) hwSmooth hs hf hDD hEE hDE hED (r C) (r η) (r η)
  dsimp only at hPair
  rw [hClass C, hClass η] at hPair
  have hOrd := atlasDeRhamTwoMixedCurvaturePairing_self (μ := volume) b e (holomorphicAtlasDerivative e)
    w hwOne hwSupp hwSmooth (fun i j x hx => (hEE i j x hx).contDiffAt)
    (fun i j x hx => (hEE i j x hx).differentiableAt.hasFDerivAt) (r C) (r η)
  exact hOrd.symm.trans hPair.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube pairing is negative on a class in the positive
toric cone with zero-sum exceptional coordinates. -/
theorem canonicalCubeCurvaturePairing_neg_of_canonicalCoordinates (R : NormalizationExceptionalDivisorAtlas)
    (k : Fin 3) (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (d R i).source, toricKummerCoverMap ℂ (hBranchRatio ℂ) (normalizationComplexPointSupport q) ∉
        rayBoundarySet ℂ 0) ∨ Nonempty (NormalizationRayZeroFrameData R i))
    (a : AtlasDeRhamTwo c A) (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c (i : Z)).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c (i : Z)).symm x)) (c (i : Z)).target)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (u : G → ℝ) (hSum : ∑ a, u a = 0)
    (hClass : (-4 * Real.pi) • Rm R a =
      R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a) :
    normalizationCurvaturePairingLinearLeft (μ := volume) (rayZeroNormalRealBasis k toricProjectiveRealBasis)
      t w hwOne hwSupp hwSmooth a normalizationCanonicalCubeCurvatureClass < 0 := by
  let b := rayZeroNormalRealBasis k toricProjectiveRealBasis
  let C := normalizationCanonicalCubeCurvatureClass
  rw [R.normalizationCurvaturePairingLinearLeft_eq_adapted b t w hwOne hwSupp hwSmooth a C]
  let T := R.adaptedMixedCurvaturePairing b (Rm R C)
  let v := Rm R a
  let r := -4 * Real.pi
  change T v v < 0
  have hr : r < 0 := mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos
  have hPos := R.normalizedCanonicalCubePairing_coordinate_pos k hAdapted x y z hx hy hz u hSum
  change 0 < T (R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a)
    (R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a) / r ^ 3 at hPos
  change r • v = _ at hClass
  rw [← hClass] at hPos
  have hScale (p q : AtlasDeRhamTwo (d R) (D R)) : T (r • p) q = r * T p q :=
    (R.adaptedMixedCurvaturePairingLinear b (Rm R C) q).map_smul r p
  have hSymm (p q : AtlasDeRhamTwo (d R) (D R)) : T p q = T q p :=
    atlasDeRhamTwoMixedCurvaturePairing_symm (μ := volume) b (d R) (D R) R.weight R.weight_sum R.weight_support
      (fun i j => (R.weight_smooth i j).of_le (by simp))
      (fun i j x hx => ((R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2).contDiffAt)
      (fun i j x hx => ((R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2).differentiableAt.hasFDerivAt)
      (Rm R C) p q
  rw [hScale v (r • v), hSymm v (r • v), hScale v v, ← mul_assoc, ← pow_two] at hPos
  have hNeg := mul_neg_of_pos_of_neg hPos ((Odd.pow_neg_iff (by decide : Odd 3)).2 hr)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hr.ne)] at hNeg
  exact neg_of_mul_neg_right hNeg (sq_nonneg _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A Kähler class with positive toric coordinates and zero-sum
exceptional coordinates has negative total scalar integral. -/
theorem kahlerScalarIntegral_neg_of_canonicalCoordinates (R : NormalizationExceptionalDivisorAtlas)
    (k : Fin 3) (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (d R i).source, toricKummerCoverMap ℂ (hBranchRatio ℂ) (normalizationComplexPointSupport q) ∉
        rayBoundarySet ℂ 0) ∨ Nonempty (NormalizationRayZeroFrameData R i))
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (η : closedChartTwoForms c A)
    (t : Finset Z) (w : t → Z → ℝ)
    (hwOne : ∀ x, ∑ i : t, w i x = 1) (hwSupp : ∀ i : t, tsupport (w i) ⊆ (c (i : Z)).source)
    (hwSmooth : ∀ i j : t, ContDiffOn ℝ 1 (fun x => w j ((c (i : Z)).symm x)) (c (i : Z)).target)
    (hH : ∀ i : Z, ContDiffOn ℝ 2 (H i) (c i).target)
    (hHPos : ∀ i : Z, ∀ y ∈ (c i).target, (H i y).PosDef)
    (hAssoc : ∀ i : Z, ∀ x ∈ (c i).target, ∀ j l : Fin 3, ∀ a v : ℂ,
      η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (u : G → ℝ) (hSum : ∑ a, u a = 0)
    (hClass : (-4 * Real.pi) • Rm R (Submodule.Quotient.mk η) =
      R.adaptedToricBackground x y z + ∑ a, u a • R.curvatureClass a) :
    let b := rayZeroNormalRealBasis k toricProjectiveRealBasis
    ∃ s : C(Z, ℝ),
      (∀ i x, x ∈ (c i).target →
        (3 : ℕ) • coordinateWedgeTwo ((-1 / 2 : ℝ) • hermitianLogDeterminantCurvature (H i) x)
          (coordinateTwoFormPower (η.val i x) 2) =
          (s ((c i).symm x) / 2) • coordinateTwoFormPower (η.val i x) 3) ∧
      (∑ i : t, ∫ x in (c (i : Z)).target, w i ((c (i : Z)).symm x) *
        ((s ((c (i : Z)).symm x) / 2) * coordinateTwoFormPower (η.val i x) 3 b /
          (Nat.factorial 3 : ℝ))) < 0 := by
  let b := rayZeroNormalRealBasis k toricProjectiveRealBasis
  let m := normalizationCanonicalCubeReferenceMetric
  let a : AtlasDeRhamTwo c A := Submodule.Quotient.mk η
  let C := normalizationCanonicalCubeCurvatureClass
  let F := normalizationCurvaturePairingLinearLeft (μ := volume) b t w hwOne hwSupp hwSmooth a
  obtain ⟨s, hScalar, hIntegral⟩ :=
    normalizationComplexPoints_exists_globalScalarIntegral_eq_canonicalCubeCurvaturePairing_for_partition
      b H m.density η.val (μ := volume) t w hwOne hwSupp hwSmooth hH (fun i => (m.smooth i).of_le (by simp))
      hHPos m.positive m.transition (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η))
      (closedChartTwoForms_closed η) hAssoc (smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η))
  refine ⟨s, hScalar, ?_⟩
  change (∑ i : t, ∫ x in (c (i : Z)).target, w i ((c (i : Z)).symm x) *
    ((s ((c (i : Z)).symm x) / 2) * coordinateTwoFormPower (η.val i x) 3 b /
      (Nat.factorial 3 : ℝ))) = (1 / 12 : ℝ) * F C at hIntegral
  rw [hIntegral]
  apply mul_neg_of_pos_of_neg (by norm_num)
  exact R.canonicalCubeCurvaturePairing_neg_of_canonicalCoordinates k hAdapted a t w hwOne hwSupp hwSmooth
    x y z hx hy hz u hSum hClass

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
