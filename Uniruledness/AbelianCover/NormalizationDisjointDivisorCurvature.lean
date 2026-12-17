import Uniruledness.AbelianCover.AtlasDeRhamMixedCurvaturePairing
import Uniruledness.AbelianCover.HermitianDisjointDivisorPairing
import Uniruledness.AbelianCover.HolomorphicLineMetricFromPartition
import Uniruledness.AbelianCover.NormalizationAffineDivisorEquations

/-!
# Mixed curvature pairings of disjoint ideals on the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory MeasureTheory MeasureTheory.Measure Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

local instance disjointDivisorBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance disjointDivisorBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

variable {T : Type} [Fintype T] [DecidableEq T]
  (U : T → Z.Opens) (hAff : ∀ J : Finset T, J.Nonempty → IsAffineOpen (J.inf U))
  (A : T → NormalizationComplexAnalyticChart)
  (hSub : ∀ i q, q ∈ (A i).chart.source → normalizationComplexPointSupport q ∈ U i)

private abbrev c := fun i => (A i).chart

private abbrev B (i j : T) (x : V) := fderiv ℂ (((A i).chart).symm.trans (A j).chart) x

private theorem chartTransition_analytic (i j : T) (x : V)
    (hx : x ∈ ((c A i).symm.trans (c A j)).source) :
    AnalyticAt ℂ ((c A i).symm.trans (c A j)) x :=
  (A i).transition_analyticAt (A j) x hx.1 hx.2

private abbrev g (D : Z.IdealSheafData) (E : ∀ i, SchemeLineFrame (closedSubschemeIdealModule D) (U i)) :=
  normalizationAnalyticAffineLineTransition U hAff A
    (schemeLineFrameTransitions (closedSubschemeIdealModule D) U E ℂ p)

variable (w : T → M → ℝ)
  (hwPos : ∀ i q, 0 ≤ w i q) (hwOne : ∀ q, ∑ i, w i q = 1)
  (hwSupp : ∀ i, tsupport (w i) ⊆ (c A i).source)
  (hwSmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => w j ((c A i).symm x)) (c A i).target)

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The line of a framed ideal has a smooth Hermitian reference metric
on an analytic refinement of its affine cover. -/
def normalizationAnalyticIdealDivisorMetric (D : Z.IdealSheafData)
    (E : ∀ i, SchemeLineFrame (closedSubschemeIdealModule D) (U i)) :
    ChartHermitianLineMetric (c A) (g U hAff A D E) := by
  let t := schemeLineFrameTransitions (closedSubschemeIdealModule D) U E ℂ p
  let hG := normalizationAnalyticAffineLineTransition_isUnit U hAff A hSub t
  let h := exists_hermitianLineDensity_of_partition (c A) id w
    (g U hAff A D E) hwPos hwOne hwSupp hwSmooth
    (fun i j x hx => (hG i j x hx).1) (fun i j x hx => (hG i j x hx).2)
    (normalizationAnalyticAffineLineTransition_cocycle U hAff A hSub t)
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real curvature class of the divisor line obtained by evaluating
its ideal frames in a finite analytic atlas. -/
def normalizationAnalyticIdealDivisorCurvatureClass (D : Z.IdealSheafData)
    (E : ∀ i, SchemeLineFrame (closedSubschemeIdealModule D) (U i)) :
    AtlasDeRhamTwo (c A) (B A) :=
  let t := schemeLineFrameTransitions (closedSubschemeIdealModule D) U E ℂ p
  let hG := normalizationAnalyticAffineLineTransition_isUnit U hAff A hSub t
  Submodule.Quotient.mk (chartHermitianLineMetricCurvature (c A) (B A) (g U hAff A D E)
    (chartTransition_analytic A) (fun i j x hx => (chartTransition_analytic A i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (hG i j x hx).1) (fun i j x hx => (hG i j x hx).2)
    (normalizationAnalyticIdealDivisorMetric U hAff A hSub w hwPos hwOne hwSupp hwSmooth D E))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If two framed ideals have disjoint algebraic support, their real
divisor curvature classes have zero mixed pairing with every closed two-form. -/
theorem normalizationAnalyticIdealDivisorCurvaturePairing_disjoint [Nonempty M]
    (basis : Module.Basis (Fin 6) ℝ V) {μ : Measure V} [IsAddHaarMeasure μ]
    (hCover : ∀ q : M, ∃ i, q ∈ (c A i).source)
    (D F : Z.IdealSheafData) (hDisjoint : Disjoint (D.support : Set Z) (F.support : Set Z))
    (E : ∀ i, SchemeLineFrame (closedSubschemeIdealModule D) (U i))
    (E' : ∀ i, SchemeLineFrame (closedSubschemeIdealModule F) (U i)) (C : closedChartTwoForms (c A) (B A)) :
    let η := normalizationAnalyticIdealDivisorCurvatureClass U hAff A hSub w hwPos hwOne hwSupp hwSmooth D E
    let ξ := normalizationAnalyticIdealDivisorCurvatureClass U hAff A hSub w hwPos hwOne hwSupp hwSmooth F E'
    atlasDeRhamTwoMixedCurvaturePairing (μ := μ) basis (c A) (B A) w hwOne hwSupp
      (fun i j => (hwSmooth i j).of_le (by simp)) (fun i j x hx => (chartTransition_analytic A i j x hx).contDiffAt)
      (fun i j x hx => (chartTransition_analytic A i j x hx).differentiableAt.hasFDerivAt)
      (Submodule.Quotient.mk C) η ξ = 0 := by
  classical
  let s := normalizationAnalyticIdealDivisorSection D U hAff E A hSub
  let t := normalizationAnalyticIdealDivisorSection F U hAff E' A hSub
  let k (q : M) := (hCover q).choose
  have hk (q : M) : q ∈ (c A (k q)).source := (hCover q).choose_spec
  have hDis (q : M) : s.coefficient (k q) ((c A (k q)) q) ≠ 0 ∨
      t.coefficient (k q) ((c A (k q)) q) ≠ 0 := by
    by_cases hs : s.coefficient (k q) ((c A (k q)) q) = 0
    · refine Or.inr fun ht => ?_
      have hD := (normalizationAnalyticIdealDivisorSection_zero_iff D U hAff E A hSub (k q) q (hk q)).mp hs
      have hF := (normalizationAnalyticIdealDivisorSection_zero_iff F U hAff E' A hSub (k q) q (hk q)).mp ht
      exact Set.disjoint_left.mp hDisjoint hD hF
    · exact Or.inl hs
  let tD := schemeLineFrameTransitions (closedSubschemeIdealModule D) U E ℂ p
  let tF := schemeLineFrameTransitions (closedSubschemeIdealModule F) U E' ℂ p
  let hD := normalizationAnalyticAffineLineTransition_isUnit U hAff A hSub tD
  let hF := normalizationAnalyticAffineLineTransition_isUnit U hAff A hSub tF
  have hAdd := atlasDeRhamTwoCurvatureSquarePairing_disjoint_lineSections (μ := μ) basis w
    hwOne hwSupp (fun i j => (hwSmooth i j).of_le (by simp)) (chartTransition_analytic A)
    (fun i j x hx => (chartTransition_analytic A i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (hD i j x hx).1) (fun i j x hx => (hD i j x hx).2)
    (fun i j x hx => (hF i j x hx).1) (fun i j x hx => (hF i j x hx).2)
    (normalizationAnalyticIdealDivisorMetric U hAff A hSub w hwPos hwOne hwSupp hwSmooth D E)
    (normalizationAnalyticIdealDivisorMetric U hAff A hSub w hwPos hwOne hwSupp hwSmooth F E')
    s t k hk hDis C
  exact (atlasDeRhamTwoMixedCurvaturePairing_eq_zero_iff (μ := μ) basis _ _ w hwOne hwSupp
    (fun i j => (hwSmooth i j).of_le (by simp))
    (fun i j x hx => (chartTransition_analytic A i j x hx).contDiffAt)
    (fun i j x hx => (chartTransition_analytic A i j x hx).differentiableAt.hasFDerivAt) _ _ _).mpr hAdd

end

end Uniruledness.AbelianCover
