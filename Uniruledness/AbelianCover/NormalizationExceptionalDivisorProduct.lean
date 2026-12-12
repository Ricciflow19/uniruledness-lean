import Uniruledness.AbelianCover.NormalizationExceptionalDivisorCurvature
import Uniruledness.AbelianCover.HermitianFiniteTensorCurvature

/-!
# The local equation of the full exceptional preimage
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Uniruledness.AppendixA
open scoped BigOperators Topology

noncomputable section

local instance exceptionalProductBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance exceptionalProductBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev f := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev G := ULift CoverCharacter

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

/-- Each algebraic open of the finite refinement is affine. -/
theorem isAffineOpen (i : R.indices) : IsAffineOpen (R.algebraicOpen i) := by
  simpa only [Finset.inf_singleton] using R.affineIntersection {i} (Finset.singleton_nonempty i)

/-- Multiplying the sheet equations gives an equation of the full
boundary preimage in the same algebraic chart. -/
def productEquation (i : R.indices) : Γ(Z, R.algebraicOpen i) :=
  ∏ a : G, normalizationIdealFrameEquation (R.sheet a).ker (R.isAffineOpen i) (R.frame a i)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The product of the individual local equations generates the affine
ideal of the pullback of the ray-zero boundary. -/
theorem productEquation_span (i : R.indices) :
    ((rayBoundaryIdeal ℂ 0).comap f).ideal ⟨R.algebraicOpen i, R.isAffineOpen i⟩ =
      Ideal.span {R.productEquation i} := by
  classical
  let U : Z.affineOpens := ⟨R.algebraicOpen i, R.isAffineOpen i⟩
  let J (a : G) := (R.sheet a).ker
  let r (a : G) := normalizationIdealFrameEquation (J a) (R.isAffineOpen i) (R.frame a i)
  have hLocal (a : G) : (J a).ideal U = Ideal.span {r a} :=
    normalizationIdealFrameEquation_span (J a) (R.isAffineOpen i) (R.frame a i)
  have hProd (S : Finset G) : (∏ a ∈ S, J a).ideal U = Ideal.span {∏ a ∈ S, r a} := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Scheme.IdealSheafData.ideal_mul]
      change (J a).ideal U * (∏ k ∈ S, J k).ideal U = _
      rw [hLocal a, ih, Finset.prod_insert ha, Ideal.span_singleton_mul_span_singleton]
  change ((rayBoundaryIdeal ℂ 0).comap f).ideal U = Ideal.span {∏ a, r a}
  rw [← R.productIdeal]
  exact hProd Finset.univ

/-- The evaluated product equation vanishes precisely on the whole
exceptional preimage in the algebraic chart. -/
theorem productEquation_vanishes_iff (i : R.indices) (q : M)
    (hq : q ∈ (R.analyticChart i).chart.source) :
    normalizationAffineSectionValue (R.isAffineOpen i) (R.productEquation i) q = 0 ↔
      normalizationComplexPointSupport q ∈ ((rayBoundaryIdeal ℂ 0).comap f).support :=
  normalizationAffinePrincipalSection_vanishes_iff _ (R.isAffineOpen i) _ (R.productEquation_span i) _ (R.subordinate i q hq)

/-- On the source chart, evaluation of the product equation is the
product of the canonical local section coefficients. -/
theorem productEquation_value (i : R.indices) (q : M)
    (hq : q ∈ (R.analyticChart i).chart.source) :
    normalizationAffineSectionValue (R.isAffineOpen i) (R.productEquation i) q =
      ∏ a : G, normalizationAffineSectionValue (R.isAffineOpen i)
        (normalizationIdealFrameEquation (R.sheet a).ker (R.isAffineOpen i) (R.frame a i)) q := by
  classical
  unfold normalizationAffineSectionValue productEquation
  simp only [dite_eq_left (R.subordinate i q hq), map_prod]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any generator of the whole boundary ideal differs from the product
equation by a regular unit on a nonempty affine chart. -/
theorem productEquation_associated (i : R.indices) (q : M) (hq : q ∈ (R.analyticChart i).chart.source)
    (r : Γ(Z, R.algebraicOpen i))
    (hr : ((rayBoundaryIdeal ℂ 0).comap f).ideal ⟨R.algebraicOpen i, R.isAffineOpen i⟩ = Ideal.span {r}) :
    Associated (R.productEquation i) r := by
  letI : IsIntegral Z := toricKummerCover_isIntegral ℂ (hBranchRatio ℂ)
  letI : Nonempty (R.algebraicOpen i) := ⟨⟨normalizationComplexPointSupport q, R.subordinate i q hq⟩⟩
  letI : IsDomain Γ(Z, R.algebraicOpen i) := inferInstance
  exact Ideal.span_singleton_eq_span_singleton.mp ((R.productEquation_span i).symm.trans hr)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A different affine generator gives a holomorphic, nonvanishing
change of local equation, including at points of the divisor. -/
theorem productEquation_analytic_unit_multiple (i : R.indices) (z : V)
    (hz : z ∈ (R.analyticChart i).chart.target) (r : Γ(Z, R.algebraicOpen i))
    (hr : ((rayBoundaryIdeal ℂ 0).comap f).ideal ⟨R.algebraicOpen i, R.isAffineOpen i⟩ = Ideal.span {r}) :
    ∃ u : V → ℂ, AnalyticAt ℂ u z ∧ u z ≠ 0 ∧
      ∀ᶠ v in 𝓝 z,
        normalizationAffineSectionValue (R.isAffineOpen i) r ((R.analyticChart i).chart.symm v) =
          normalizationAffineSectionValue (R.isAffineOpen i) (R.productEquation i)
            ((R.analyticChart i).chart.symm v) * u v := by
  classical
  let A := R.analyticChart i
  let q := A.chart.symm z
  have hq : q ∈ A.chart.source := A.chart.map_target hz
  obtain ⟨u, hu⟩ := R.productEquation_associated i q hq r hr
  let U (v : V) := normalizationAffineSectionValue (R.isAffineOpen i) (u : Γ(Z, R.algebraicOpen i))
    (A.chart.symm v)
  refine ⟨U, normalizationAffineSectionValue_analyticAt (R.isAffineOpen i) u A z hz
    (R.subordinate i q hq), ?_, ?_⟩
  · unfold U normalizationAffineSectionValue
    rw [dite_eq_left (R.subordinate i q hq)]
    exact (u.isUnit.map (normalizationAffineOpenEvaluation (R.isAffineOpen i) q (R.subordinate i q hq))).ne_zero
  · filter_upwards [A.chart.open_target.eventually_mem hz] with v hv
    have hV := R.subordinate i (A.chart.symm v) (A.chart.map_target hv)
    unfold U normalizationAffineSectionValue
    rw [dite_eq_left hV, dite_eq_left hV, dite_eq_left hV, ← map_mul, hu]

section AnalyticProduct

local instance : DecidableEq R.indices := Classical.decEq _

private abbrev c (i : R.indices) := (R.analyticChart i).chart
private abbrev B (i j : R.indices) (x : V) := fderiv ℂ ((c R i).symm.trans (c R j)) x

private abbrev g (a : G) := normalizationAnalyticAffineLineTransition R.algebraicOpen R.affineIntersection
  R.analyticChart (schemeLineFrameTransitions (closedSubschemeIdealModule (R.sheet a).ker)
    R.algebraicOpen (R.frame a) ℂ (f ≫ toricStructureMap ℂ))

private theorem change_analytic (i j : R.indices) (x : V) (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

private theorem transition_isUnit (a : G) (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ (g R a i j) x ∧ g R a i j x ≠ 0 :=
  normalizationAnalyticAffineLineTransition_isUnit R.algebraicOpen R.affineIntersection R.analyticChart
    R.subordinate _ i j x hx

/-- The product-line transition of the exceptional divisor frames. -/
def boundaryPreimageTransition (i j : R.indices) (x : V) : ℂ := ∏ a : G, g R a i j x

/-- The product transition is a holomorphic unit wherever the charts overlap. -/
theorem boundaryPreimageTransition_analyticAt_ne_zero (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ (R.boundaryPreimageTransition i j) x ∧ R.boundaryPreimageTransition i j x ≠ 0 :=
  ⟨Finset.univ.analyticAt_fun_prod fun a _ => (transition_isUnit R a i j x hx).1,
    Finset.prod_ne_zero_iff.mpr fun a _ => (transition_isUnit R a i j x hx).2⟩

/-- The holomorphic section of the full boundary preimage line, formed
by multiplying the canonical sections of the disjoint sheets. -/
def boundaryPreimageSection : ChartHolomorphicLineSection (c R) R.boundaryPreimageTransition :=
  ChartHolomorphicLineSection.finsetTensor (fun a : G =>
    normalizationAnalyticIdealDivisorSection (R.sheet a).ker R.algebraicOpen R.affineIntersection
      (R.frame a) R.analyticChart R.subordinate) Finset.univ

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every analytic chart the product section has the evaluated
generator of the full preimage ideal as its coefficient. -/
theorem boundaryPreimageSection_coefficient (i : R.indices) (q : M) (hq : q ∈ (c R i).source) :
    R.boundaryPreimageSection.coefficient i (c R i q) =
      normalizationAffineSectionValue (R.isAffineOpen i) (R.productEquation i) q := by
  change (∏ a : G, normalizationAffineSectionValue (R.isAffineOpen i)
    (normalizationIdealFrameEquation (R.sheet a).ker (R.isAffineOpen i) (R.frame a i))
    ((c R i).symm (c R i q))) = _
  rw [(c R i).left_inv hq]
  exact (R.productEquation_value i q hq).symm

/-- The full preimage line has the tensor metric of the exceptional
divisor lines, in the product frames. -/
def boundaryPreimageMetric : ChartHermitianLineMetric (c R) R.boundaryPreimageTransition :=
  ChartHermitianLineMetric.finsetTensor (fun a : G =>
    normalizationAnalyticIdealDivisorMetric R.algebraicOpen R.affineIntersection R.analyticChart
      R.subordinate R.weight R.weight_nonneg R.weight_sum R.weight_support R.weight_smooth
      (R.sheet a).ker (R.frame a)) Finset.univ

/-- The real curvature class of the full preimage in its product frames. -/
def boundaryPreimageCurvatureClass : AtlasDeRhamTwo (c R) (B R) :=
  Submodule.Quotient.mk (chartHermitianLineMetricCurvature (c R) (B R) R.boundaryPreimageTransition
    (change_analytic R) (fun i j x hx => (change_analytic R i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).1)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).2)
    R.boundaryPreimageMetric)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sum of the exceptional curvature classes is the real curvature
class of the full boundary preimage line in its product frames. -/
theorem boundaryPreimageCurvatureClass_eq_sum :
    R.boundaryPreimageCurvatureClass = ∑ a : G, R.curvatureClass a :=
  chartHermitianLineMetric_curvatureClass_finsetTensor (c R) (B R) (g R) (change_analytic R)
    (fun i j x hx => (change_analytic R i j x hx).differentiableAt.hasFDerivAt)
    (fun a i j x hx => (transition_isUnit R a i j x hx).1)
    (fun a i j x hx => (transition_isUnit R a i j x hx).2)
    (fun a => normalizationAnalyticIdealDivisorMetric R.algebraicOpen R.affineIntersection R.analyticChart
      R.subordinate R.weight R.weight_nonneg R.weight_sum R.weight_support R.weight_smooth
      (R.sheet a).ker (R.frame a)) Finset.univ
    (fun i j x hx => Finset.univ.analyticAt_fun_prod (f := fun a => g R a i j)
      (fun a _ => (transition_isUnit R a i j x hx).1))
    (fun i j x hx => Finset.prod_ne_zero_iff.mpr fun a _ => (transition_isUnit R a i j x hx).2)

end AnalyticProduct

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
