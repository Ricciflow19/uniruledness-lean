import Uniruledness.AbelianCover.ToricRayZeroDivisorCurvature

/-!
# The explicit Hermitian metric of P on the toric surface
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped BigOperators ContDiff Manifold

noncomputable section

private abbrev X := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ
private abbrev B := toricRayZeroComplexPoints

local instance projectiveBoundaryChartedSpace : ChartedSpace X B := toricRayZeroComplexChartedSpace

private abbrev c (i : B) := chartAt X i
private abbrev b (i : B) := (toricRayZeroChartIndexAt i).val.1
private abbrev P := toricRayZeroChartAffineCoordinates
private abbrev g (a : Fin 6) := toricRayZeroDivisorTransition (boundaryDivisor a)

private theorem vertexProjection (i q : B) (hq : q ∈ (c i).source) :
    toricComplexVertexMap (b i) (P i (c i q)) = q.val := by
  rw [toricRayZeroChartAffineCoordinates_vertexMap, (c i).left_inv hq]

private def affineRayValue (a : Fin 6) (i : MaximalChart) (z : V) : ℂ :=
  toricComplexChartEvaluation i z (rayEquation ℂ Finset.Subset.rfl a)

private theorem affineRayValue_eq_coord (i : MaximalChart) (k : Fin 3) (z : V) :
    affineRayValue (chartFacet i k) i z = z k := by
  change MvPolynomial.aeval z (maximalChartRingEquiv ℂ i (rayEquation ℂ Finset.Subset.rfl (chartFacet i k))) = _
  rw [maximalChartRingEquiv_rayEquation, MvPolynomial.aeval_X]

private theorem affineRayValue_eq_one (a : Fin 6) (i : MaximalChart) (z : V) (ha : a ∉ chartFacets i) :
    affineRayValue a i z = 1 := by
  rw [affineRayValue, vertexChart_rayEquation_eq_one i a ha, map_one]

private def projectiveRay (a : Fin 3) : Fin 6 := ![2, 3, 4] a

/-- In homogeneous coordinates the reciprocal metric is the sum of the
three squared norms of the section coefficients. -/
def toricRayZeroProjectiveNormSq (x : X) : ℝ := 1 + Complex.normSq (x 0) + Complex.normSq (x 1)

theorem toricRayZeroProjectiveNormSq_pos (x : X) : 0 < toricRayZeroProjectiveNormSq x := by
  unfold toricRayZeroProjectiveNormSq
  linarith only [Complex.normSq_nonneg (x 0), Complex.normSq_nonneg (x 1)]

private theorem projective_chart_cases (i : MaximalChart) (k : Fin 3) :
    chartFacet i k = 0 → k = 0 ∧ (i = 4 ∨ i = 5 ∨ i = 6) := by decide +revert

private theorem tangential_coordinates_zero (x : X) (j : Fin 2) :
    (rayZeroNormalProductEquiv 0).symm (x, 0) ((0 : Fin 3).succAbove j) = x j :=
  congrFun (congrArg Prod.fst ((rayZeroNormalProductEquiv 0).apply_symm_apply (x, 0))) j

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineRayValue_normSum (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0) (x : X) :
    (∑ a : Fin 3, Complex.normSq (affineRayValue (projectiveRay a) i ((rayZeroNormalProductEquiv k).symm (x, 0)))) =
      toricRayZeroProjectiveNormSq x := by
  obtain ⟨rfl, h⟩ := projective_chart_cases i k hk
  let z := (rayZeroNormalProductEquiv 0).symm (x, 0)
  have hz₁ : z 1 = x 0 := tangential_coordinates_zero x 0
  have hz₂ : z 2 = x 1 := tangential_coordinates_zero x 1
  rw [Fin.sum_univ_three]
  change Complex.normSq (affineRayValue 2 i z) + Complex.normSq (affineRayValue 3 i z) +
    Complex.normSq (affineRayValue 4 i z) = 1 + Complex.normSq (x 0) + Complex.normSq (x 1)
  rcases h with rfl | rfl | rfl
  · rw [show (2 : Fin 6) = chartFacet 4 1 from rfl, show (3 : Fin 6) = chartFacet 4 2 from rfl,
      affineRayValue_eq_coord, affineRayValue_eq_coord, affineRayValue_eq_one 4 4 z (by decide), hz₁, hz₂,
      Complex.normSq_one]
    ring
  · rw [show (2 : Fin 6) = chartFacet 5 1 from rfl, show (4 : Fin 6) = chartFacet 5 2 from rfl,
      affineRayValue_eq_coord, affineRayValue_eq_coord, affineRayValue_eq_one 3 5 z (by decide), hz₁, hz₂,
      Complex.normSq_one]
    ring
  · rw [show (3 : Fin 6) = chartFacet 6 1 from rfl, show (4 : Fin 6) = chartFacet 6 2 from rfl,
      affineRayValue_eq_coord, affineRayValue_eq_coord, affineRayValue_eq_one 2 6 z (by decide), hz₁, hz₂,
      Complex.normSq_one]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem projectiveRay_same_transition (a : Fin 3) (i j : MaximalChart) (k l : Fin 3)
    (hk : chartFacet i k = 0) (hl : chartFacet j l = 0) (z w : V)
    (hBase : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricComplexDivisorFrameChange (boundaryDivisor (projectiveRay a)) i j z =
      toricComplexDivisorFrameChange (boundaryDivisor 2) i j z := by
  by_cases ha : a = 0
  · subst a
    rfl
  have hCoords : ∀ a : Fin 3, a ≠ 0 →
      classCoordinates (boundaryDivisor (projectiveRay a) + boundaryDivisor 1) =
        classCoordinates (boundaryDivisor 2) := by decide
  obtain ⟨m, hm⟩ := (classCoordinates_eq_iff_principalDifference _ _).mp (hCoords a ha)
  have hAdd := toricComplexDivisorFrameChange_add (boundaryDivisor (projectiveRay a)) (boundaryDivisor 1)
    i j z w hBase
  have hAbsent : ∀ i : MaximalChart, ∀ k : Fin 3, chartFacet i k = 0 → (1 : Fin 6) ∉ chartFacets i := by decide
  have hOne := toricComplexRayEquation_frameChange 1 i j z w hBase
  rw [vertexChart_rayEquation_eq_one i 1 (hAbsent i k hk), vertexChart_rayEquation_eq_one j 1 (hAbsent j l hl),
    map_one, map_one, mul_one] at hOne
  rw [hm, toricComplexDivisorFrameChange_add _ _ _ _ _ _ hBase,
    toricComplexDivisorFrameChange_principal m _ _ _ _ hBase, ← hOne, mul_one, mul_one] at hAdd
  exact hAdd.symm

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine projective norms on two boundary charts transform by the
squared norm of the P transition. -/
theorem toricRayZeroProjectiveNormSq_transition_in_vertex (i j : MaximalChart) (k l : Fin 3)
    (hk : chartFacet i k = 0) (hl : chartFacet j l = 0) (x y : X)
    (hBase : toricComplexVertexMap i ((rayZeroNormalProductEquiv k).symm (x, 0)) =
      toricComplexVertexMap j ((rayZeroNormalProductEquiv l).symm (y, 0))) :
    toricRayZeroProjectiveNormSq y = Complex.normSq (toricComplexDivisorFrameChange (boundaryDivisor 2) i j
      ((rayZeroNormalProductEquiv k).symm (x, 0))) * toricRayZeroProjectiveNormSq x := by
  let z := (rayZeroNormalProductEquiv k).symm (x, 0)
  let w := (rayZeroNormalProductEquiv l).symm (y, 0)
  have hI : (∑ a : Fin 3, Complex.normSq (affineRayValue (projectiveRay a) i z)) =
      toricRayZeroProjectiveNormSq x := affineRayValue_normSum i k hk x
  have hJ : (∑ a : Fin 3, Complex.normSq (affineRayValue (projectiveRay a) j w)) =
      toricRayZeroProjectiveNormSq y := affineRayValue_normSum j l hl y
  rw [← hI, ← hJ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change Complex.normSq (affineRayValue (projectiveRay a) j w) =
    Complex.normSq (toricComplexDivisorFrameChange (boundaryDivisor 2) i j z) *
      Complex.normSq (affineRayValue (projectiveRay a) i z)
  have h := toricComplexRayEquation_frameChange (projectiveRay a) i j z w hBase
  change affineRayValue (projectiveRay a) j w = toricComplexDivisorFrameChange (boundaryDivisor (projectiveRay a)) i j z *
    affineRayValue (projectiveRay a) i z at h
  rw [h, projectiveRay_same_transition a i j k l hk hl z w hBase, map_mul]

private theorem projectiveNormSq_transition (i j q : B) (hi : q ∈ (c i).source) (hj : q ∈ (c j).source) :
    toricRayZeroProjectiveNormSq (c j q) =
      Complex.normSq (g 2 i j (c i q)) * toricRayZeroProjectiveNormSq (c i q) :=
  toricRayZeroProjectiveNormSq_transition_in_vertex (b i) (b j) (toricRayZeroChartIndexAt i).val.2
    (toricRayZeroChartIndexAt j).val.2 (toricRayZeroChartIndexAt i).property (toricRayZeroChartIndexAt j).property
    (c i q) (c j q) ((vertexProjection i q hi).trans (vertexProjection j q hj).symm)

theorem toricRayZeroProjectiveNormSq_smooth : ContDiff ℝ ∞ toricRayZeroProjectiveNormSq := by
  have hN (k : Fin 2) : ContDiff ℝ ∞ (fun x : X => Complex.normSq (x k)) := by
    let ev := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) k).restrictScalars ℝ
    have hr := (Complex.reCLM.comp ev).contDiff (n := (∞ : ℕ∞ω))
    have hi := (Complex.imCLM.comp ev).contDiff (n := (∞ : ℕ∞ω))
    exact (hr.mul hr).add (hi.mul hi)
  exact (contDiff_const.add (hN 0)).add (hN 1)

/-- The projective metric in any family of charts whose vertex projections
are the normal-zero inclusions. -/
def toricRayZeroProjectiveMetricInCharts {I : Type*} {d : I → OpenPartialHomeomorph B X}
    (D : ∀ i, ToricVertexChartData (d i) (Subtype.val : B → toricComplexPoints)) (k : I → Fin 3)
    (hk : ∀ i, chartFacet (D i).vertex (k i) = 0)
    (hCoord : ∀ i x, (D i).coordinates x = (rayZeroNormalProductEquiv (k i)).symm (x, 0)) :
    ChartHermitianLineMetric d (ToricVertexChartData.transition D (boundaryDivisor 2)) where
  density _ x := (toricRayZeroProjectiveNormSq x)⁻¹
  smooth _ := (toricRayZeroProjectiveNormSq_smooth.inv fun x => (toricRayZeroProjectiveNormSq_pos x).ne').contDiffOn
  positive _ x _ := inv_pos.mpr (toricRayZeroProjectiveNormSq_pos x)
  transition i j q hi hj := by
    have hBase := ToricVertexChartData.image_eq D i j q hi hj
    rw [hCoord i, hCoord j] at hBase
    have hNorm := toricRayZeroProjectiveNormSq_transition_in_vertex (D i).vertex (D j).vertex
      (k i) (k j) (hk i) (hk j) (d i q) (d j q) hBase
    let g := ToricVertexChartData.transition D (boundaryDivisor 2)
    have hSrc : d i q ∈ ((d i).symm.trans (d j)).source := by
      change d i q ∈ (d i).target ∧ (d i).symm (d i q) ∈ (d j).source
      rw [(d i).left_inv hi]
      exact ⟨(d i).map_source hi, hj⟩
    have hG := (Complex.normSq_pos.mpr (ToricVertexChartData.transition_analyticAt_ne_zero D
      (boundaryDivisor 2) i j _ hSrc).2).ne'
    have hEq : toricRayZeroProjectiveNormSq (d j q) =
        Complex.normSq (g i j (d i q)) * toricRayZeroProjectiveNormSq (d i q) := by
      simpa only [g, ToricVertexChartData.transition, hCoord] using hNorm
    change (toricRayZeroProjectiveNormSq (d i q))⁻¹ =
      (toricRayZeroProjectiveNormSq (d j q))⁻¹ * Complex.normSq (g i j (d i q))
    rw [hEq]
    field_simp [hG, (toricRayZeroProjectiveNormSq_pos (d i q)).ne']
    exact (div_self (show Complex.normSq (g i j (d i q)) ≠ 0 from hG)).symm

/-- The metric of the toric class P on the exceptional surface, expressed
in each affine vertex frame by the reciprocal projective norm. -/
def toricRayZeroProjectiveMetric : ChartHermitianLineMetric c (g 2) where
  density _ x := (toricRayZeroProjectiveNormSq x)⁻¹
  smooth _ := (toricRayZeroProjectiveNormSq_smooth.inv fun x => (toricRayZeroProjectiveNormSq_pos x).ne').contDiffOn
  positive _ x _ := inv_pos.mpr (toricRayZeroProjectiveNormSq_pos x)
  transition i j q hi hj := by
    have h := projectiveNormSq_transition i j q hi hj
    have hSrc : c i q ∈ ((c i).symm.trans (c j)).source := by
      change c i q ∈ (c i).target ∧ (c i).symm (c i q) ∈ (c j).source
      rw [(c i).left_inv hi]
      exact ⟨(c i).map_source hi, hj⟩
    have hG := (Complex.normSq_pos.mpr (toricRayZeroDivisorTransition_analyticAt_ne_zero (boundaryDivisor 2) i j _ hSrc).2).ne'
    rw [h]
    field_simp [hG, (toricRayZeroProjectiveNormSq_pos (c i q)).ne']

/-- The projective metric computes the real curvature class of P. -/
theorem toricRayZeroProjectiveMetric_curvatureClass :
    toricRayZeroDivisorCurvatureClass (liftCoordinates ⟨1, 0, 0⟩) =
      Submodule.Quotient.mk (chartHermitianLineMetricCurvature c (holomorphicAtlasDerivative c) (g 2)
        toricRayZeroChartAt_transition_analyticAt
        (fun i j x hx => (toricRayZeroChartAt_transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
        (fun i j x hx => (toricRayZeroDivisorTransition_analyticAt_ne_zero (boundaryDivisor 2) i j x hx).1)
        (fun i j x hx => (toricRayZeroDivisorTransition_analyticAt_ne_zero (boundaryDivisor 2) i j x hx).2)
        toricRayZeroProjectiveMetric) := by
  have hP : liftCoordinates ⟨1, 0, 0⟩ = boundaryDivisor 2 := by
    funext i
    fin_cases i <;> rfl
  rw [hP]
  exact chartHermitianLineMetric_curvatureClass_eq c (holomorphicAtlasDerivative c) (g 2)
    toricRayZeroChartAt_transition_analyticAt
    (fun i j x hx => (toricRayZeroChartAt_transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (toricRayZeroDivisorTransition_analyticAt_ne_zero (boundaryDivisor 2) i j x hx).1)
    (fun i j x hx => (toricRayZeroDivisorTransition_analyticAt_ne_zero (boundaryDivisor 2) i j x hx).2)
    (toricRayZeroDivisorReferenceMetric (boundaryDivisor 2)) toricRayZeroProjectiveMetric

end

end Uniruledness.AbelianCover
