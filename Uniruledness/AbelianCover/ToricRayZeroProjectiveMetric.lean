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

local instance : ChartedSpace X B := toricRayZeroComplexChartedSpace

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
private theorem projectiveRay_same_transition (a : Fin 3) (i j q : B) (hi : q ∈ (c i).source)
    (hj : q ∈ (c j).source) : g (projectiveRay a) i j (c i q) = g 2 i j (c i q) := by
  by_cases ha : a = 0
  · subst a
    rfl
  have hCoords : ∀ a : Fin 3, a ≠ 0 →
      classCoordinates (boundaryDivisor (projectiveRay a) + boundaryDivisor 1) =
        classCoordinates (boundaryDivisor 2) := by decide
  obtain ⟨m, hm⟩ := (classCoordinates_eq_iff_principalDifference _ _).mp (hCoords a ha)
  let z := P i (c i q)
  let w := P j (c j q)
  have hBase := (vertexProjection i q hi).trans (vertexProjection j q hj).symm
  have hAdd := toricComplexDivisorFrameChange_add (boundaryDivisor (projectiveRay a)) (boundaryDivisor 1)
    (b i) (b j) z w hBase
  have hOne : toricComplexDivisorFrameChange (boundaryDivisor 1) (b i) (b j) z = 1 :=
    toricRayZeroDivisorTransition_rayOne i j q hi hj
  rw [hm, toricComplexDivisorFrameChange_add _ _ _ _ _ _ hBase,
    toricComplexDivisorFrameChange_principal m _ _ _ _ hBase, hOne, mul_one, mul_one] at hAdd
  exact hAdd.symm

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem projectiveNormSq_transition (i j q : B) (hi : q ∈ (c i).source) (hj : q ∈ (c j).source) :
    toricRayZeroProjectiveNormSq (c j q) =
      Complex.normSq (g 2 i j (c i q)) * toricRayZeroProjectiveNormSq (c i q) := by
  let z := P i (c i q)
  let w := P j (c j q)
  have hBase := (vertexProjection i q hi).trans (vertexProjection j q hj).symm
  have hI : (∑ a : Fin 3, Complex.normSq (affineRayValue (projectiveRay a) (b i) z)) =
      toricRayZeroProjectiveNormSq (c i q) :=
    affineRayValue_normSum (b i) (toricRayZeroChartIndexAt i).val.2 (toricRayZeroChartIndexAt i).property (c i q)
  have hJ : (∑ a : Fin 3, Complex.normSq (affineRayValue (projectiveRay a) (b j) w)) =
      toricRayZeroProjectiveNormSq (c j q) :=
    affineRayValue_normSum (b j) (toricRayZeroChartIndexAt j).val.2 (toricRayZeroChartIndexAt j).property (c j q)
  rw [← hI, ← hJ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change Complex.normSq (affineRayValue (projectiveRay a) (b j) w) =
    Complex.normSq (g 2 i j (c i q)) * Complex.normSq (affineRayValue (projectiveRay a) (b i) z)
  have h := toricComplexRayEquation_frameChange (projectiveRay a) (b i) (b j) z w hBase
  change affineRayValue (projectiveRay a) (b j) w = g (projectiveRay a) i j (c i q) *
    affineRayValue (projectiveRay a) (b i) z at h
  rw [h, projectiveRay_same_transition a i j q hi hj, map_mul]

theorem toricRayZeroProjectiveNormSq_smooth : ContDiff ℝ ∞ toricRayZeroProjectiveNormSq := by
  have hN (k : Fin 2) : ContDiff ℝ ∞ (fun x : X => Complex.normSq (x k)) := by
    let ev := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) k).restrictScalars ℝ
    have hr := (Complex.reCLM.comp ev).contDiff (n := (∞ : ℕ∞ω))
    have hi := (Complex.imCLM.comp ev).contDiff (n := (∞ : ℕ∞ω))
    exact (hr.mul hr).add (hi.mul hi)
  exact (contDiff_const.add (hN 0)).add (hN 1)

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
