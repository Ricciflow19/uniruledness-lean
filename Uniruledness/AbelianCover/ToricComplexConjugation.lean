import Uniruledness.AbelianCover.ComplexProjectiveConjugation
import Uniruledness.AbelianCover.ToricComplexOverlapEvaluation
import Uniruledness.AbelianCover.NormalizationCompactComplexPoints

/-!
# The real structure of the complex toric base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev a := toricComplexVertexMap
private abbrev c := complexCoordinateConjugation (I := Fin 3)
private abbrev I := ToricHomogeneousIndex

private def conjugateChartRing (s : Finset (Fin 6)) : ChartRing ℂ s →+* ChartRing ℂ s :=
  AddMonoidAlgebra.mapRingHom (characterMonoid s) (starRingEnd ℂ)

private def conjugateChartEvaluation {s : Finset (Fin 6)} (e : ChartRing ℂ s →+* ℂ) :
    ChartRing ℂ s →+* ℂ :=
  (starRingEnd ℂ).comp (e.comp (conjugateChartRing s))

private theorem conjugateChartEvaluation_single {s : Finset (Fin 6)} (e : ChartRing ℂ s →+* ℂ)
    (m : characterMonoid s) (d : ℂ) :
    conjugateChartEvaluation e (AddMonoidAlgebra.single m d) =
      starRingEnd ℂ (e (AddMonoidAlgebra.single m (starRingEnd ℂ d))) := by
  simp [conjugateChartEvaluation, conjugateChartRing, AddMonoidAlgebra.mapRingHom_single]

private theorem conjugate_chart_eval_single (i : MaximalChart) (z : V)
    (m : characterMonoid (chartFacets i)) (d : ℂ) :
    starRingEnd ℂ (toricComplexChartEvaluation i z (AddMonoidAlgebra.single m (starRingEnd ℂ d))) =
      toricComplexChartEvaluation i (c z) (AddMonoidAlgebra.single m d) := by
  change starRingEnd ℂ (MvPolynomial.aeval z (maximalChartRingEquiv ℂ i (AddMonoidAlgebra.single m (starRingEnd ℂ d)))) =
    MvPolynomial.aeval (c z) (maximalChartRingEquiv ℂ i (AddMonoidAlgebra.single m d))
  simp only [maximalChartRingEquiv_single, MvPolynomial.aeval_monomial,
    Algebra.algebraMap_self_apply, map_mul, Complex.conj_conj, Finsupp.prod, map_prod, map_pow,
    complexCoordinateConjugation_apply]

private theorem conjugate_eval_restrict {s : Finset (Fin 6)} (i : MaximalChart) (hs : s ⊆ chartFacets i)
    (z : V) (e : ChartRing ℂ s →+* ℂ)
    (he : e.comp (restrictChartRing ℂ hs).toRingHom = toricComplexChartEvaluation i z) :
    (conjugateChartEvaluation e).comp (restrictChartRing ℂ hs).toRingHom =
      toricComplexChartEvaluation i (c z) := by
  have hSingle (m : characterMonoid (chartFacets i)) (d : ℂ) :
      ((conjugateChartEvaluation e).comp (restrictChartRing ℂ hs).toRingHom)
        (AddMonoidAlgebra.single m d) = toricComplexChartEvaluation i (c z) (AddMonoidAlgebra.single m d) := by
    change conjugateChartEvaluation e (restrictChartRing ℂ hs (AddMonoidAlgebra.single m d)) = _
    rw [restrictChartRing_single, conjugateChartEvaluation_single]
    have h := DFunLike.congr_fun he (AddMonoidAlgebra.single m (starRingEnd ℂ d))
    change e (restrictChartRing ℂ hs (AddMonoidAlgebra.single m (starRingEnd ℂ d))) = _ at h
    rw [restrictChartRing_single] at h
    rw [h]
    exact conjugate_chart_eval_single i z m d
  exact AddMonoidAlgebra.ringHom_ext (hSingle 0) (fun m => hSingle m 1)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Complex conjugation of affine toric coordinates is independent of the vertex chart. -/
theorem toricComplexVertexMap_conjugation_compatible (i j : MaximalChart) (z w : V)
    (h : a i z = a j w) : a i (c z) = a j (c w) := by
  obtain ⟨e, hl, hr⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  let g := conjugateChartEvaluation e
  have hL := conjugate_eval_restrict i Finset.inter_subset_left z e hl
  have hR := conjugate_eval_restrict j Finset.inter_subset_right w e hr
  let y := Spec.map (CommRingCat.ofHom g)
  have hPoint (k : MaximalChart) (v : V) :
      complexAffinePoint v ≫ hBranchPolynomialChart ℂ k =
        Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation k v)) ≫ maximalChartInclusion ℂ k := by
    rw [hBranchPolynomialChart, ← Category.assoc, complexAffinePoint, ← Spec.map_comp]
    rfl
  have hLeft : y ≫ faceMap ℂ (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i) =
      Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation i (c z))) := by
    rw [faceMap, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hL
  have hRight : y ≫ faceMap ℂ (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j) =
      Spec.map (CommRingCat.ofHom (toricComplexChartEvaluation j (c w))) := by
    rw [faceMap, ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hR
  have hBase : complexAffinePoint (c z) ≫ hBranchPolynomialChart ℂ i =
      complexAffinePoint (c w) ≫ hBranchPolynomialChart ℂ j := by
    rw [hPoint, hPoint, ← hLeft, ← hRight, Category.assoc, Category.assoc, commonFace_comp_eq]
  apply Subtype.ext
  apply (complexProjectiveSchemePointsEquiv I).injective
  apply Subtype.ext
  change complexProjectiveSchemePoint I (a i (c z)).val = complexProjectiveSchemePoint I (a j (c w)).val
  rw [← toricComplexVertexMap_schemePoint, ← toricComplexVertexMap_schemePoint, hBase]

private theorem toricVertex_exists (q : toricComplexPoints) : ∃ i z, a i z = q :=
  toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q

/-- The real structure of the toric base, characterized on each affine vertex chart. -/
def toricComplexConjugation (q : toricComplexPoints) : toricComplexPoints :=
  a (toricVertex_exists q).choose (c (toricVertex_exists q).choose_spec.choose)

@[simp] theorem toricComplexConjugation_vertexMap (i : MaximalChart) (z : V) :
    toricComplexConjugation (a i z) = a i (c z) := by
  unfold toricComplexConjugation
  exact toricComplexVertexMap_conjugation_compatible _ _ _ _ (toricVertex_exists (a i z)).choose_spec.choose_spec

@[simp] theorem toricComplexConjugation_involutive (q : toricComplexPoints) :
    toricComplexConjugation (toricComplexConjugation q) = q := by
  obtain ⟨i, z, rfl⟩ := toricVertex_exists q
  simp

/-- Conjugation is continuous on the actual toric point space. -/
theorem toricComplexConjugation_continuous : Continuous toricComplexConjugation := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨i, z, rfl⟩ := toricVertex_exists q
  let A := toricComplexVertexChart i
  have hS : a i z ∈ A.source := by rw [toricComplexVertexChart_source]; exact mem_range_self z
  have hC : ContinuousAt (fun y => a i (c (A y))) (a i z) :=
    (toricComplexVertexMap_openEmbedding i).continuous.continuousAt.comp
      (complexCoordinateConjugation_continuous.continuousAt.comp (A.continuousAt hS))
  apply hC.congr
  filter_upwards [A.open_source.eventually_mem hS] with y hy
  have hY : a i (A y) = y := A.left_inv hy
  rw [← toricComplexConjugation_vertexMap, hY]

/-- The involutive homeomorphism defined by real conjugation. -/
def toricComplexConjugationHomeomorph : toricComplexPoints ≃ₜ toricComplexPoints where
  toFun := toricComplexConjugation
  invFun := toricComplexConjugation
  left_inv := toricComplexConjugation_involutive
  right_inv := toricComplexConjugation_involutive
  continuous_toFun := toricComplexConjugation_continuous
  continuous_invFun := toricComplexConjugation_continuous

end

end Uniruledness.AbelianCover
