import Uniruledness.AbelianCover.ToricNefBasisLocalCurvature
import Uniruledness.AbelianCover.ToricComplexCartierCocycle
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# The global nef basis metrics on the actual toric complex threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry ContinuousAlternatingMap Filter Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev C := toricComplexVertexChart
private abbrev A (i j : MaximalChart) (z : V) := fderiv ℂ ((C i).symm.trans (C j)) z

private def localCharacter (k : Fin 3) (i : MaximalChart) (j : ToricNefSectionIndex k) : characterMonoid (chartFacets i) :=
  ⟨toricNefWeight k j + divisorLocalCharacter (toricNefBasisDivisor k) i,by
    intro a ha
    rw [map_add,divisorLocalCharacter_pairing _ i ha]
    simpa only [add_comm] using j.property a⟩

/-- The local polynomial section is represented by the actual regular
monomial in the affine coordinate ring. -/
def toricNefLocalRingSection (k : Fin 3) (i : MaximalChart) (j : ToricNefSectionIndex k) :
    ChartRing ℂ (chartFacets i) := AddMonoidAlgebra.single (localCharacter k i j) 1

set_option maxHeartbeats 3000000 in
private theorem toricNefLocalRingSection_eval (k : Fin 3) (i : MaximalChart) (j : ToricNefSectionIndex k) (z : V) :
    toricComplexChartEvaluation i z (toricNefLocalRingSection k i j) = toricNefLocalSections k i z j := by
  unfold toricNefLocalRingSection
  change MvPolynomial.aeval z (maximalChartRingEquiv ℂ i (AddMonoidAlgebra.single (localCharacter k i j) 1)) = _
  rw [maximalChartRingEquiv_single,MvPolynomial.aeval_monomial,Algebra.algebraMap_self_apply,one_mul,
    Finsupp.prod_fintype _ _ (fun r => pow_zero (z r))]
  rfl

set_option maxHeartbeats 4000000 in
private theorem toricNefLocalRingSection_transition (k : Fin 3) (i j : MaximalChart) (t : ToricNefSectionIndex k) :
    restrictChartRing ℂ Finset.inter_subset_left (toricNefLocalRingSection k i t) =
      ((divisorUnitCocycle ℂ (toricNefBasisDivisor k)).unit i j : ChartRing ℂ (chartOverlap i j)) *
        restrictChartRing ℂ Finset.inter_subset_right (toricNefLocalRingSection k j t) := by
  let d := toricNefBasisDivisor k
  apply sectionOnTorus_injective ℂ d i (chartOverlap i j)
  rw [sectionOnTorus_restrict]
  change sectionOnTorus ℂ d i (chartFacets i) (toricNefLocalRingSection k i t) =
    sectionOnTorus ℂ d i (chartOverlap i j)
      ((divisorTransition ℂ d (i := i) (j := j) Finset.inter_subset_left Finset.inter_subset_right : ChartRing ℂ (chartOverlap i j)) *
        restrictChartRing ℂ Finset.inter_subset_right (toricNefLocalRingSection k j t))
  rw [sectionOnTorus_transition,sectionOnTorus_restrict]
  rw [toricNefLocalRingSection,toricNefLocalRingSection,sectionOnTorus_single,sectionOnTorus_single]
  congr 1
  change (toricNefWeight k t + divisorLocalCharacter d i) - divisorLocalCharacter d i =
    (toricNefWeight k t + divisorLocalCharacter d j) - divisorLocalCharacter d j
  abel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The vectors of section values in two chart frames differ by exactly
the evaluated Cartier unit of the actual divisor line. -/
theorem toricNefLocalSections_transition (k : Fin 3) (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricNefLocalSections k i z = (toricComplexDivisorFrameChange (toricNefBasisDivisor k) i j z)⁻¹ • toricNefLocalSections k j w ∧
      toricComplexDivisorFrameChange (toricNefBasisDivisor k) i j z ≠ 0 := by
  obtain ⟨e,heI,heJ⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  let u := (divisorUnitCocycle ℂ (toricNefBasisDivisor k)).unit i j
  have hU : e u ≠ 0 := (u.isUnit.map e).ne_zero
  have hFrame := (toricComplexDivisorFrameChange_eq_evaluation (toricNefBasisDivisor k) i j z e heI).2
  refine ⟨?_, by rw [hFrame]; exact inv_ne_zero hU⟩
  funext t
  have hT := congrArg e (toricNefLocalRingSection_transition k i j t)
  rw [_root_.map_mul] at hT
  have hI := DFunLike.congr_fun heI (toricNefLocalRingSection k i t)
  have hJ := DFunLike.congr_fun heJ (toricNefLocalRingSection k j t)
  change e (restrictChartRing ℂ Finset.inter_subset_left (toricNefLocalRingSection k i t)) =
    toricComplexChartEvaluation i z (toricNefLocalRingSection k i t) at hI
  change e (restrictChartRing ℂ Finset.inter_subset_right (toricNefLocalRingSection k j t)) =
    toricComplexChartEvaluation j w (toricNefLocalRingSection k j t) at hJ
  rw [hI,hJ,toricNefLocalRingSection_eval,toricNefLocalRingSection_eval] at hT
  change toricNefLocalSections k i z t = (toricComplexDivisorFrameChange (toricNefBasisDivisor k) i j z)⁻¹ *
    toricNefLocalSections k j w t
  rw [hFrame,inv_inv]
  exact hT

private theorem chart_overlap_points (i j : MaximalChart) (p : toricComplexPoints)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source) :
    toricComplexVertexMap i (C i p) = toricComplexVertexMap j (C j p) := by
  change (C i).symm (C i p) = (C j).symm (C j p)
  rw [(C i).left_inv hi,(C j).left_inv hj]

set_option maxHeartbeats 4000000 in
/-- The reciprocal of the squared global-section norm defines a
Hermitian metric on each of the three actual toric basis line bundles. -/
def toricNefBasisMetric (k : Fin 3) : ChartHermitianLineMetric C (toricComplexDivisorFrameChange (toricNefBasisDivisor k)) where
  density i z := (toricNefLocalDensity k i z)⁻¹
  smooth i := (toricNefLocalDensity_smooth k i).contDiffOn.inv (fun z _ => (toricNefLocalDensity_pos k i z).ne')
  positive i z _ := inv_pos.mpr (toricNefLocalDensity_pos k i z)
  transition i j p hi hj := by
    let z := C i p
    let w := C j p
    let g := toricComplexDivisorFrameChange (toricNefBasisDivisor k) i j z
    obtain ⟨hScale,hg⟩ := toricNefLocalSections_transition k i j z w (chart_overlap_points i j p hi hj)
    have hNorm : toricNefLocalDensity k i z = (Complex.normSq g)⁻¹ * toricNefLocalDensity k j w := by
      unfold toricNefLocalDensity
      rw [hScale,projectiveHomogeneousNormSq_smul,Complex.normSq_inv]
    change (toricNefLocalDensity k i z)⁻¹ = (toricNefLocalDensity k j w)⁻¹ * Complex.normSq g
    rw [hNorm, mul_inv_rev, inv_inv]

private theorem toricNefBasisFrame_analyticAt_ne_zero (k : Fin 3) (i j : MaximalChart) (z : V)
    (hz : z ∈ ((C i).symm.trans (C j)).source) :
    AnalyticAt ℂ (toricComplexDivisorFrameChange (toricNefBasisDivisor k) i j) z ∧
      toricComplexDivisorFrameChange (toricNefBasisDivisor k) i j z ≠ 0 := by
  let p := (C i).symm z
  have hi : p ∈ (C i).source := (C i).map_target hz.1
  have hj : p ∈ (C j).source := hz.2
  have h := chart_overlap_points i j p hi hj
  rw [(C i).right_inv hz.1] at h
  obtain ⟨e,heI,_⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z (C j p) h
  obtain ⟨ha,he⟩ := toricComplexDivisorFrameChange_eq_evaluation (toricNefBasisDivisor k) i j z e heI
  exact ⟨ha,by rw [he]; exact inv_ne_zero (((divisorUnitCocycle ℂ (toricNefBasisDivisor k)).unit i j).isUnit.map e).ne_zero⟩

private theorem chartTransition_analyticAt (i j : MaximalChart) (z : V)
    (hz : z ∈ ((C i).symm.trans (C j)).source) : AnalyticAt ℂ ((C i).symm.trans (C j)) z :=
  toricComplexVertexChart_transition_analyticAt i j z hz

/-- The negative curvature representatives of the integral Cartier
basis line metrics, with the common Chern normalization factored out. -/
def toricNefBasisForm (k : Fin 3) : closedChartTwoForms C A :=
  -chartHermitianLineMetricCurvature C A (toricComplexDivisorFrameChange (toricNefBasisDivisor k))
    chartTransition_analyticAt (fun i j x hx => (chartTransition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (toricNefBasisFrame_analyticAt_ne_zero k i j x hx).1)
    (fun i j x hx => (toricNefBasisFrame_analyticAt_ne_zero k i j x hx).2) (toricNefBasisMetric k)

/-- Its local value is the positive semidefinite projective curvature. -/
theorem toricNefBasisForm_val (k : Fin 3) (i : MaximalChart) (z : V) :
    (toricNefBasisForm k).val i z = hermitianLineCurvature (toricNefLocalDensity k i) z := by
  change -hermitianLineCurvature (fun w => (toricNefLocalDensity k i w)⁻¹) z = _
  have hSmooth : ContDiffAt ℝ 2 (toricNefLocalDensity k i) z :=
    (toricNefLocalDensity_smooth k i).contDiffAt.of_le (by simp)
  have h := hermitianLineCurvature_zpow hSmooth (toricNefLocalDensity_pos k i z) (-1)
  rw [show (fun w => (toricNefLocalDensity k i w)⁻¹) = (fun w => toricNefLocalDensity k i w ^ (-1 : ℤ)) by funext w; simp] 
  rw [h,Int.cast_neg,Int.cast_one]
  ext v
  simp only [ContinuousAlternatingMap.neg_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,neg_mul,one_mul,neg_neg]

/-- All the basis curvature representatives have type (1,1). -/
theorem toricNefBasisForm_mem_realOneOne (k : Fin 3) : toricNefBasisForm k ∈ realOneOneChartForms C A := by
  intro i x hx u v
  change (toricNefBasisForm k).val i x ![Complex.I • u,Complex.I • v] = (toricNefBasisForm k).val i x ![u,v]
  rw [toricNefBasisForm_val]
  have hLog : ContDiffAt ℝ 2 (fun w => Real.log (toricNefLocalDensity k i w)) x :=
    (toricNefLocalDensity_smooth k i).contDiffAt.of_le (by simp) |>.log (toricNefLocalDensity_pos k i x).ne'
  exact extDeriv_complexPotentialOneForm_complexStructure_invariant hLog u v

end
end Uniruledness.AbelianCover
