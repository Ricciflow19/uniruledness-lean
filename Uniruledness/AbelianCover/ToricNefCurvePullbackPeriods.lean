import Uniruledness.AbelianCover.ToricNefBasisKahlerClasses
import Uniruledness.AbelianCover.HolomorphicAtlasFormPullback
import Uniruledness.AbelianCover.ComplexCurveDeRhamIntegral
import Uniruledness.AbelianCover.ToricAnalyticCechCover

/-!
# Nonnegative toric nef degrees on compact holomorphic curves
-/

namespace Uniruledness.AbelianCover

open Set MeasureTheory TopologicalSpace Uniruledness.AppendixA
open scoped BigOperators ContDiff

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev C := toricComplexVertexChart
private abbrev A (i j : MaximalChart) (x : V) := fderiv ℂ ((C i).symm.trans (C j)) x

private theorem exists_vertex (q : toricComplexPoints) : ∃ j : MaximalChart, q ∈ (C j).source := by
  have h : q ∈ iSup toricAnalyticVertexOpen := by rw [toricAnalyticVertexOpen_iSup]; trivial
  exact Opens.mem_iSup.mp h

private def selectVertex (q : toricComplexPoints) : MaximalChart := (exists_vertex q).choose

private theorem selectVertex_mem (q : toricComplexPoints) : q ∈ (C (selectVertex q)).source :=
  (exists_vertex q).choose_spec

private theorem targetTransition (i j : MaximalChart) (x : V) (hx : x ∈ ((C i).symm.trans (C j)).source) :
    AnalyticAt ℂ ((C i).symm.trans (C j)) x := toricComplexVertexChart_transition_analyticAt i j x hx

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each normalized basis Chern form is semipositive on every complex
line, including a tangent vector on which the corresponding projective
linear system has zero derivative. -/
theorem toricNefBasisChernForm_complexLine_nonneg (k : Fin 3) (i : MaximalChart) (x u : V) :
    0 ≤ (toricNefBasisChernForm k).val i x ![u,Complex.I • u] := by
  change 0 ≤ (1 / (4 * Real.pi)) * (toricNefBasisForm k).val i x ![u,Complex.I • u]
  rw [toricNefBasisForm_val]
  exact mul_nonneg (by positivity) (toricNefLocalCurvature_complexLine_nonneg k i x u)

variable {M I : Type*} [TopologicalSpace M] [CompactSpace M] [Fintype I]
  (c : I → OpenPartialHomeomorph M ℂ) (p : I → M → ℝ)
  (hSupp : ∀ i, tsupport (p i) ⊆ (c i).source)
  (hSmooth : ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target)
  (hOne : ∀ q, ∑ i, p i q = 1)
  (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  {φ : M → toricComplexPoints} (hφ : HolomorphicAtlasMap c C φ)

private abbrev B (i j : I) (x : ℂ) := fderiv ℂ ((c i).symm.trans (c j)) x

/-- Pullback followed by integration over a compact holomorphic curve
is a real-linear functional on actual toric de Rham classes. -/
def toricHolomorphicCurvePeriod : AtlasDeRhamTwo C A →ₗ[ℝ] ℝ :=
  (complexCurveDeRhamIntegral c p hSupp hSmooth hOne hTrans).comp
    (HolomorphicAtlasMap.deRhamTwoPullback hφ hTrans targetTransition selectVertex_mem)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every compact holomorphic curve mapping into the toric seed has
nonnegative periods against the three actual nef Cartier classes. No
immersion hypothesis is needed, so ramification and constant maps are allowed. -/
theorem toricHolomorphicCurvePeriod_nef_nonneg (hNonneg : ∀ i q, 0 ≤ p i q) (k : Fin 3) :
    0 ≤ toricHolomorphicCurvePeriod c p hSupp hSmooth hOne hTrans hφ (toricNefBasisChernClass k) := by
  let η := HolomorphicAtlasMap.closedChartTwoFormsPullback hφ hTrans targetTransition selectVertex_mem
    (toricNefBasisChernForm k)
  change 0 ≤ complexCurveDeRhamIntegral c p hSupp hSmooth hOne hTrans (Submodule.Quotient.mk η)
  rw [complexCurveDeRhamIntegral_mk]
  apply Finset.sum_nonneg
  intro i _
  apply setIntegral_nonneg (c i).open_target.measurableSet
  intro x hx
  apply mul_nonneg (hNonneg i _)
  let j := selectVertex (φ ((c i).symm x))
  let F := C j ∘ φ ∘ (c i).symm
  let L := fderiv ℂ F x
  have hj : φ ((c i).symm x) ∈ (C j).source := selectVertex_mem _
  have hD : fderiv ℝ F x = L.restrictScalars ℝ :=
    (hφ.analyticAt i j x hx hj).differentiableAt.fderiv_restrictScalars ℝ
  change 0 ≤ ((toricNefBasisChernForm k).val j (F x)).compContinuousLinearMap
    (fderiv ℝ F x) Complex.basisOneI
  rw [Complex.coe_basisOneI,hD]
  have hV : (fun t : Fin 2 => L (![1,Complex.I] t)) = ![L 1,Complex.I • L 1] := by
    funext t
    fin_cases t
    · rfl
    · change L Complex.I = Complex.I • L 1
      simpa only [smul_eq_mul,mul_one] using L.map_smul Complex.I (1 : ℂ)
  change 0 ≤ (toricNefBasisChernForm k).val j (F x) (fun t : Fin 2 => L (![1,Complex.I] t))
  rw [hV]
  exact toricNefBasisChernForm_complexLine_nonneg k j (F x) (L 1)

end
end Uniruledness.AbelianCover
