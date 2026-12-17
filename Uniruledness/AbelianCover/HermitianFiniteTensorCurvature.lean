import Uniruledness.AbelianCover.HermitianLineCurvatureClassTensor
import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization

/-!
# Curvature of a finite tensor product of Hermitian lines
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators ContDiff

noncomputable section

variable {M E I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The product of finitely many Hermitian metrics in their local frames. -/
def ChartHermitianLineMetric.finsetTensor {c : I → OpenPartialHomeomorph M E} {g : J → I → I → E → ℂ}
    (m : ∀ j, ChartHermitianLineMetric c (g j)) (s : Finset J) :
    ChartHermitianLineMetric c (fun i j x => ∏ k ∈ s, g k i j x) where
  density i x := ∏ k ∈ s, (m k).density i x
  smooth i := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
    | insert k s hk hs =>
      simpa only [Finset.prod_insert hk] using ((m k).smooth i).mul hs
  positive i x hx := Finset.prod_pos fun k _ => (m k).positive i x hx
  transition i j x hi hj := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (m k).transition i j x hi hj

/-- The tensor product section has local coefficient the product of
the coefficients of its factors. -/
def ChartHolomorphicLineSection.finsetTensor {c : I → OpenPartialHomeomorph M E}
    {g : J → I → I → E → ℂ} (u : ∀ j, ChartHolomorphicLineSection c (g j)) (s : Finset J) :
    ChartHolomorphicLineSection c (fun i j x => ∏ k ∈ s, g k i j x) where
  coefficient i x := ∏ k ∈ s, (u k).coefficient i x
  analyticAt i x hx := s.analyticAt_fun_prod fun k _ => (u k).analyticAt i x hx
  transition i j x hi hj := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (u k).transition i j x hi hj

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pointwise Hermitian curvature adds under multiplication of
finitely many positive densities. -/
theorem hermitianLineCurvature_finset_prod {f : J → E → ℝ} {x : E}
    (hf : ∀ k, ContDiffAt ℝ 2 (f k) x) (hPos : ∀ k, 0 < f k x) (s : Finset J) :
    hermitianLineCurvature (fun y => ∏ k ∈ s, f k y) x = ∑ k ∈ s, hermitianLineCurvature (f k) x := by
  classical
  have hSmooth (t : Finset J) : ContDiffAt ℝ 2 (fun y => ∏ k ∈ t, f k y) x := by
    induction t using Finset.induction_on with
    | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
    | insert k t hk ht =>
      simpa only [Finset.prod_insert hk] using (hf k).mul ht
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty, zpow_zero, Int.cast_zero, zero_smul] using
      hermitianLineCurvature_zpow (m := fun _ : E => 1) (x := x) contDiffAt_const zero_lt_one 0
  | insert k s hk hs =>
    simp only [Finset.prod_insert hk, Finset.sum_insert hk]
    rw [hermitianLineCurvature_mul (hf k) (hSmooth s) (hPos k) (Finset.prod_pos fun j _ => hPos j), hs]

section Class

variable (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) (g : J → I → I → E → ℂ)
  (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hA : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
  (hg : ∀ k i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g k i j) x)
  (hg₀ : ∀ k i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g k i j x ≠ 0)
  (m : ∀ k, ChartHermitianLineMetric c (g k))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real curvature class of a finite tensor product of holomorphic
lines equals the sum of the curvature classes of the factors. -/
theorem chartHermitianLineMetric_curvatureClass_finsetTensor (s : Finset J)
    (hG : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source,
      AnalyticAt ℂ (fun y => ∏ k ∈ s, g k i j y) x)
    (hG₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, (∏ k ∈ s, g k i j x) ≠ 0) :
    (Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A (fun i j x => ∏ k ∈ s, g k i j x) hT hA
      hG hG₀ (ChartHermitianLineMetric.finsetTensor (c := c) (g := g) m s)) : AtlasDeRhamTwo c A) =
      ∑ k ∈ s, Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A (g k) hT hA (hg k) (hg₀ k) (m k)) := by
  let R (k : J) := chartHermitianLineMetricCurvature c A (g k) hT hA (hg k) (hg₀ k) (m k)
  let P := chartHermitianLineMetricCurvature c A (fun i j x => ∏ k ∈ s, g k i j x) hT hA hG hG₀
    (ChartHermitianLineMetric.finsetTensor (c := c) (g := g) m s)
  let L : closedChartTwoForms c A →ₗ[ℝ] AtlasDeRhamTwo c A :=
    Submodule.mkQ (R := ℝ) (M := ↥(closedChartTwoForms c A)) (exactChartTwoForms c A)
  have hMap := _root_.map_sum L R s
  change (Submodule.Quotient.mk (∑ k ∈ s, R k) : AtlasDeRhamTwo c A) =
      ∑ k ∈ s, Submodule.Quotient.mk (R k) at hMap
  change (Submodule.Quotient.mk P : AtlasDeRhamTwo c A) = ∑ k ∈ s, Submodule.Quotient.mk (R k)
  rw [← hMap, atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  have hU := (c i).open_target.mem_nhds hx
  have hSmooth (k : J) : ContDiffAt ℝ 2 ((m k).density i) x :=
    (((m k).smooth i).contDiffAt hU).of_le (by simp)
  have hCurv := hermitianLineCurvature_finset_prod hSmooth (fun k => (m k).positive i x hx) s
  change hermitianLineCurvature (fun y => ∏ k ∈ s, (m k).density i y) x -
    (∑ k ∈ s, R k).val i x = extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) x
  simp only [Submodule.coe_sum, Finset.sum_apply, R, chartHermitianLineMetricCurvature]
  rw [hCurv, sub_self, chartForm_extDeriv_zero]

end Class

end

end Uniruledness.AbelianCover
