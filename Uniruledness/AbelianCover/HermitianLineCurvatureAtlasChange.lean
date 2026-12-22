import Uniruledness.AbelianCover.HermitianLineDeRhamClass
import Uniruledness.AbelianCover.HolomorphicAtlasChange

/-!
# Curvature of a common Hermitian metric in different holomorphic atlases
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {M E I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [CompleteSpace E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph M E}
  {g : I → I → E → ℂ} {g' : J → J → E → ℂ} {G : I → J → E → ℂ}
  {s : M → J}
  (hC : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hD : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (hCD : ∀ i j x, x ∈ ((c i).symm.trans (d j)).source → AnalyticAt ℂ ((c i).symm.trans (d j)) x)
  (hs : ∀ p, p ∈ (d (s p)).source)
  (hg : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ (g i j) x)
  (hg₀ : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → g i j x ≠ 0)
  (hg' : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ (g' i j) x)
  (hg'₀ : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → g' i j x ≠ 0)
  (hG : ∀ i j x, x ∈ ((c i).symm.trans (d j)).source → AnalyticAt ℂ (G i j) x)
  (hG₀ : ∀ i j x, x ∈ ((c i).symm.trans (d j)).source → G i j x ≠ 0)
  (m : ChartHermitianLineMetric c g) (n : ChartHermitianLineMetric d g')
  (hMetric : ∀ i j p, p ∈ (c i).source → p ∈ (d j).source →
    m.density i (c i p) = n.density j (d j p) * Complex.normSq (G i j (c i p)))

include hMetric hG hG₀ in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic mixed change of frames preserves the curvature class
under the corresponding change of atlas. -/
theorem chartHermitianLineMetric_curvatureClass_changeAtlas :
    let ωc := chartHermitianLineMetricCurvature c (holomorphicAtlasDerivative c) g hC
      (fun i j x hx => (hC i j x hx).differentiableAt.hasFDerivAt) hg hg₀ m
    let ωd := chartHermitianLineMetricCurvature d (holomorphicAtlasDerivative d) g' hD
      (fun i j x hx => (hD i j x hx).differentiableAt.hasFDerivAt) hg' hg'₀ n
    atlasDeRhamTwo_change hC hD hCD hs (Submodule.Quotient.mk ωd) = Submodule.Quotient.mk ωc := by
  let ωc := chartHermitianLineMetricCurvature c (holomorphicAtlasDerivative c) g hC
    (fun i j x hx => (hC i j x hx).differentiableAt.hasFDerivAt) hg hg₀ m
  let ωd := chartHermitianLineMetricCurvature d (holomorphicAtlasDerivative d) g' hD
    (fun i j x hx => (hD i j x hx).differentiableAt.hasFDerivAt) hg' hg'₀ n
  change Submodule.Quotient.mk (closedChartTwoForms_change hC hD hCD hs ωd) = Submodule.Quotient.mk ωc
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  let j := s ((c i).symm x)
  let T := (c i).symm.trans (d j)
  have hT : x ∈ T.source := ⟨hx, hs _⟩
  have hx' : T x ∈ (d j).target := (T.map_source hT).1
  have hFrame : m.density i =ᶠ[𝓝 x] fun y => n.density j (T y) * Complex.normSq (G i j y) := by
    filter_upwards [T.open_source.eventually_mem hT] with y hy
    have h := hMetric i j ((c i).symm y) ((c i).map_target hy.1) hy.2
    rwa [(c i).right_inv hy.1] at h
  have hN := ((n.smooth j).contDiffAt ((d j).open_target.mem_nhds hx')).of_le
    (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hCurv := hermitianLineCurvature_pullback (hCD i j x hT) hN (n.positive j (T x) hx')
    (hG i j x hT) (hG₀ i j x hT) hFrame
  change (hermitianLineCurvature (n.density j) (T x)).compContinuousLinearMap (fderiv ℝ (T : E → E) x) -
    hermitianLineCurvature (m.density i) x = extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hCurv, sub_self, chartForm_extDeriv_zero]

end

end Uniruledness.AbelianCover
