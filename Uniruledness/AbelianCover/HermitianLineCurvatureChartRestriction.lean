import Uniruledness.AbelianCover.HermitianLineDeRhamClass
import Uniruledness.AbelianCover.HolomorphicAtlasChange

/-!
# Restricting the charts used to express a line curvature class
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

variable {M E I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph M E}
  {g : J → J → E → ℂ} (k : I → J)
  (hSource : ∀ i, (c i).source ⊆ (d (k i)).source)
  (hTarget : ∀ i, (c i).target ⊆ (d (k i)).target)
  (hChart : ∀ i, (c i : M → E) = (d (k i) : M → E))
  (hInv : ∀ i, ((c i).symm : E → M) = ((d (k i)).symm : E → M))

/-- A metric on a line in a chart restricts to any smaller chart in
the same coordinates and frame. -/
def ChartHermitianLineMetric.restrictCharts (m : ChartHermitianLineMetric d g) :
    ChartHermitianLineMetric c (fun i j => g (k i) (k j)) where
  density i := m.density (k i)
  smooth i := (m.smooth (k i)).mono (hTarget i)
  positive i x hx := m.positive (k i) x (hTarget i hx)
  transition i j q hi hj := by
    rw [hChart i, hChart j]
    exact m.transition (k i) (k j) q (hSource i hi) (hSource j hj)

include hSource hTarget hInv in
/-- The overlap of restricted coordinate charts lies in the overlap
of the original charts. -/
theorem chartRestriction_overlap_subset (i j : I) :
    ((c i).symm.trans (c j)).source ⊆ ((d (k i)).symm.trans (d (k j))).source := by
  intro x hx
  change x ∈ (c i).target ∧ (c i).symm x ∈ (c j).source at hx
  refine ⟨hTarget i hx.1, ?_⟩
  change (d (k i)).symm x ∈ (d (k j)).source
  rw [← hInv i]
  exact hSource j hx.2

variable (hCC : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hDD : ∀ i j, ∀ x ∈ ((d i).symm.trans (d j)).source, AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (hCD : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source, AnalyticAt ℂ ((c i).symm.trans (d j)) x)
  {s : M → J} (hs : ∀ p, p ∈ (d (s p)).source)
  (hg : ∀ i j, ∀ x ∈ ((d i).symm.trans (d j)).source, AnalyticAt ℂ (g i j) x)
  (hg₀ : ∀ i j, ∀ x ∈ ((d i).symm.trans (d j)).source, g i j x ≠ 0)

include hInv in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Expressing a line curvature class on a restricted chart family
amounts to restricting the metric in its original frames. -/
theorem chartHermitianLineMetric_curvatureClass_restrictCharts
    (m : ChartHermitianLineMetric d g) :
    atlasDeRhamTwo_change hCC hDD hCD hs
        (Submodule.Quotient.mk (chartHermitianLineMetricCurvature d (holomorphicAtlasDerivative d) g hDD
          (fun i j x hx => (hDD i j x hx).differentiableAt.hasFDerivAt) hg hg₀ m)) =
      Submodule.Quotient.mk (chartHermitianLineMetricCurvature c (holomorphicAtlasDerivative c)
        (fun i j => g (k i) (k j)) hCC (fun i j x hx => (hCC i j x hx).differentiableAt.hasFDerivAt)
        (fun i j x hx => hg (k i) (k j) x (chartRestriction_overlap_subset k hSource hTarget hInv i j hx))
        (fun i j x hx => hg₀ (k i) (k j) x (chartRestriction_overlap_subset k hSource hTarget hInv i j hx))
        (m.restrictCharts k hSource hTarget hChart)) := by
  let η := chartHermitianLineMetricCurvature d (holomorphicAtlasDerivative d) g hDD
    (fun i j x hx => (hDD i j x hx).differentiableAt.hasFDerivAt) hg hg₀ m
  change (Submodule.Quotient.mk (closedChartTwoForms_change hCC hDD hCD hs η) :
    AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) = _
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  let P := (c i).symm.trans (d (k i))
  have hP : x ∈ P.source := ⟨hx, hSource i ((c i).map_target hx)⟩
  have hId : (P : E → E) =ᶠ[𝓝 x] id := by
    filter_upwards [(c i).open_target.eventually_mem hx] with y hy
    change d (k i) ((c i).symm y) = y
    rw [← hChart i]
    exact (c i).right_inv hy
  have hNear := atlasChartForm_change_eventuallyEq hDD hCD hs η.property.1 i (k i) x hP
  have hEq : atlasChartForm_change c d s η.val i x = η.val (k i) x := by
    rw [hNear.eq_of_nhds, show P x = x from hId.eq_of_nhds, hId.fderiv_eq, fderiv_id]
    ext v
    rfl
  change atlasChartForm_change c d s η.val i x - η.val (k i) x =
    extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hEq, sub_self, chartForm_extDeriv_zero]

end

end Uniruledness.AbelianCover
