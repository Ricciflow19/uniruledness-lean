import Uniruledness.AbelianCover.PositiveRiemannianCoordinateGluing
import Uniruledness.AbelianCover.CoordinateCollarReflection

/-! Chart compatibility and chart independence of native PSC metrics. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 3200000

variable {I M : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (𝓘(ℝ, I → ℝ)) ∞ M]

private abbrev V := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev NativeMetric (n : ℕ∞ω) :=
  ContMDiffRiemannianMetric (Model I) n (V (I := I)) (TangentSpace (M := M) (Model I))

/-- The metric matrix in a preferred chart, using the real coordinate basis. -/
def riemannianPreferredChartMatrix {n : ℕ∞ω} (g : NativeMetric (I := I) (M := M) n) (p : M) :=
  riemannianMetricCoordinateMatrix g p (ContinuousLinearEquiv.refl ℝ (V (I := I)))

/-- The matrices of one native metric agree under pullback on every
overlap of its preferred charts. -/
theorem riemannianMetricCoordinateMatrix_chartChange {n : ℕ∞ω} (g : NativeMetric (I := I) (M := M) n)
    (p p' q : M) (hq : q ∈ (chartAt (V (I := I)) p).source) (hq' : q ∈ (chartAt (V (I := I)) p').source) :
    coordinateMetricPullback (riemannianPreferredChartMatrix g p') (realCoordinateChartChange p p') (chartAt (V (I := I)) p q) =
      riemannianPreferredChartMatrix g p (chartAt (V (I := I)) p q) := by
  let D := tangentCoordChange (Model I) p p' q
  let x := chartAt (V (I := I)) p q
  let y := chartAt (V (I := I)) p' q
  let F := realCoordinateChartChange (I := I) p p'
  have hF : F x = y := congrArg (chartAt (V (I := I)) p') ((chartAt (V (I := I)) p).left_inv hq)
  have hD : fderiv ℝ F x = D := (realCoordinateChartChange_fderiv p p' q hq hq').fderiv
  have hT (v : V (I := I)) : tangentCoordChange (Model I) p' q q (D v) = tangentCoordChange (Model I) p q q v :=
    tangentCoordChange_comp (by
      rw [extChartAt_source, extChartAt_source, extChartAt_source]
      exact ⟨⟨hq, hq'⟩, mem_chart_source (V (I := I)) q⟩)
  ext i j
  change coordinateMetricPullback (riemannianPreferredChartMatrix g p') F x i j = riemannianPreferredChartMatrix g p x i j
  rw [coordinateMetricPullback_apply (riemannianPreferredChartMatrix g p') F x, hD, hF]
  unfold riemannianPreferredChartMatrix
  rw [riemannianMetricCoordinateMatrix_pair, riemannianMetricCoordinateMatrix_apply]
  change tangentMetricChartForm g p' ((chartAt (V (I := I)) p').symm ((chartAt (V (I := I)) p') q))
      (D (Pi.single i 1)) (D (Pi.single j 1)) =
    tangentMetricChartForm g p ((chartAt (V (I := I)) p).symm ((chartAt (V (I := I)) p) q))
      (Pi.single i 1) (Pi.single j 1)
  rw [(chartAt (V (I := I)) p').left_inv hq', (chartAt (V (I := I)) p).left_inv hq]
  change tangentMetricChartForm g p' q (D (Pi.single i 1)) (D (Pi.single j 1)) =
    tangentMetricChartForm g p q (Pi.single i 1) (Pi.single j 1)
  rw [tangentMetricChartForm_apply g p' q hq', tangentMetricChartForm_apply g p q hq, hT, hT]

/-- Coordinate pullback equality of a native metric holds as an
equality of germs at every chart overlap point. -/
theorem riemannianMetricCoordinateMatrix_chartChange_germ {n : ℕ∞ω} (g : NativeMetric (I := I) (M := M) n)
    (p p' q : M) (hq : q ∈ (chartAt (V (I := I)) p).source) (hq' : q ∈ (chartAt (V (I := I)) p').source) :
    coordinateMetricPullback (riemannianPreferredChartMatrix g p') (realCoordinateChartChange p p') =ᶠ[𝓝 (chartAt (V (I := I)) p q)]
      riemannianPreferredChartMatrix g p := by
  let c := chartAt (V (I := I)) p
  let c' := chartAt (V (I := I)) p'
  let x := c q
  have hx : x ∈ c.target := c.map_source hq
  have hInv : ContinuousAt c.symm x := (c.continuousOn_symm x hx).continuousAt (c.open_target.mem_nhds hx)
  have hMem : c.symm x ∈ c'.source := c.left_inv hq ▸ hq'
  filter_upwards [c.open_target.eventually_mem hx, hInv.eventually (c'.open_source.eventually_mem hMem)] with y hy hy'
  have h := riemannianMetricCoordinateMatrix_chartChange g p p' (c.symm y) (c.map_target hy) hy'
  simpa only [show chartAt (V (I := I)) p (c.symm y) = y from c.right_inv hy] using h

/-- A native smooth metric that has positive scalar curvature in one
chart at a point has positive scalar curvature in every chart there. -/
theorem riemannianMetricCoordinateMatrix_positive_chart_independent
    (g : NativeMetric (I := I) (M := M) ∞) (p p' q : M)
    (hq : q ∈ (chartAt (V (I := I)) p).source) (hq' : q ∈ (chartAt (V (I := I)) p').source)
    (h : positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix g p) (chartAt (V (I := I)) p q)) :
    positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix g p') (chartAt (V (I := I)) p' q) := by
  let c := chartAt (V (I := I)) p
  let c' := chartAt (V (I := I)) p'
  let x := c' q
  let F := realCoordinateChartChange (I := I) p' p
  have hFx : F x = c q := congrArg c (c'.left_inv hq')
  have hInv := ((contMDiffOn_chart_symm (I := Model I) (n := ∞) (x := p') x (c'.map_source hq')).contMDiffAt
    (c'.open_target.mem_nhds (c'.map_source hq')))
  have hChart := ((contMDiffOn_chart (I := Model I) (n := ∞) (x := p) q hq).contMDiffAt (c.open_source.mem_nhds hq))
  have hF : ContDiffAt ℝ ∞ F x := by
    have hChart' : ContMDiffAt (Model I) (Model I) ∞ c (c'.symm x) := (c'.left_inv hq').symm ▸ hChart
    exact contMDiffAt_iff_contDiffAt.mp (hChart'.comp x hInv)
  have hEq := riemannianMetricCoordinateMatrix_chartChange g p' p q hq' hq
  have hPD := riemannianMetricCoordinateMatrix_posDef g p' (ContinuousLinearEquiv.refl ℝ (V (I := I))) x (c'.map_source hq')
  have hDet : IsUnit (coordinateMetricPullback (riemannianPreferredChartMatrix g p) F x).det :=
    hEq.symm ▸ (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_equiv_of_coordinateMetricPullback_isUnit_det
    (riemannianPreferredChartMatrix g p) F x rfl (hF.differentiableAt (by simp)) hDet
  have hNear : ∀ᶠ y in 𝓝 (F x), y ∈ c.target := hFx.symm ▸ c.open_target.eventually_mem (c.map_source hq)
  have hSymm : ∀ᶠ y in 𝓝 (F x), ∀ i j, riemannianPreferredChartMatrix g p y i j = riemannianPreferredChartMatrix g p y j i :=
    hNear.mono fun y hy i j => by
      have hPy := riemannianMetricCoordinateMatrix_posDef g p (ContinuousLinearEquiv.refl ℝ (V (I := I))) y hy
      simpa only [riemannianPreferredChartMatrix, Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hPy.isHermitian.eq j) i
  have hPull := positiveSmoothCoordinateMetricAt_pullback (riemannianPreferredChartMatrix g p) F x L hL hF (hFx.symm ▸ h) hSymm
  exact (positiveSmoothCoordinateMetricAt_congr (riemannianMetricCoordinateMatrix_chartChange_germ g p' p q hq' hq)).mp hPull

end

end Uniruledness.AbelianCover
