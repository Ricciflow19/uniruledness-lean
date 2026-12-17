import Uniruledness.AbelianCover.RiemannianCoordinateMetric
import Uniruledness.AbelianCover.PositiveScalarCurvatureChartGluing

/-! Restriction of native Riemannian metrics to open submanifolds. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

private abbrev NativeMetric (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace (M := M) 𝓘(ℝ, E))

private theorem realTangentCoordChange_opens
    (U : Opens M) (p q r : U) (hr : r ∈ (chartAt E p).source) :
    tangentCoordChange 𝓘(ℝ, E) p q r = tangentCoordChange 𝓘(ℝ, E) p.1 q.1 r.1 := by
  have he : (chartAt E q) ∘ (chartAt E p).symm =ᶠ[𝓝 (chartAt E p r)]
      (chartAt E q.1) ∘ (chartAt E p.1).symm := by
    filter_upwards [(chartAt E p).open_target.eventually_mem ((chartAt E p).map_source hr)] with y hy
    change chartAt E q.1 ((chartAt E p).symm y).1 = chartAt E q.1 ((chartAt E p.1).symm y)
    exact congrArg (chartAt E q.1) ((chartAt E p.1).subtypeRestr_symm_apply ⟨p⟩ hy)
  have hp : chartAt E p r = chartAt E p.1 r.1 := rfl
  simpa only [tangentCoordChange_def, (𝓘(ℝ, E)).range_eq_univ, fderivWithin_univ, extChartAt_coe,
    extChartAt_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, range_id, ← hp] using he.fderiv_eq (𝕜 := ℝ)

private theorem openSubsetMetricSection_chartForm
    (U : Opens M) (g : NativeMetric M) (p q : U) (hq : q ∈ (chartAt E p).source) :
    (trivializationAt (Form E) (fun x : U => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
      p ⟨q, g.inner q.1⟩).2 = tangentMetricChartForm g p.1 q.1 := by
  let t := trivializationAt E (TangentSpace (M := U) 𝓘(ℝ, E)) p
  have ht : q ∈ t.baseSet := hq
  have hTriv : q ∈ (trivializationAt ℝ (Bundle.Trivial U ℝ) p).baseSet := by
    change q ∈ (univ : Set U)
    trivial
  have hSymm (z : E) : t.symm q z = tangentCoordChange 𝓘(ℝ, E) p q q z := by
    rw [← Bundle.Trivialization.symmL_apply (R := ℝ) t ht,
      TangentBundle.symmL_trivializationAt_eq_core ht]
    rfl
  have hq' : q.1 ∈ (chartAt E p.1).source := by
    rwa [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hq
  ext v w
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ ht ht hTriv, hSymm, hSymm,
    realTangentCoordChange_opens U p q q hq, tangentMetricChartForm_apply g p.1 q.1 hq']
  simp only [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hTriv]
  rfl

/-- Restrict the actual Riemannian metric to an open submanifold. -/
def openSubsetRiemannianMetric (U : Opens M) (g : NativeMetric (E := E) M) : NativeMetric (E := E) U where
  inner q := g.inner q.1
  symm q := g.symm q.1
  pos q := g.pos q.1
  isVonNBounded q := g.isVonNBounded q.1
  contMDiff p := by
    apply (contMDiffAt_section_iff p).mpr
    have hBase : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Form E) ∞ (tangentMetricChartForm g p.1) p.1 :=
      (contMDiffAt_section_iff p.1).mp (g.contMDiff p.1)
    have hPull := hBase.comp p (contMDiff_subtype_val (U := U) p)
    apply hPull.congr_of_eventuallyEq
    filter_upwards [(chartAt E p).open_source.eventually_mem (mem_chart_source E p)] with q hq
    exact openSubsetMetricSection_chartForm U g p q hq

/-- Restricting a native metric to an open submanifold leaves its matrix
unchanged in the restricted coordinate chart. -/
theorem openSubsetRiemannianMetric_coordinateMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (U : Opens M) (g : NativeMetric M) (p : U) (e : (I → ℝ) ≃L[ℝ] E) (x : I → ℝ)
    (hx : e x ∈ (chartAt E p).target) :
    riemannianMetricCoordinateMatrix (openSubsetRiemannianMetric U g) p e x =
      riemannianMetricCoordinateMatrix g p.1 e x := by
  let q := (chartAt E p).symm (e x)
  have hq : q ∈ (chartAt E p).source := (chartAt E p).map_target hx
  have hq' : q.1 = (chartAt E p.1).symm (e x) :=
    (chartAt E p.1).subtypeRestr_symm_apply ⟨p⟩ hx
  have hForm : tangentMetricChartForm (openSubsetRiemannianMetric U g) p q =
      tangentMetricChartForm g p.1 q.1 := openSubsetMetricSection_chartForm U g p q hq
  ext i j
  rw [riemannianMetricCoordinateMatrix_apply, riemannianMetricCoordinateMatrix_apply]
  change tangentMetricChartForm (openSubsetRiemannianMetric U g) p q _ _ = _
  rw [hForm, hq']

/-- The coordinate coefficients of the restricted metric agree on a
whole neighborhood, so curvature computations restrict as well. -/
theorem openSubsetRiemannianMetric_coordinateMatrix_germ {I : Type*} [Fintype I] [DecidableEq I]
    (U : Opens M) (g : NativeMetric M) (p : U) (e : (I → ℝ) ≃L[ℝ] E) (x : I → ℝ)
    (hx : e x ∈ (chartAt E p).target) :
    riemannianMetricCoordinateMatrix (openSubsetRiemannianMetric U g) p e =ᶠ[𝓝 x]
      riemannianMetricCoordinateMatrix g p.1 e := by
  filter_upwards [e.continuous.continuousAt.eventually ((chartAt E p).open_target.eventually_mem hx)] with y hy
  exact openSubsetRiemannianMetric_coordinateMatrix U g p e y hy

/-- Open restriction preserves positive scalar curvature in the induced
chart and basis. -/
theorem openSubsetRiemannianMetric_positiveSmoothAt {I : Type*} [Fintype I] [DecidableEq I]
    (U : Opens M) (g : NativeMetric M) (p : U) (e : (I → ℝ) ≃L[ℝ] E) (x : I → ℝ)
    (hx : e x ∈ (chartAt E p).target)
    (hg : positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix g p.1 e) x) :
    positiveSmoothCoordinateMetricAt (riemannianMetricCoordinateMatrix (openSubsetRiemannianMetric U g) p e) x :=
  (positiveSmoothCoordinateMetricAt_congr
    (openSubsetRiemannianMetric_coordinateMatrix_germ U g p e x hx)).mpr hg

end

end Uniruledness.AbelianCover
