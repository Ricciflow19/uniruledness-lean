import Uniruledness.AbelianCover.CoordinateMetricBilinearForm
import Uniruledness.AbelianCover.RiemannianCoordinateMetric
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Smooth conformal changes on the native tangent bundle. -/

namespace Uniruledness.AbelianCover

open Bornology Bundle Matrix Set
open scoped ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev NativeMetric := ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
  (TangentSpace (M := M) 𝓘(ℝ, E))

/-- Multiplying by a positive smooth function gives a smooth Riemannian
metric on the same native tangent bundle. -/
def conformalRiemannianMetric (g : NativeMetric (E := E) (M := M)) (w : M → ℝ)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w) (hPos : ∀ p, 0 < w p) : NativeMetric (E := E) (M := M) where
  inner p := w p • g.inner p
  symm p v u := by
    simp only [smul_apply, smul_eq_mul, g.symm p v u]
  pos p v hv := by
    simp only [smul_apply, smul_eq_mul]
    exact mul_pos (hPos p) (g.pos p v hv)
  isVonNBounded p := by
    let Q : E →L[ℝ] E →L[ℝ] ℝ := w p • g.inner p
    change IsVonNBounded ℝ {v : E | Q v v < 1}
    apply isVonNBounded_of_positiveBilinearForm Q
    intro v hv
    exact mul_pos (hPos p) (g.pos p v hv)
  contMDiff p := (hw p).smul_section (g.contMDiff p)

/-- Conformal rescaling commutes with reading the metric matrix in a
coordinate chart. -/
theorem conformalRiemannianMetric_coordinateMatrix {J : Type*} [Fintype J] [DecidableEq J]
    (g : NativeMetric (E := E) (M := M)) (w : M → ℝ)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w) (hPos : ∀ p, 0 < w p)
    (p : M) (e : (J → ℝ) ≃L[ℝ] E) (x : J → ℝ) (hx : e x ∈ (chartAt E p).target) :
    riemannianMetricCoordinateMatrix (conformalRiemannianMetric g w hw hPos) p e x =
      w ((chartAt E p).symm (e x)) • riemannianMetricCoordinateMatrix g p e x := by
  let q := (chartAt E p).symm (e x)
  have hq : q ∈ (chartAt E p).source := (chartAt E p).map_target hx
  ext i j
  simp only [Matrix.smul_apply, riemannianMetricCoordinateMatrix_apply]
  change tangentMetricChartForm (conformalRiemannianMetric g w hw hPos) p q _ _ =
    w q • tangentMetricChartForm g p q _ _
  rw [tangentMetricChartForm_apply _ _ _ hq, tangentMetricChartForm_apply _ _ _ hq]
  rfl

end

end Uniruledness.AbelianCover
