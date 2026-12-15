import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef
import Uniruledness.AbelianCover.ProductRiemannianMetric

/-!
# Smooth real coordinate matrices of native Riemannian metrics
-/

namespace Uniruledness.AbelianCover

open Bundle ContinuousLinearMap Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 4500000

variable {J E M : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) 1 M]

variable {n : ℕ∞ω}

private abbrev NativeMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) 1 M] (n : ℕ∞ω) :=
  ContMDiffRiemannianMetric (𝓘(ℝ, E)) n E (TangentSpace (M := M) (𝓘(ℝ, E)))

private def metricOnCoordinateModel (g : NativeMetric E M n)
    (p : M) (e : (J → ℝ) ≃L[ℝ] E) (x : J → ℝ) :
    (J → ℝ) →L[ℝ] (J → ℝ) →L[ℝ] ℝ :=
  (tangentMetricChartForm g p ((chartAt E p).symm (e x))).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap

private def metricCoordinateBilin (g : NativeMetric E M n)
    (p : M) (e : (J → ℝ) ≃L[ℝ] E) (x : J → ℝ) : LinearMap.BilinForm ℝ (J → ℝ) :=
  let b := metricOnCoordinateModel g p e x
  LinearMap.mk₂ ℝ (fun u v => b u v)
    (fun u v w => by simp) (fun a v w => by simp)
    (fun u v w => by simp) (fun a v w => by simp)

/-- The matrix of a native metric in a chart after identifying
the real model with the coefficient space of a finite basis. -/
def riemannianMetricCoordinateMatrix (g : NativeMetric E M n)
    (p : M) (e : (J → ℝ) ≃L[ℝ] E) (x : J → ℝ) : Matrix J J ℝ :=
  (metricCoordinateBilin g p e x).toMatrix'

theorem riemannianMetricCoordinateMatrix_apply (g : NativeMetric E M n)
    (p : M) (e : (J → ℝ) ≃L[ℝ] E) (x : J → ℝ) (i j : J) :
    riemannianMetricCoordinateMatrix g p e x i j =
      tangentMetricChartForm g p ((chartAt E p).symm (e x)) (e (Pi.single i 1)) (e (Pi.single j 1)) := by
  rw [riemannianMetricCoordinateMatrix, LinearMap.BilinForm.toMatrix'_apply]
  rfl

/-- Pairing coordinate vectors with the coefficient matrix gives their
pairing with the metric tensor in that chart. -/
theorem riemannianMetricCoordinateMatrix_pair (g : NativeMetric E M n)
    (p : M) (e : (J → ℝ) ≃L[ℝ] E) (x u w : J → ℝ) :
    u ⬝ᵥ (riemannianMetricCoordinateMatrix g p e x *ᵥ w) =
      tangentMetricChartForm g p ((chartAt E p).symm (e x)) (e u) (e w) := by
  rw [← Matrix.toBilin'_apply', riemannianMetricCoordinateMatrix, Matrix.toBilin'_toMatrix']
  rfl

/-- The coordinate matrix of a Riemannian metric is positive
definite at each point of its coordinate domain. -/
theorem riemannianMetricCoordinateMatrix_posDef (g : NativeMetric E M n)
    (p : M) (e : (J → ℝ) ≃L[ℝ] E) (x : J → ℝ)
    (hx : e x ∈ (chartAt E p).target) :
    (riemannianMetricCoordinateMatrix g p e x).PosDef := by
  let q := (chartAt E p).symm (e x)
  have hq : q ∈ (chartAt E p).source := (chartAt E p).map_target hx
  let t := trivializationAt E (TangentSpace (M := M) 𝓘(ℝ, E)) p
  have ht : q ∈ t.baseSet := hq
  let A := (t.continuousLinearEquivAt ℝ q ht).symm
  have htangent (z : E) : A z = tangentCoordChange 𝓘(ℝ, E) p q q z := by
    change ((t.continuousLinearEquivAt ℝ q ht).symm : E →L[ℝ] TangentSpace 𝓘(ℝ, E) q) z = _
    rw [t.symm_continuousLinearEquivAt_eq' ht, TangentBundle.symmL_trivializationAt_eq_core ht]
    rfl
  have hInner (u v : J → ℝ) : metricCoordinateBilin g p e x u v =
      g.inner q (A (e u)) (A (e v)) := by
    change tangentMetricChartForm g p q (e u) (e v) = _
    rw [tangentMetricChartForm_apply g p q hq, ← htangent, ← htangent]
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, riemannianMetricCoordinateMatrix,
      LinearMap.BilinForm.toMatrix'_apply, hInner]
    exact g.symm q _ _
  · intro v hv
    have hStar : star v = v := by funext i; simp
    rw [hStar, ← Matrix.toBilin'_apply', riemannianMetricCoordinateMatrix,
      Matrix.toBilin'_toMatrix', hInner]
    apply g.pos q
    intro hZero
    have hZero' : A (e (0 : J → ℝ)) = 0 := by simp only [map_zero]
    exact hv ((A.injective.comp e.injective) (hZero.trans hZero'.symm))

/-- The tangent form of a smooth metric in a chart is smooth wherever
the chart is defined. -/
theorem tangentMetricChartForm_contMDiffAt_of_mem [IsManifold (𝓘(ℝ, E)) (n + 1) M]
    (g : NativeMetric E M n) (p q : M) (hq : q ∈ (chartAt E p).source) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (tangentMetricChartForm g p) q := by
  letI : ContMDiffVectorBundle n E (TangentSpace (M := M) 𝓘(ℝ, E)) 𝓘(ℝ, E) := TangentBundle.contMDiffVectorBundle
  let t := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (fun x : M =>
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) p
  have ht : q ∈ t.baseSet := by
    simp only [t, hom_trivializationAt, Bundle.Trivialization.baseSet_continuousLinearMap,
      Set.mem_inter_iff]
    exact ⟨hq, hq, Set.mem_univ _⟩
  change ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
    (fun y => (t ⟨y, g.inner y⟩).2) q
  exact (Bundle.Trivialization.contMDiffAt_section_iff (s := g.inner) t ht).mp (g.contMDiff q)

/-- The entries of the coordinate matrix of a smooth metric are
smooth on the open chart. -/
theorem riemannianMetricCoordinateMatrix_contDiffAt [IsManifold (𝓘(ℝ, E)) (n + 1) M]
    (g : NativeMetric E M n)
    (p : M) (e : (J → ℝ) ≃L[ℝ] E) (x : J → ℝ)
    (hx : e x ∈ (chartAt E p).target) (i j : J) :
    ContDiffAt ℝ n (fun y => riemannianMetricCoordinateMatrix g p e y i j) x := by
  let : IsManifold (𝓘(ℝ, E)) n M := IsManifold.of_le (show n ≤ n + 1 from le_self_add)
  let q := (chartAt E p).symm (e x)
  have hq : q ∈ (chartAt E p).source := (chartAt E p).map_target hx
  have hTarget : (extChartAt (𝓘(ℝ, E)) p).target = (chartAt E p).target := by
    simp [extChartAt_target]
  have hChart : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) n (chartAt E p).symm (e x) := by
    have hx' : e x ∈ (extChartAt (𝓘(ℝ, E)) p).target := hTarget.symm ▸ hx
    have hWithin := contMDiffWithinAt_extChartAt_symm_target (I := 𝓘(ℝ, E)) (n := n) p hx'
    have hNear : (extChartAt (𝓘(ℝ, E)) p).target ∈ 𝓝 (e x) := hTarget.symm ▸ (chartAt E p).open_target.mem_nhds hx
    exact hWithin.contMDiffAt hNear
  have he : ContMDiffAt (𝓘(ℝ, J → ℝ)) (𝓘(ℝ, E)) n e x :=
    contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt
  let k : (J → ℝ) → M := (chartAt E p).symm ∘ e
  have hk : ContMDiffAt (𝓘(ℝ, J → ℝ)) (𝓘(ℝ, E)) n k x := hChart.comp x he
  have hForm : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (tangentMetricChartForm g p) (k x) := tangentMetricChartForm_contMDiffAt_of_mem g p q hq
  have hCoeff : ContMDiffAt (𝓘(ℝ, J → ℝ)) (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (tangentMetricChartForm g p ∘ k) x := hForm.comp x hk
  let eval : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (e (Pi.single j 1))).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e (Pi.single i 1)))
  rw [show (fun y => riemannianMetricCoordinateMatrix g p e y i j) =
      fun y => eval (tangentMetricChartForm g p ((chartAt E p).symm (e y))) by
    funext y
    exact riemannianMetricCoordinateMatrix_apply g p e y i j]
  have hEval : ContDiff ℝ n (eval : (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ) (F := ℝ) eval
  exact hEval.contDiffAt.comp x (contMDiffAt_iff_contDiffAt.mp hCoeff)

end

end Uniruledness.AbelianCover
