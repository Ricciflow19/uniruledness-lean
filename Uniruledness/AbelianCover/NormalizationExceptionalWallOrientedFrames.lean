import Uniruledness.AbelianCover.ExceptionalWallGramMetric
import Uniruledness.AbelianCover.NormalizationUnramifiedInverseTangent

/-!
# Oriented orthonormal tangent frames along the exceptional sphere
-/

namespace Uniruledness.AbelianCover

open Bundle Matrix Set Uniruledness.AppendixA
open scoped ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev J := Fin 3 × Fin 2
private abbrev D := Metric.closedBall (0 : ℂ) 1

local instance wallOrientedFrameCharts : ChartedSpace V normalizationComplexPoints := normalizationComplexAnalyticChartedSpace
local instance wallOrientedFrameIsComplexManifold : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold

private abbrev TB := TangentBundle (𝓘(ℂ, V)) normalizationComplexPoints

/-- The columns of a tangent frame read in the fixed real vertex
coordinates. -/
def normalizationExceptionalWallFrameMatrix (i : MaximalChart) (q : normalizationComplexPoints)
    (columns : J → V) : Matrix J J ℝ :=
  fun a b => exceptionalWallRealCoordinates
    (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex i) q (columns b)) a

/-- Oriented orthonormal frames over the compact exceptional sphere,
with respect to the given continuous metric. -/
abbrev NormalizationExceptionalWallOrientedFrames (metric : ExceptionalWallGramMetric) :=
  {p : normalizationComplexPoints × (J → TB) //
    (∀ a, (p.2 a).proj = p.1) ∧
    ∃ (e : Fin 2) (z : D), p.1 = normalizationExceptionalWallAffineLift e z.val ∧
      let M := normalizationExceptionalWallFrameMatrix (wallChart 0 e) p.1 (fun a => (p.2 a).2)
      Mᴴ * metric.gram e z * M = 1 ∧ 0 < M.det}

/-- The point of the exceptional sphere carrying an oriented frame. -/
def normalizationExceptionalWallFrameBase {metric : ExceptionalWallGramMetric}
    (p : NormalizationExceptionalWallOrientedFrames metric) : normalizationComplexPoints :=
  p.val.1

/-- Take an inverse projection coordinate vector after Gram
normalization. -/
def normalizationExceptionalWallDiscFrameVector (metric : ExceptionalWallGramMetric)
    (e : Fin 2) (z : D) (a : J) : TB :=
  normalizationProjectionInVertex_inverseTangent (wallChart 0 e)
    (normalizationExceptionalWallAffineLift e z.val, exceptionalWallComplexToReal.symm ((metric.correction e z).col a))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationExceptionalWallDiscFrame_matrix (metric : ExceptionalWallGramMetric)
    (e : Fin 2) (z : D) :
    normalizationExceptionalWallFrameMatrix (wallChart 0 e) (normalizationExceptionalWallAffineLift e z.val)
      (fun a => (normalizationExceptionalWallDiscFrameVector metric e z a).2) = metric.correction e z := by
  let i := wallChart 0 e
  let q := normalizationExceptionalWallAffineLift e z.val
  let A := mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex i) q
  have hA : A.IsInvertible := normalizationProjectionInVertex_mfderiv_isInvertible i q
    (normalizationExceptionalWallAffineLift_unramified e z.val)
    (wallComplexAffineAxis 0 e z.val) (normalizationExceptionalWallAffineLift_projection e z.val)
  ext a b
  change exceptionalWallRealCoordinates
    (A (A.inverse (exceptionalWallComplexToReal.symm ((metric.correction e z).col b)))) a = _
  rw [hA.self_apply_inverse, ← exceptionalWallComplexToReal_apply, exceptionalWallComplexToReal.apply_symm_apply]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationExceptionalWallDiscFrameVector_continuous (metric : ExceptionalWallGramMetric)
    (e : Fin 2) (a : J) : Continuous (fun z : D => normalizationExceptionalWallDiscFrameVector metric e z a) := by
  have hCol : Continuous (fun z : D => (metric.correction e z).col a) := by
    apply continuous_pi
    intro b
    exact (continuous_apply a).comp ((continuous_apply b).comp (metric.correction e).continuous)
  have hV := exceptionalWallComplexToReal.symm.continuous.comp hCol
  have hBase := (normalizationExceptionalWallAffineLift e).continuous.comp (continuous_subtype_val : Continuous (fun z : D => z.val))
  apply (normalizationProjectionInVertex_inverseTangent_continuousOn (wallChart 0 e)).comp_continuous
    (hBase.prodMk hV)
  intro z
  refine ⟨⟨normalizationExceptionalWallAffineLift_unramified e z.val, ?_⟩, mem_univ _⟩
  rw [toricComplexVertexChart_source]
  change normalizationComplexProjection (normalizationExceptionalWallAffineLift e z.val) ∈
    range (toricComplexVertexMap (wallChart 0 e))
  rw [normalizationExceptionalWallAffineLift_projection]
  exact mem_range_self _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- The Gram-corrected projection framing gives an orthonormal,
oriented frame on each closed disc. -/
def normalizationExceptionalWallDiscFrame (metric : ExceptionalWallGramMetric) (e : Fin 2) :
    C(D, NormalizationExceptionalWallOrientedFrames metric) where
  toFun z := ⟨(normalizationExceptionalWallAffineLift e z.val, normalizationExceptionalWallDiscFrameVector metric e z),
    by
      refine ⟨fun _ => rfl, e, z, rfl, ?_⟩
      rw [normalizationExceptionalWallDiscFrame_matrix]
      constructor
      · exact metric.correction_orthonormal e z
      · exact metric.correction_det_pos e z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((normalizationExceptionalWallAffineLift e).continuous.comp continuous_subtype_val).prodMk
      (continuous_pi (normalizationExceptionalWallDiscFrameVector_continuous metric e))

theorem normalizationExceptionalWallDiscFrame_base (metric : ExceptionalWallGramMetric) (e : Fin 2) (z : D) :
    normalizationExceptionalWallFrameBase (normalizationExceptionalWallDiscFrame metric e z) =
      normalizationExceptionalWallAffineLift e z.val :=
  rfl

end

end Uniruledness.AbelianCover
