import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Uniruledness.AbelianCover.NormalizationUnramifiedProjectionCoordinates

/-!
# The unramified projection is a fiberwise tangent framing
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The differential of the fixed vertex projections is invertible on
the unramified locus. These differentials therefore give coherent frames
over the two affine parts of the exceptional wall. -/
theorem normalizationProjectionInVertex_mfderiv_isInvertible
    (i : MaximalChart) (q : normalizationComplexPoints)
    (hUnramified : normalizationComplexProjection q ∈ toricComplexBranchComplement)
    (z : V) (hProj : normalizationComplexProjection q = toricComplexVertexMap i z) :
    letI := normalizationComplexAnalyticChartedSpace
    (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex i) q).IsInvertible := by
  letI := normalizationComplexAnalyticChartedSpace
  obtain ⟨A, hA, _, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i q hUnramified z hProj
  have hAtlas : A.chart ∈ IsManifold.maximalAtlas (𝓘(ℂ, V)) 1 normalizationComplexPoints :=
    IsManifold.maximalAtlas_subset_of_le (by simp) A.mem_maximalAtlas
  let f := normalizationProjectionInVertex i
  let g := A.chart.extend (𝓘(ℂ, V))
  have hg : ∀ x ∈ A.chart.source, f x = g x := hCoord
  have hNear : f =ᶠ[𝓝 q] g := by
    filter_upwards [A.chart.open_source.eventually_mem hA] with x hx
    exact hg x hx
  have hAt : f q = g q := hg q hA
  have hInv : (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) g q).IsInvertible :=
    isInvertible_mfderiv_extend hAtlas hA
  have hEq := hNear.mfderiv_eq (I := 𝓘(ℂ, V)) (I' := 𝓘(ℂ, V))
  have hEq' : (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) f q : V →L[ℂ] V) =
      mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) g q := by
    simpa [hAt] using hEq
  change (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) f q).IsInvertible
  rw [hEq']
  exact hInv

end

end Uniruledness.AbelianCover
