import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Uniruledness.AbelianCover.NormalizationExceptionalWallGluing
import Uniruledness.AbelianCover.NormalizationUnramifiedProjectionCoordinates
import Uniruledness.AbelianCover.ToricExceptionalWallJacobian

/-!
# Comparing the two fixed differential framings on the exceptional wall
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two fixed vertex projection coordinates are related by the exact
toric transition near each point of the wall-chart overlap. -/
theorem normalizationExceptionalWall_projectionCoordinates_eventuallyEq (z : ℂ) (hz : z ≠ 0) :
    normalizationProjectionInVertex 5 =ᶠ[𝓝 (normalizationExceptionalWallAffineLift 0 z)]
      toricExceptionalWallTransition ∘ normalizationProjectionInVertex 4 := by
  let q := normalizationExceptionalWallAffineLift 0 z
  let u : V := ![0, 0, z]
  let A := toricComplexVertexChart 4
  let f := normalizationProjectionInVertex 4
  have hProj : normalizationComplexProjection q = toricComplexVertexMap 4 u :=
    (normalizationExceptionalWallAffineLift_projection 0 z).trans (exceptionalWallBase_left z)
  have hA : normalizationComplexProjection q ∈ A.source := by
    rw [toricComplexVertexChart_source]
    exact ⟨u, hProj.symm⟩
  have hAt : f q = u := by
    change toricComplexVertexChart 4 (normalizationComplexProjection q) = _
    rw [hProj, toricComplexVertexChart_apply_vertexMap]
  have hF : ContinuousAt f q := by
    exact (A.continuousOn.continuousAt (A.open_source.mem_nhds hA)).comp
      normalizationComplexProjection_continuous.continuousAt
  have hOpen : IsOpen {v : V | v 2 ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_apply (2 : Fin 3))
  have hNonzero : f q ∈ {v : V | v 2 ≠ 0} := by rw [hAt]; exact hz
  filter_upwards [normalizationComplexProjection_continuous.continuousAt.eventually
      (A.open_source.eventually_mem hA), hF.eventually (hOpen.eventually_mem hNonzero)] with x hx hxNZ
  have hPx : toricComplexVertexMap 4 (f x) = normalizationComplexProjection x :=
    A.left_inv hx
  change toricComplexVertexChart 5 (normalizationComplexProjection x) =
    toricExceptionalWallTransition (f x)
  rw [← hPx, toricExceptionalWallTransition_vertexMap _ hxNZ, toricComplexVertexChart_apply_vertexMap]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- With the same domain tangent space on both sides, the two projection
differentials differ by the explicit diagonal Jacobian. -/
theorem normalizationExceptionalWall_projectionCoordinates_mfderiv (z : ℂ) (hz : z ≠ 0) :
    letI := normalizationComplexAnalyticChartedSpace
    let q := normalizationExceptionalWallAffineLift 0 z
    mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 5) q =
      (toricExceptionalWallDerivative z).comp
        (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex 4) q) := by
  letI := normalizationComplexAnalyticChartedSpace
  letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
  let q := normalizationExceptionalWallAffineLift 0 z
  let u : V := ![0, 0, z]
  let f := normalizationProjectionInVertex 4
  let g := normalizationProjectionInVertex 5
  let T := toricExceptionalWallTransition
  have hProj : normalizationComplexProjection q = toricComplexVertexMap 4 u :=
    (normalizationExceptionalWallAffineLift_projection 0 z).trans (exceptionalWallBase_left z)
  have hAt : f q = u := by
    change toricComplexVertexChart 4 (normalizationComplexProjection q) = _
    rw [hProj, toricComplexVertexChart_apply_vertexMap]
  have hNear : g =ᶠ[𝓝 q] T ∘ f := normalizationExceptionalWall_projectionCoordinates_eventuallyEq z hz
  have hEq := hNear.mfderiv_eq (I := 𝓘(ℂ, V)) (I' := 𝓘(ℂ, V))
  have hEq' : (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) g q : V →L[ℂ] V) =
      mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) (T ∘ f) q := by
    have hAt' : g q = (T ∘ f) q := Filter.EventuallyEq.eq_of_nhds hNear
    simpa [hAt'] using hEq
  let U := normalizationComplexProjection ⁻¹'
    (toricComplexBranchComplement ∩ (toricComplexVertexChart 4).source)
  have hOpen : IsOpen U :=
    (toricComplexBranchComplement_isOpen_isPathConnected.1.inter
      (toricComplexVertexChart 4).open_source).preimage normalizationComplexProjection_continuous
  have hq : q ∈ U := by
    refine ⟨normalizationExceptionalWallAffineLift_unramified 0 z, ?_⟩
    rw [toricComplexVertexChart_source]
    exact ⟨u, hProj.symm⟩
  have hF := (normalizationProjectionInVertex_contMDiffOn 4).contMDiffAt (hOpen.mem_nhds hq)
  have hFd : MDiffAt f q := hF.mdifferentiableAt (by simp)
  have hTd : MDiffAt T (f q) := by
    rw [hAt]
    exact (toricExceptionalWallTransition_hasFDerivAt z hz).differentiableAt.mdifferentiableAt
  have hDT : (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) T (f q) : V →L[ℂ] V) = toricExceptionalWallDerivative z := by
    rw [hAt, mfderiv_eq_fderiv, (toricExceptionalWallTransition_hasFDerivAt z hz).fderiv] <;>
      ext v i <;> rfl
  change (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) g q : V →L[ℂ] V) = _
  rw [hEq', mfderiv_comp q hTd hFd, hDT]

end

end Uniruledness.AbelianCover
