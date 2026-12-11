import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Uniruledness.AbelianCover.NormalizationUnramifiedProjectionCoordinates

/-!
# The unramified projection is a fiberwise tangent framing
-/

namespace Uniruledness.AbelianCover

open Bundle Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- For the complex model space, eventually equal coordinate maps have
the same differential after identifying both target tangent fibers
with the model vector space. -/
theorem normalization_mfderiv_model_eq_of_eventuallyEq {q : normalizationComplexPoints}
    {f g : normalizationComplexPoints → V} (h : f =ᶠ[𝓝 q] g) :
    letI := normalizationComplexAnalyticChartedSpace
    (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) f q : V →L[ℂ] V) =
      mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) g q := by
  letI := normalizationComplexAnalyticChartedSpace
  have hEq := h.mfderiv_eq (I := 𝓘(ℂ, V)) (I' := 𝓘(ℂ, V))
  have hAt : f q = g q := h.eq_of_nhds
  have hCast (a b : V) (hab : a = b) :
      (tangentSpaceCast (𝓘(ℂ, V)) a b).toContinuousLinearMap = ContinuousLinearMap.id ℂ V := by
    subst b
    rfl
  change (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) f q : V →L[ℂ] V) =
    (tangentSpaceCast (𝓘(ℂ, V)) (g q) (f q)).toContinuousLinearMap.comp
      (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) g q) at hEq
  rw [hCast _ _ hAt.symm, ContinuousLinearMap.id_comp] at hEq
  exact hEq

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
  have hInv : (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) g q).IsInvertible :=
    isInvertible_mfderiv_extend hAtlas hA
  change (mfderiv (𝓘(ℂ, V)) (𝓘(ℂ, V)) f q).IsInvertible
  rw [normalization_mfderiv_model_eq_of_eventuallyEq hNear]
  exact hInv

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projection differentials vary continuously in the ordinary
tangent bundle over each unramified vertex domain. -/
theorem normalizationProjectionInVertex_tangentMap_continuousOn (i : MaximalChart) :
    letI := normalizationComplexAnalyticChartedSpace
    letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
    ContinuousOn (tangentMap (𝓘(ℂ, V)) (𝓘(ℂ, V)) (normalizationProjectionInVertex i))
      (Bundle.TotalSpace.proj ⁻¹' (normalizationComplexProjection ⁻¹'
        (toricComplexBranchComplement ∩ (toricComplexVertexChart i).source))) := by
  letI := normalizationComplexAnalyticChartedSpace
  letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
  let U := normalizationComplexProjection ⁻¹'
    (toricComplexBranchComplement ∩ (toricComplexVertexChart i).source)
  have hOpen : IsOpen U :=
    (toricComplexBranchComplement_isOpen_isPathConnected.1.inter
      (toricComplexVertexChart i).open_source).preimage normalizationComplexProjection_continuous
  intro x hx
  have hAt := (normalizationProjectionInVertex_contMDiffOn i).contMDiffAt
    (hOpen.mem_nhds (show x.proj ∈ U from hx))
  exact (hAt.continuousAt_tangentMap (by simp)).continuousWithinAt

end

end Uniruledness.AbelianCover
