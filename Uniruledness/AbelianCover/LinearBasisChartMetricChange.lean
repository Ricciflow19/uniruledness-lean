import Uniruledness.AbelianCover.LinearBasisChartTangentMetric
import Uniruledness.AbelianCover.CoordinatePullbackConnection

/-! Metric tensors in linearly rescaled charts transform by pullback. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Matrix Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {I J E M : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

set_option maxHeartbeats 2100000 in
/-- Two rescaled charts on a native metric give matrices related by the
actual chart transition, including when the coefficient orders differ. -/
theorem riemannianMetricCoordinateMatrix_scaled_chartChange
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace (M := M) 𝓘(ℝ, E)))
    (p p' : M) (B : (I → ℝ) ≃L[ℝ] E) (B' : (J → ℝ) ≃L[ℝ] E)
    (x : I → ℝ) (hx : B x ∈ (chartAt E p).target)
    (hq' : (chartAt E p).symm (B x) ∈ (chartAt E p').source) :
    let F := B'.symm ∘ chartAt E p' ∘ (chartAt E p).symm ∘ B
    riemannianMetricCoordinateMatrix G p B x =
      coordinateMetricPullback (riemannianMetricCoordinateMatrix G p' B') F x := by
  let C := chartAt E p
  let C' := chartAt E p'
  let Q : (I → ℝ) → M := C.symm ∘ B
  let Q' : (J → ℝ) → M := C'.symm ∘ B'
  let F : (I → ℝ) → J → ℝ := B'.symm ∘ C' ∘ Q
  let y := F x
  have hB : B' y = C' (Q x) := B'.apply_symm_apply _
  have hy : B' y ∈ C'.target := hB.symm ▸ C'.map_source hq'
  have hV : Q' y = Q x := by
    change C'.symm (B' y) = _
    rw [hB]
    exact C'.left_inv (show Q x ∈ C'.source from hq')
  have hQ : MDifferentiableAt 𝓘(ℝ, I → ℝ) 𝓘(ℝ, E) Q x :=
    (mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hx).comp x B.differentiableAt.mdifferentiableAt
  have hQ' : MDifferentiableAt 𝓘(ℝ, J → ℝ) 𝓘(ℝ, E) Q' y :=
    (mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hy).comp y B'.differentiableAt.mdifferentiableAt
  have hC' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) C' (Q x) :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hq'
  have hD : MDifferentiableAt 𝓘(ℝ, I → ℝ) 𝓘(ℝ, J → ℝ) F x :=
    B'.symm.differentiableAt.mdifferentiableAt.comp x (hC'.comp x hQ)
  have hNear : ∀ᶠ z in 𝓝 x, Q z ∈ C'.source := hQ.continuousAt.eventually (C'.open_source.eventually_mem hq')
  have hGerm : Q =ᶠ[𝓝 x] Q' ∘ F := hNear.mono fun z hz => by
    change Q z = C'.symm (B' (B'.symm (C' (Q z))))
    rw [B'.apply_symm_apply, C'.left_inv hz]
  let A : (I → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, E) Q x
  let A' : (J → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, J → ℝ) 𝓘(ℝ, E) Q' y
  let D := fderiv ℝ F x
  have hDF : (mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, J → ℝ) F x : (I → ℝ) →L[ℝ] (J → ℝ)) = D := mfderiv_eq_fderiv
  have hDA : A = A'.comp D := hGerm.mfderiv_eq.trans ((mfderiv_comp x hQ' hD).trans
    (congrArg (fun D' : (I → ℝ) →L[ℝ] (J → ℝ) => A'.comp D') hDF))
  have hValue (u w : I → ℝ) : u ⬝ᵥ (riemannianMetricCoordinateMatrix G p B x *ᵥ w) =
      (D u) ⬝ᵥ (riemannianMetricCoordinateMatrix G p' B' y *ᵥ D w) := by
    have h₀ := riemannianMetricCoordinateMatrix_pair_scaled_chartInverse G p B x u w hx
    have h₁ := riemannianMetricCoordinateMatrix_pair_scaled_chartInverse G p' B' y (D u) (D w) hy
    change u ⬝ᵥ (riemannianMetricCoordinateMatrix G p B x *ᵥ w) = G.inner (Q x) (A u) (A w) at h₀
    change (D u) ⬝ᵥ (riemannianMetricCoordinateMatrix G p' B' y *ᵥ D w) =
      G.inner (Q' y) (A' (D u)) (A' (D w)) at h₁
    rw [hDA, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h₀
    rw [hV] at h₁
    exact h₀.trans h₁.symm
  change riemannianMetricCoordinateMatrix G p B x = coordinateMetricPullback (riemannianMetricCoordinateMatrix G p' B') F x
  ext i j
  rw [coordinateMetricPullback_apply]
  have h := hValue (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, Matrix.mulVec_single_one] at h
  exact h

end

end Uniruledness.AbelianCover
