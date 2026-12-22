import Mathlib.Topology.Compactification.OnePoint.Basic
import Uniruledness.AbelianCover.NormalizationExceptionalWallGluing

/-!
# The compact exceptional-wall curve in the complex normalization
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped OnePoint Topology

noncomputable section

private theorem complex_inv_tendsto_zero_at_infty :
    Tendsto (fun z : ℂ => z⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  refine (hasBasis_coclosedCompact.eventually_iff).mpr
    ⟨Metric.closedBall 0 ε⁻¹, ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩, ?_⟩
  intro z hz
  have hzNorm : ε⁻¹ < ‖z‖ := by
    change z ∉ Metric.closedBall (0 : ℂ) ε⁻¹ at hz
    exact lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hzPos : 0 < ‖z‖ := (inv_pos.mpr hε).trans hzNorm
  rw [dist_zero_right, norm_inv]
  simpa using (inv_lt_inv₀ hzPos (inv_pos.mpr hε)).2 hzNorm

/-- The two affine lifts give a continuous map from the compactified
complex line into the actual normalization. -/
def normalizationExceptionalWallSphere : C(OnePoint ℂ, normalizationComplexPoints) :=
  OnePoint.continuousMapMk (normalizationExceptionalWallAffineLift 0)
    (normalizationExceptionalWallAffineLift 1 0) <| by
      have hAt : ContinuousAt (normalizationExceptionalWallAffineLift 1) 0 :=
        (normalizationExceptionalWallAffineLift 1).continuous.continuousAt
      have hInv := hAt.tendsto.comp complex_inv_tendsto_zero_at_infty
      refine hInv.congr' ?_
      refine (hasBasis_coclosedCompact.eventually_iff).mpr
        ⟨{0}, ⟨isClosed_singleton, isCompact_singleton⟩, ?_⟩
      intro z hz
      exact (normalizationExceptionalWallAffineLift_inv z hz).symm

@[simp] theorem normalizationExceptionalWallSphere_coe (z : ℂ) :
    normalizationExceptionalWallSphere (z : OnePoint ℂ) = normalizationExceptionalWallAffineLift 0 z :=
  rfl

@[simp] theorem normalizationExceptionalWallSphere_infty :
    normalizationExceptionalWallSphere ∞ = normalizationExceptionalWallAffineLift 1 0 :=
  rfl

/-- The compact exceptional-wall curve stays in the unramified locus. -/
theorem normalizationExceptionalWallSphere_unramified (z : OnePoint ℂ) :
    normalizationComplexProjection (normalizationExceptionalWallSphere z) ∈ toricComplexBranchComplement := by
  induction z using OnePoint.rec with
  | infty => simpa using normalizationExceptionalWallAffineLift_unramified 1 0
  | coe z => simpa using normalizationExceptionalWallAffineLift_unramified 0 z

end

end Uniruledness.AbelianCover
