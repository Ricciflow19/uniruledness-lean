import Uniruledness.AbelianCover.SmoothPositiveDeterminantPath
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! Positive-determinant transverse frames can be
interpolated by smooth stationary families of invertible
continuous linear maps. -/

namespace Uniruledness.AbelianCover

open Module
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 4100000 in
/-- The identity and a positive-determinant transverse
linear map are joined by a smooth stationary path of
invertible continuous linear maps. -/
theorem exists_smooth_positive_transverse_frame_path_any_dimension
    (A : V →L[ℝ] V) (hA : 0 < A.toLinearMap.det) :
    ∃ L : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ L ∧
      (∀ t, (L t).IsInvertible) ∧
      (∀ t ≤ 0, L t = ContinuousLinearMap.id ℝ V) ∧ ∀ t ≥ 1, L t = A := by
  let b := finBasis ℝ V
  let e : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ ≃L[ℝ] (V →L[ℝ] V) :=
    ((Matrix.toLin b b).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  let M := LinearMap.toMatrix b b A.toLinearMap
  have hM : 0 < M.det := by simpa [M] using hA
  obtain ⟨P, hP, hPdet, hP₀, hP₁⟩ := exists_smooth_positive_determinant_path_any_dimension M hM
  let L (t : ℝ) := e (P t)
  refine ⟨L, (e.toContinuousLinearMap.contDiff.comp hP), ?_, ?_, ?_⟩
  · intro t
    let E := ((P t).toLinearEquiv b (isUnit_iff_ne_zero.mpr (hPdet t).ne')).toContinuousLinearEquiv
    exact ⟨E, rfl⟩
  · intro t ht
    rw [show L t = e (P t) from rfl, hP₀ t ht]
    apply ContinuousLinearMap.ext
    intro v
    change Matrix.toLin b b 1 v = v
    rw [Matrix.toLin_one, LinearMap.id_apply]
  · intro t ht
    rw [show L t = e (P t) from rfl, hP₁ t ht]
    apply ContinuousLinearMap.ext
    intro v
    change Matrix.toLin b b (LinearMap.toMatrix b b A.toLinearMap) v = A v
    rw [Matrix.toLin_toMatrix]
    rfl

/-- The positive-determinant path in a transverse space of dimension at least two. -/
theorem exists_smooth_positive_transverse_frame_path
    (_hDim : 1 < finrank ℝ V) (A : V →L[ℝ] V) (hA : 0 < A.toLinearMap.det) :
    ∃ L : ℝ → V →L[ℝ] V, ContDiff ℝ ∞ L ∧
      (∀ t, (L t).IsInvertible) ∧
      (∀ t ≤ 0, L t = ContinuousLinearMap.id ℝ V) ∧ ∀ t ≥ 1, L t = A :=
  exists_smooth_positive_transverse_frame_path_any_dimension A hA


end

end Uniruledness.AbelianCover
