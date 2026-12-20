import Uniruledness.AbelianCover.SplitComplexCoordinateOrientation
import Uniruledness.AbelianCover.NormalizationFixedRealManifold

/-!
# Positive native orientation of the inverse real reflection charts
-/

namespace Uniruledness.AbelianCover

open Set Filter Function Topology
open scoped ContDiff Topology

noncomputable section

private abbrev F := normalizationRealPoints
private abbrev V := Fin 3 → ℂ
private abbrev U := Fin 3 → ℝ
private abbrev B := U × U
private abbrev J := splitComplexCoordinateLinearEquiv

set_option maxHeartbeats 10000000 in
/-- The inverse split real reflection derivative, when its input is
identified with native complex coordinates, has positive determinant. -/
theorem normalizationRealReflectionChart_inverseNative_det_pos (p : F) (w : B)
    (hw : w ∈ (normalizationRealReflectionChart p).coordinates.target) :
    0 < ((fderiv ℝ (normalizationRealReflectionChart p).coordinates.symm w).comp J.symm.toContinuousLinearMap).toLinearMap.det := by
  let C := normalizationRealReflectionChart p
  let e := C.coordinates
  let v := e.symm w
  have hv : v ∈ e.source := e.map_target hw
  let A := fderiv ℝ e v
  let B' := fderiv ℝ e.symm w
  have hA : HasFDerivAt e A v := ((C.smooth.contDiffAt (e.open_source.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt e.symm B' w := ((C.inverseSmooth.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have he : e v = w := e.right_inv hw
  have hBA : B'.comp A = ContinuousLinearMap.id ℝ V := by
    have hNear : (fun z => e.symm (e z)) =ᶠ[𝓝 v] id := by
      filter_upwards [e.open_source.eventually_mem hv] with z hz
      exact e.left_inv hz
    have hChain' : HasFDerivAt (fun z => e.symm (e z)) (B'.comp A) v :=
      (show HasFDerivAt e.symm B' (e v) from he.symm ▸ hB).comp v hA
    exact (hChain'.congr_of_eventuallyEq hNear.symm).unique (hasFDerivAt_id v)
  have hInj : Injective A := by
    intro a b hab
    have h (z : V) : B' (A z) = z := DFunLike.congr_fun hBA z
    exact (h a).symm.trans ((congrArg B' hab).trans (h b))
  have hPos := splitComplexCoordinateDerivative_det_pos A (normalizationRealReflectionChart_complex p v hv) hInj
  let K := J.toContinuousLinearMap.comp A
  let L := B'.comp J.symm.toContinuousLinearMap
  have hLK : L.comp K = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    intro z
    change B' (J.symm (J (A z))) = z
    rw [J.symm_apply_apply]
    exact DFunLike.congr_fun hBA z
  have hDet := congrArg (fun M : V →L[ℝ] V => M.toLinearMap.det) hLK
  change (L.toLinearMap.comp K.toLinearMap).det = (LinearMap.id : V →ₗ[ℝ] V).det at hDet
  rw [LinearMap.det_comp, LinearMap.det_id] at hDet
  have hKpos : 0 < K.toLinearMap.det := hPos
  change 0 < L.toLinearMap.det
  exact pos_of_mul_pos_left (hDet.symm ▸ zero_lt_one) hKpos.le

end

end Uniruledness.AbelianCover
