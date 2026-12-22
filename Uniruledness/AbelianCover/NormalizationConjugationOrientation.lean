import Uniruledness.AbelianCover.NormalizationConjugationAnalytic

/-!
# Orientation reversal by complex conjugation on the threefold
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev τ := normalizationComplexConjugation

/-- Conjugation of all three complex coordinates reverses real orientation. -/
theorem complexCoordinateConjugationL_det :
    (complexCoordinateConjugationL (Fin 3)).toLinearEquiv.toLinearMap.det = -1 := by
  have h : (complexCoordinateConjugationL (Fin 3)).toLinearEquiv.toLinearMap =
      LinearMap.pi (fun k : Fin 3 => Complex.conjCLE.toLinearEquiv.toLinearMap.comp (LinearMap.proj k)) := by
    ext x k
    rfl
  rw [h, LinearMap.det_pi]
  norm_num

/-- A real-linear map on complex three-space that is conjugate linear
and invertible has strictly negative real determinant. -/
theorem conjugateLinear_real_det_neg (L : V →L[ℝ] V)
    (hAnti : ∀ (r : ℂ) (v : V), L (r • v) = starRingEnd ℂ r • L v)
    (hNZ : L.toLinearMap.det ≠ 0) : L.toLinearMap.det < 0 := by
  let C := complexCoordinateConjugationL (Fin 3)
  let K : V →ₗ[ℂ] V :=
    { toFun := fun v => L (C v)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r v => by
        change L (complexCoordinateConjugation (r • v)) = r • L (complexCoordinateConjugation v)
        have hc : complexCoordinateConjugation (r • v) = starRingEnd ℂ r • complexCoordinateConjugation v := by
          funext k
          exact map_mul (starRingEnd ℂ) r (v k)
        rw [hc, hAnti, Complex.conj_conj] }
  have hL : L.toLinearMap = (K.restrictScalars ℝ).comp C.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro v
    change L v = L (complexCoordinateConjugation (complexCoordinateConjugation v))
    rw [complexCoordinateConjugation_involutive]
  have hK : L.toLinearMap.det = -(Complex.normSq K.det) := by
    rw [hL, LinearMap.det_comp, LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq]
    change Complex.normSq K.det * (complexCoordinateConjugationL (Fin 3)).toLinearEquiv.toLinearMap.det = _
    rw [complexCoordinateConjugationL_det, mul_neg_one]
  have hKpos : 0 < Complex.normSq K.det := by
    have hNonneg := Complex.normSq_nonneg K.det
    by_contra! h
    apply hNZ
    rw [hK, le_antisymm h hNonneg, neg_zero]
  rw [hK]
  exact neg_neg_of_pos hKpos

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
/-- The two coordinate derivatives of the conjugation involution at
corresponding points are inverses. -/
theorem NormalizationComplexAnalyticChart.conjugation_fderiv_inverse
    (A B : NormalizationComplexAnalyticChart) (z : V) (hz : z ∈ A.chart.target)
    (hB : τ (A.chart.symm z) ∈ B.chart.source) :
    let f (v : V) := B.chart (τ (A.chart.symm v))
    let g (w : V) := A.chart (τ (B.chart.symm w))
    (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ V := by
  let f (v : V) := B.chart (τ (A.chart.symm v))
  let g (w : V) := A.chart (τ (B.chart.symm w))
  have hTarget : f z ∈ B.chart.target := B.chart.map_source hB
  have hSource : τ (B.chart.symm (f z)) ∈ A.chart.source := by
    change τ (B.chart.symm (B.chart (τ (A.chart.symm z)))) ∈ A.chart.source
    rw [B.chart.left_inv hB]
    change normalizationComplexConjugation (normalizationComplexConjugation (A.chart.symm z)) ∈ A.chart.source
    rw [normalizationComplexConjugation_involutive]
    exact A.chart.map_target hz
  have hf : HasFDerivAt f (fderiv ℝ f z) z :=
    (A.conjugation_real_analyticAt B z hz hB).differentiableAt.hasFDerivAt
  have hg : HasFDerivAt g (fderiv ℝ g (f z)) (f z) :=
    (B.conjugation_real_analyticAt A (f z) hTarget hSource).differentiableAt.hasFDerivAt
  have hNear : g ∘ f =ᶠ[𝓝 z] id := by
    filter_upwards [A.chart.open_target.eventually_mem hz,
      (normalizationComplexConjugation_continuous.continuousAt.comp (A.chart.symm.continuousAt hz)).eventually
        (B.chart.open_source.eventually_mem hB)] with v hv hV
    change τ (A.chart.symm v) ∈ B.chart.source at hV
    change A.chart (τ (B.chart.symm (B.chart (τ (A.chart.symm v))))) = v
    rw [B.chart.left_inv hV]
    change A.chart (normalizationComplexConjugation (normalizationComplexConjugation (A.chart.symm v))) = v
    rw [normalizationComplexConjugation_involutive, A.chart.right_inv hv]
  change (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = _
  rw [← (hg.comp z hf).fderiv, hNear.fderiv_eq (𝕜 := ℝ), fderiv_id]

/-- The actual real involution reverses the orientation provided by the holomorphic atlas. -/
theorem NormalizationComplexAnalyticChart.conjugation_real_det_neg
    (A B : NormalizationComplexAnalyticChart) (z : V) (hz : z ∈ A.chart.target)
    (hB : τ (A.chart.symm z) ∈ B.chart.source) :
    (fderiv ℝ (fun v => B.chart (τ (A.chart.symm v))) z).toLinearMap.det < 0 := by
  let f (v : V) := B.chart (τ (A.chart.symm v))
  let g (w : V) := A.chart (τ (B.chart.symm w))
  have hInv := A.conjugation_fderiv_inverse B z hz hB
  have hNZ : (fderiv ℝ f z).toLinearMap.det ≠ 0 := by
    intro hZero
    have h := congrArg (fun L : V →L[ℝ] V => L.toLinearMap.det) hInv
    change ((fderiv ℝ g (f z)).toLinearMap.comp (fderiv ℝ f z).toLinearMap).det =
      (LinearMap.id : V →ₗ[ℝ] V).det at h
    rw [LinearMap.det_comp, hZero, mul_zero, LinearMap.det_id] at h
    exact zero_ne_one h
  exact conjugateLinear_real_det_neg (fderiv ℝ f z) (A.conjugation_fderiv_smul B z hz hB) hNZ

end

end Uniruledness.AbelianCover
