import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.ContinuousMap.Compact

/-! Differentiation of postcomposition on the space of continuous maps. -/

namespace Uniruledness.AbelianCover

open Asymptotics Filter Metric Set
open scoped ContDiff Topology

noncomputable section

universe u

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def continuousMapApply (A : C(K, E →L[ℝ] F)) (v : C(K, E)) : C(K, F) :=
  ⟨fun k => A k (v k), A.continuous.clm_apply v.continuous⟩

private theorem continuousMapApply_norm_le (A : C(K, E →L[ℝ] F)) (v : C(K, E)) :
    ‖continuousMapApply A v‖ ≤ ‖A‖ * ‖v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mpr
  intro k
  exact ((A k).le_opNorm (v k)).trans
    (mul_le_mul (A.norm_coe_le_norm k) (v.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))

/-- Apply a continuous family of bounded linear maps pointwise to a
continuous vector-valued map. -/
def continuousMapApplyCLM : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  let M : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
    LinearMap.mk₂ ℝ (continuousMapApply (K := K) (E := E) (F := F))
      (fun A B v => ContinuousMap.ext fun _ => rfl)
      (fun c A v => ContinuousMap.ext fun _ => rfl)
      (fun A v w => ContinuousMap.ext fun k => map_add (A k) (v k) (w k))
      (fun c A v => ContinuousMap.ext fun k => map_smul (A k) c (v k))
  LinearMap.mkContinuous₂ (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) M 1 (fun A v => by
      simpa only [LinearMap.mk₂_apply, one_mul, M] using continuousMapApply_norm_le A v)

@[simp] theorem continuousMapApplyCLM_apply (A : C(K, E →L[ℝ] F)) (v : C(K, E)) (k : K) :
    continuousMapApplyCLM A v k = A k (v k) := rfl

theorem continuousMapApplyCLM_opNorm_le (A : C(K, E →L[ℝ] F)) :
    ‖continuousMapApplyCLM A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (continuousMapApply_norm_le A)

/-- Postcompose the continuous map with a fixed continuous function. -/
def continuousMapPostcompose (f : E → F) (hf : Continuous f) (v : C(K, E)) : C(K, F) :=
  (⟨f, hf⟩ : C(E, F)).comp v

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp] theorem continuousMapPostcompose_apply (f : E → F) (hf : Continuous f) (v : C(K, E)) (k : K) :
    continuousMapPostcompose f hf v k = f (v k) := rfl

set_option maxHeartbeats 2400000 in
/-- The derivative of postcomposition is the pointwise derivative.
Compactness gives a uniform first-order remainder estimate. -/
theorem continuousMapPostcompose_hasFDerivAt (f : E → F) (hf : ContDiff ℝ 1 f) (v : C(K, E)) :
    HasFDerivAt (continuousMapPostcompose f hf.continuous)
      (continuousMapApplyCLM ((⟨fderiv ℝ f, (hf.fderiv_right (m := 0) (by norm_num)).continuous⟩ :
        C(E, E →L[ℝ] F)).comp v)) v := by
  let A := fderiv ℝ f
  have hA : Continuous A := (hf.fderiv_right (m := 0) (by norm_num)).continuous
  let D := continuousMapApplyCLM ((⟨A, hA⟩ : C(E, E →L[ℝ] F)).comp v)
  have hD : HasFDerivAt (continuousMapPostcompose f hf.continuous) D v := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    apply isLittleO_iff.mpr
    intro ε hε
    have hK : IsCompact (range v) := isCompact_range v.continuous
    have hControl : ∀ᶠ h in 𝓝 (0 : E), ∀ x ∈ range v, ‖A (x + h) - A x‖ ≤ ε := by
      apply hK.eventually_forall_of_forall_eventually
      intro x _
      have hC : ContinuousAt (fun p : E × E => ‖A (p.2 + p.1) - A p.2‖) (0, x) :=
        (((hA.comp (continuous_snd.add continuous_fst)).sub (hA.comp continuous_snd)).norm).continuousAt
      have h₀ : ‖A (x + (0 : E)) - A x‖ ∈ Iio ε := by simpa using hε
      exact (hC.eventually (isOpen_Iio.eventually_mem h₀)).mono fun _ hp => le_of_lt hp
    obtain ⟨δ, hδ, hWithin⟩ := Metric.eventually_nhds_iff.mp hControl
    filter_upwards [Metric.ball_mem_nhds (0 : C(K, E)) hδ] with w hw
    have hw' : ‖w‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg w))).mpr
    intro k
    let x := v k
    let z := w k
    let R (y : E) := f y - A x y
    have hR (y : E) : HasFDerivAt R (A y - A x) y :=
      ((hf.differentiable one_ne_zero y).hasFDerivAt).sub (A x).hasFDerivAt
    have hNear (y : E) (hy : y ∈ ball x δ) : ‖fderiv ℝ R y‖ ≤ ε := by
      have hy' : dist (y - x) 0 < δ := by simpa [Metric.mem_ball, dist_zero_right, dist_eq_norm] using hy
      have h := hWithin hy' x (mem_range_self k)
      have hEq : x + (y - x) = y := by abel
      simpa only [(hR y).fderiv, hEq] using h
    have hz : x + z ∈ ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (w.norm_coe_le_norm k).trans_lt hw'
    have hMean := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => (hR y).differentiableAt) hNear
      (convex_ball x δ) (mem_ball_self hδ) hz
    have hEq : R (x + z) - R x = f (x + z) - f x - A x z := by
      simp only [R, map_add]
      abel
    rw [hEq, add_sub_cancel_left] at hMean
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, continuousMapPostcompose_apply,
      D, continuousMapApplyCLM_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact hMean.trans (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm k) hε.le)
  exact hD

/-- Postcomposition by a smooth map is smooth in the uniform norm. -/
theorem continuousMapPostcompose_contDiff (f : E → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (continuousMapPostcompose (K := K) f hf.continuous) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun v => (continuousMapPostcompose_hasFDerivAt (K := K) f (hf.of_le (by simp)) v).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
    have hA : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
    refine ⟨fun v => (continuousMapPostcompose_hasFDerivAt f hf₁ v).differentiableAt,
      by simp, ?_⟩
    have hEq : fderiv ℝ (continuousMapPostcompose (K := K) f hf.continuous) =
        continuousMapApplyCLM ∘ continuousMapPostcompose (fderiv ℝ f) hA.continuous := by
      funext v
      exact (continuousMapPostcompose_hasFDerivAt f hf₁ v).fderiv
    rw [hEq]
    exact continuousMapApplyCLM.contDiff.comp (ih _ hA)

end

end Uniruledness.AbelianCover
