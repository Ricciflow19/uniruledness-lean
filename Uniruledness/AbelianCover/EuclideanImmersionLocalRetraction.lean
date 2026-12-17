import Uniruledness.AbelianCover.SmoothRangeProjection
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Near a smooth Euclidean immersion, the normal critical-point
equation locally determines the footpoint uniquely and smoothly. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap Filter Function
open scoped ContDiff Topology

noncomputable section

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normal critical-point equation for a Euclidean immersion. -/
def immersionNormalResidual (f : D → E) (z : E × D) : D :=
  (fderiv ℝ f z.2).adjoint (f z.2 - z.1)

/-- The normal residual is smooth wherever the immersion is smooth
in its source coordinate. -/
theorem contDiffAt_immersionNormalResidual {f : D → E} {z : E × D}
    (hf : ContDiffAt ℝ ∞ f z.2) :
    ContDiffAt ℝ ∞ (immersionNormalResidual f) z := by
  let adj : (D →L[ℝ] E) →L[ℝ] E →L[ℝ] D :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  have hA : ContDiffAt ℝ ∞ (fun p => adj (fderiv ℝ f p.2)) z :=
    adj.contDiff.contDiffAt.comp z ((hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp z contDiffAt_snd)
  exact hA.clm_apply ((hf.comp z contDiffAt_snd).sub contDiffAt_fst)

set_option maxHeartbeats 4000000 in
/-- At the image of a point, the derivative of the normal residual
in the source coordinate is the Gram operator. -/
theorem immersionNormalResidual_partial_at_image {f : D → E} {x₀ : D}
    (hf : ContDiffAt ℝ ∞ f x₀) :
    (fderiv ℝ (immersionNormalResidual f) (f x₀, x₀)).comp (inr ℝ E D) =
      (fderiv ℝ f x₀).adjoint.comp (fderiv ℝ f x₀) := by
  let p₀ := (f x₀, x₀)
  let R := immersionNormalResidual f
  let A := fderiv ℝ f x₀
  let adj : (D →L[ℝ] E) →L[ℝ] (E →L[ℝ] D) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  let c (z : E × D) := adj (fderiv ℝ f z.2)
  let v (z : E × D) := f z.2 - z.1
  have hc : ContDiffAt ℝ ∞ c p₀ :=
    adj.contDiff.contDiffAt.comp p₀ ((hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp p₀ contDiffAt_snd)
  have hD : fderiv ℝ R p₀ = A.adjoint.comp (A.comp (snd ℝ E D) - fst ℝ E D) := by
    have hv' : HasFDerivAt v (A.comp (snd ℝ E D) - fst ℝ E D) p₀ :=
      (((hf.differentiableAt (by simp)).hasFDerivAt :
        HasFDerivAt f A p₀.2).comp p₀ hasFDerivAt_snd).sub hasFDerivAt_fst
    have h := (hc.differentiableAt (by simp)).hasFDerivAt.clm_apply hv'
    have hFlip : (fderiv ℝ c p₀).flip (0 : E) = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      change (fderiv ℝ c p₀ z) 0 = 0
      exact map_zero _
    rw [show v p₀ = 0 from sub_self _, hFlip, add_zero] at h
    exact h.fderiv
  change ((fderiv ℝ R p₀).comp (inr ℝ E D)) = A.adjoint.comp A
  rw [hD]
  ext x
  simp

set_option maxHeartbeats 4000000 in
/-- Near an immersed point, a unique smooth local footpoint solves
the normal critical-point equation. It is a left inverse to the
immersion on a neighborhood of the base point. -/
theorem exists_smooth_local_immersion_footpoint {f : D → E} {x₀ : D}
    (hf : ContDiffAt ℝ ∞ f x₀) (hInj : Injective (fderiv ℝ f x₀)) :
    ∃ g : E → D, ContDiffAt ℝ ∞ g (f x₀) ∧ g (f x₀) = x₀ ∧
      (∀ᶠ x in 𝓝 x₀, g (f x) = x) ∧
      (∀ᶠ p in 𝓝 (f x₀), immersionNormalResidual f (p, g p) = 0) ∧
      (∀ᶠ z in 𝓝 (f x₀, x₀), immersionNormalResidual f z = 0 ↔ g z.1 = z.2) := by
  let p₀ := (f x₀, x₀)
  let R := immersionNormalResidual f
  let A := fderiv ℝ f x₀
  have hR : ContDiffAt ℝ ∞ R p₀ := contDiffAt_immersionNormalResidual hf
  have hR0 : R p₀ = 0 := by
    change A.adjoint (f x₀ - f x₀) = 0
    rw [sub_self, map_zero]
  have hInv : ((fderiv ℝ R p₀).comp (inr ℝ E D)).IsInvertible := by
    rw [immersionNormalResidual_partial_at_image hf]
    exact adjoint_comp_isInvertible_of_injective A hInj
  let g := hR.implicitFunction (by simp) hInv
  have hUnique : ∀ᶠ z in 𝓝 p₀, R z = 0 ↔ g z.1 = z.2 := by
    simpa only [hR0] using hR.eventually_apply_eq_iff_implicitFunction (by simp) hInv
  have hFoot : ∀ᶠ z in 𝓝 (f x₀), R (z, g z) = 0 := by
    simpa only [hR0] using hR.eventually_apply_implicitFunction (by simp) hInv
  have hSection : ∀ᶠ x in 𝓝 x₀, g (f x) = x := by
    have hPair : ContinuousAt (fun x => (f x, x)) x₀ := hf.continuousAt.prodMk continuousAt_id
    filter_upwards [hPair.tendsto.eventually hUnique] with x hx
    apply hx.mp
    exact by simp [R, immersionNormalResidual]
  exact ⟨g, hR.contDiffAt_implicitFunction (by simp) hInv, hR.implicitFunction_apply_self (by simp) hInv,
    hSection, hFoot, hUnique⟩

end

end Uniruledness.AbelianCover
