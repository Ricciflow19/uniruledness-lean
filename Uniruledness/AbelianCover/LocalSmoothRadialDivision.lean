import Uniruledness.AbelianCover.SmoothLocalODE
import Uniruledness.AbelianCover.SmoothRadialDivision

/-! Smooth radial division for functions defined near the zero section. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth germ vanishing along the zero section has a smooth radial
factor whose value at the section is the radial derivative. -/
theorem exists_local_smooth_radial_factor (f : ℝ × E → ℝ) (x₀ : E)
    (hf : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ ∞ f p)
    (h₀ : ∀ᶠ x in 𝓝 x₀, f (0, x) = 0) :
    ∃ Q : ℝ × E → ℝ, ContDiff ℝ ∞ Q ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), x₀), f p = p.1 * Q p) ∧
      ∀ᶠ x in 𝓝 x₀, Q (0, x) = fderiv ℝ f (0, x) (1, 0) := by
  obtain ⟨F, hF, hAgree⟩ := exists_smooth_map_eventuallyEq f (0, x₀) hf
  let Q := smoothRadialQuotient F
  have hSnd : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (0, x₀)) (𝓝 x₀) := continuous_snd.continuousAt
  have hZero : Tendsto (fun p : ℝ × E => ((0 : ℝ), p.2)) (𝓝 (0, x₀)) (𝓝 (0, x₀)) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  refine ⟨Q, smoothRadialQuotient_contDiff F hF, ?_, ?_⟩
  · filter_upwards [hAgree, hZero.eventually hAgree, hSnd.eventually h₀] with p hp hFp hfp
    have hFactor := mul_smoothRadialQuotient F hF p.1 p.2
    change p.1 * Q p = F p - F (0, p.2) at hFactor
    rw [hp, show F (0, p.2) = f (0, p.2) from hFp, hfp, sub_zero] at hFactor
    exact hFactor.symm
  · have hIncl : Tendsto (fun x : E => ((0 : ℝ), x)) (𝓝 x₀) (𝓝 (0, x₀)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hIncl.eventually hAgree.eventuallyEq_nhds] with x hx
    simp only [Q, smoothRadialQuotient, zero_mul, intervalIntegral.integral_const, sub_zero, one_smul, hx.fderiv_eq]

/-- Smooth radial division for finite coordinate vectors. -/
theorem exists_local_smooth_radial_factor_pi {I : Type*} [Fintype I]
    (f : ℝ × E → I → ℝ) (x₀ : E)
    (hf : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ ∞ f p)
    (h₀ : ∀ᶠ x in 𝓝 x₀, f (0, x) = 0) :
    ∃ Q : ℝ × E → I → ℝ, ContDiff ℝ ∞ Q ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), x₀), f p = p.1 • Q p) ∧
      ∀ᶠ x in 𝓝 x₀, Q (0, x) = fderiv ℝ f (0, x) (1, 0) := by
  classical
  have hCoord (i : I) : ∀ᶠ p in 𝓝 ((0 : ℝ), x₀), ContDiffAt ℝ ∞ (fun p => f p i) p :=
    hf.mono fun p hp => (contDiff_apply ℝ (fun _ : I => ℝ) i).contDiffAt.comp p hp
  choose Q hQ hFactor hValue using fun i : I => exists_local_smooth_radial_factor (fun p => f p i) x₀
    (hCoord i) (h₀.mono fun x hx => congrFun hx i)
  refine ⟨fun p i => Q i p, contDiff_pi.mpr hQ, ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.mpr hFactor] with p hp
    funext i
    exact hp i
  · have hIncl : Tendsto (fun x : E => ((0 : ℝ), x)) (𝓝 x₀) (𝓝 (0, x₀)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [Filter.eventually_all.mpr hValue, hIncl.eventually hf] with x hx hs
    funext i
    have hF := (hs.differentiableAt (by simp)).hasFDerivAt
    have hEval := (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp (0, x) hF
    change Q i (0, x) = _
    rw [hx i]
    exact congrArg (fun T : (ℝ × E) →L[ℝ] ℝ => T (1, 0)) hEval.fderiv

end

end Uniruledness.AbelianCover
