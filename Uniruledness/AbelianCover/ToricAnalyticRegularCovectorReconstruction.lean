import Uniruledness.AbelianCover.ToricAnalyticLogCoordinateTransport
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Recovering regular covectors from the common logarithmic coefficients
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

private theorem toricAnalyticRayFamily_injective (i : MaximalChart) :
    Function.Injective (fun v t => toricAnalyticLogRay (chartFacet i t) v) := by
  let L : V →ₗ[ℂ] V := LinearMap.pi (fun t => (toricAnalyticLogRay (chartFacet i t)).toLinearMap)
  have hSurj : Function.Surjective L := by
    intro v
    refine ⟨toricAnalyticLogCoordinates i 1 v, ?_⟩
    funext t
    change toricAnalyticLogRay (chartFacet i t) (toricAnalyticLogCoordinates i 1 v) = v t
    simpa only [Pi.one_apply, one_mul] using toricAnalyticLogRay_logCoordinates i t 1 v
  exact LinearMap.injective_iff_surjective.mpr hSurj

/-- Ordinary holomorphic covectors give logarithmic coefficients
satisfying the regularity condition at all toric boundary coordinates. -/
theorem toricAnalyticRegularLogCoefficients_covectorLogVector
    (i : MaximalChart) (J : Finset MaximalChart) {p : V → Ω}
    (hp : DifferentiableOn ℂ p (overlap i J)) :
    toricAnalyticRegularLogCoefficients toricAnalyticLogRay i J
      (fun x => toricAnalyticCovectorLogVector i x (p x)) :=
  toricAnalyticRegularLogCoefficients_logCoordinates i J (differentiableOn_pi.mpr fun t =>
    (ContinuousLinearMap.apply ℂ ℂ (Pi.single t 1 : V)).differentiable.comp_differentiableOn hp)

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regular logarithmic vertex vector is realized by a
holomorphic covector, including on the toric boundary. -/
theorem toricAnalyticRegularLogCoefficients_exists_covector
    (i : MaximalChart) (J : Finset MaximalChart) {f : V → V}
    (hf : toricAnalyticRegularLogCoefficients toricAnalyticLogRay i J f) :
    ∃ p : V → Ω, DifferentiableOn ℂ p (overlap i J) ∧
      EqOn (fun x => toricAnalyticCovectorLogVector i x (p x)) f (overlap i J) := by
  choose g hg hG using hf.2
  let p := fun x => ∑ t : Fin 3, g t x • (ContinuousLinearMap.proj t : V →L[ℂ] ℂ)
  refine ⟨p, ?_, ?_⟩
  · apply DifferentiableOn.fun_sum
    intro t _
    exact (hg t).smul_const _
  · intro x hx
    apply toricAnalyticRayFamily_injective i
    funext t
    change toricAnalyticLogRay (chartFacet i t) (toricAnalyticLogCoordinates i x (fun k => p x (Pi.single k 1))) =
      toricAnalyticLogRay (chartFacet i t) (f x)
    rw [toricAnalyticLogRay_logCoordinates]
    have hpEval : p x (Pi.single t 1) = g t x := by
      simp only [p, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    rw [hpEval]
    exact (hG t hx).symm

end

end Uniruledness.AbelianCover
