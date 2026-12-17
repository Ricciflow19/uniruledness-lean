import Uniruledness.AbelianCover.ComplexPotentialDolbeaultDifferential
import Uniruledness.AbelianCover.HolomorphicLineLogarithmicDifferential

/-!
# The complex differential of a Hermitian frame change
-/

namespace Uniruledness.AbelianCover

open Complex Filter
open scoped Topology

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

theorem potentialComplexDifferential_congr {f g : E → ℝ} {x : E}
    (h : f =ᶠ[𝓝 x] g) (a : E) :
    potentialComplexDifferential f a x = potentialComplexDifferential g a x := by
  unfold potentialComplexDifferential
  rw [h.fderiv_eq (𝕜 := ℝ)]

theorem potentialComplexDifferential_add {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : E) :
    potentialComplexDifferential (fun y => f y + g y) a x =
      potentialComplexDifferential f a x + potentialComplexDifferential g a x := by
  change potentialComplexDifferential (f + g) a x = _
  simp only [potentialComplexDifferential, fderiv_add hf hg, add_apply, ofReal_add]
  ring

/-- The complex differential commutes with holomorphic change of coordinates. -/
theorem potentialComplexDifferential_comp {f : F → ℝ} {T : E → F} {x : E}
    (hf : DifferentiableAt ℝ f (T x)) (hT : DifferentiableAt ℂ T x) (a : E) :
    potentialComplexDifferential (f ∘ T) a x =
      potentialComplexDifferential f (fderiv ℂ T x a) (T x) := by
  have h := (hT.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [potentialComplexDifferential, fderiv_comp x hf (hT.restrictScalars ℝ), h,
    ContinuousLinearMap.comp_apply]
  change ↑(fderiv ℝ f (T x) (fderiv ℂ T x a)) -
      I * ↑(fderiv ℝ f (T x) (fderiv ℂ T x (I • a))) = _
  rw [map_smul]

/-- Twice the (1,0) differential of the log squared norm of a
holomorphic transition function is twice its logarithmic differential. -/
theorem potentialComplexDifferential_log_normSq {g : E → ℂ} {x : E}
    (hg : AnalyticAt ℂ g x) (h₀ : g x ≠ 0) (a : E) :
    potentialComplexDifferential (fun y => Real.log (normSq (g y))) a x =
      2 * holomorphicLogarithmicDifferential g x a := by
  let D := holomorphicLogarithmicDifferential g x
  rw [potentialComplexDifferential, (hasFDerivAt_log_normSq_of_analytic hg h₀).fderiv]
  change ((2 * (D a).re : ℝ) : ℂ) - I * ((2 * (D (I • a)).re : ℝ) : ℂ) = 2 * D a
  rw [D.map_smul, smul_eq_mul, I_mul_re, ofReal_mul, ofReal_mul, ofReal_neg, ofReal_ofNat]
  conv_rhs => rw [← re_add_im (D a)]
  ring

/-- On an overlap, the complex differentials of the two Hermitian
potentials differ by the logarithmic differential of the transition,
with the factor dictated by the squared metric convention. -/
theorem hermitianLogPotentialDolbeault_change {m : F → ℝ} {q : E → ℝ}
    {T : E → F} {g : E → ℂ} {x : E}
    (hm : DifferentiableAt ℝ m (T x)) (hm₀ : 0 < m (T x))
    (hT : DifferentiableAt ℂ T x) (hg : AnalyticAt ℂ g x) (hg₀ : g x ≠ 0)
    (hFrame : q =ᶠ[𝓝 x] fun y => m (T y) * normSq (g y)) (a : E) :
    potentialComplexDifferential (fun y => Real.log (q y)) a x =
      potentialComplexDifferential (fun z => Real.log (m z)) (fderiv ℂ T x a) (T x) +
        2 * holomorphicLogarithmicDifferential g x a := by
  let p (z : F) := Real.log (m z)
  let r (y : E) := Real.log (normSq (g y))
  have hTR := hT.restrictScalars ℝ
  have hp : DifferentiableAt ℝ p (T x) := hm.log hm₀.ne'
  have hr : DifferentiableAt ℝ r x := (hasFDerivAt_log_normSq_of_analytic hg hg₀).differentiableAt
  have hmNear : ∀ᶠ y in 𝓝 x, m (T y) ≠ 0 :=
    (hm.continuousAt.comp hTR.continuousAt).eventually
      (isOpen_compl_singleton.eventually_mem hm₀.ne')
  have hgNear : ∀ᶠ y in 𝓝 x, normSq (g y) ≠ 0 :=
    (continuous_normSq.continuousAt.comp hg.continuousAt).eventually
      (isOpen_compl_singleton.eventually_mem (normSq_pos.mpr hg₀).ne')
  have hEq : (fun y => Real.log (q y)) =ᶠ[𝓝 x] fun y => (p ∘ T) y + r y := by
    filter_upwards [hFrame, hmNear, hgNear] with y hq hmy hgy
    exact congrArg Real.log hq |>.trans (Real.log_mul hmy hgy)
  rw [potentialComplexDifferential_congr hEq,
    potentialComplexDifferential_add (hp.comp x hTR) hr,
    potentialComplexDifferential_comp hp hT, potentialComplexDifferential_log_normSq hg hg₀]

end

end Uniruledness.AbelianCover
