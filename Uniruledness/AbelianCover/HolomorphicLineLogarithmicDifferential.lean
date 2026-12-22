import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# Holomorphic logarithmic differentials and Hermitian frame changes
-/

namespace Uniruledness.AbelianCover

open Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The complex logarithmic differential of a scalar transition function. -/
def holomorphicLogarithmicDifferential (g : E → ℂ) (x : E) : E →L[ℂ] ℂ :=
  (g x)⁻¹ • fderiv ℂ g x

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the logarithmic squared norm of a nonvanishing
holomorphic function is twice the real part of its logarithmic differential. -/
theorem hasFDerivAt_log_normSq_of_analytic {g : E → ℂ} {x : E} (hg : AnalyticAt ℂ g x) (h₀ : g x ≠ 0) :
    HasFDerivAt (fun y => Real.log (Complex.normSq (g y)))
      ((2 : ℝ) • Complex.reCLM.comp ((holomorphicLogarithmicDifferential g x).restrictScalars ℝ)) x := by
  let q (y : E) := (g x)⁻¹ • g y
  let l (y : E) := Complex.log (q y) + Complex.log (g x)
  let D := holomorphicLogarithmicDifferential g x
  have hQ : HasFDerivAt q D x := hg.differentiableAt.hasFDerivAt.const_smul (g x)⁻¹
  have hOne : q x = 1 := inv_mul_cancel₀ h₀
  have hQ₀ : q x ∈ Complex.slitPlane := hOne.symm ▸ Complex.one_mem_slitPlane
  have hL : HasFDerivAt l D x := by
    simpa only [hOne, inv_one, one_smul] using (hQ.clog hQ₀).add_const (Complex.log (g x))
  have hNear : ∀ᶠ y in 𝓝 x, q y ∈ Complex.slitPlane :=
    hQ.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hQ₀)
  have hEq : (fun y => (2 : ℝ) * (l y).re) =ᶠ[𝓝 x] fun y => Real.log (Complex.normSq (g y)) := by
    filter_upwards [hNear] with y hy
    have hExp : Complex.exp (l y) = g y := by
      change Complex.exp (Complex.log (q y) + Complex.log (g x)) = _
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hy), Complex.exp_log h₀]
      change (g x)⁻¹ * g y * g x = g y
      rw [mul_right_comm, inv_mul_cancel₀ h₀, one_mul]
    rw [← hExp, Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add, Real.log_exp, two_mul]
  let L := (2 : ℝ) • Complex.reCLM
  have hR : HasFDerivAt (fun y => (2 : ℝ) * (l y).re) (L.comp (D.restrictScalars ℝ)) x :=
    L.hasFDerivAt.comp x (hL.restrictScalars ℝ)
  exact hR.congr_of_eventuallyEq hEq.symm

/-- The conjugate differential of the logarithmic squared norm is
twice the imaginary part of the holomorphic logarithmic differential. -/
theorem complexPotentialCovector_log_normSq_eq {g : E → ℂ} {x : E} (hg : AnalyticAt ℂ g x) (h₀ : g x ≠ 0) :
    complexPotentialCovector (fun y => Real.log (Complex.normSq (g y))) x =
      (2 : ℝ) • Complex.imCLM.comp ((holomorphicLogarithmicDifferential g x).restrictScalars ℝ) := by
  let D := holomorphicLogarithmicDifferential g x
  rw [complexPotentialCovector, (hasFDerivAt_log_normSq_of_analytic hg h₀).fderiv]
  ext v
  change -(2 * (D (Complex.I • v)).re) = 2 * (D v).im
  rw [map_smul]
  simp [smul_eq_mul, Complex.mul_re]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real conjugate connection changes by twice the imaginary part
of the logarithmic differential of the holomorphic frame change. -/
theorem hermitianLineConjugateConnection_change {q : E → ℝ} {m : F → ℝ} {T : E → F} {g : E → ℂ} {x : E}
    (hT : DifferentiableAt ℂ T x) (hm : DifferentiableAt ℝ m (T x)) (hm₀ : 0 < m (T x))
    (hg : AnalyticAt ℂ g x) (hg₀ : g x ≠ 0)
    (hFrame : q =ᶠ[𝓝 x] fun y => m (T y) * Complex.normSq (g y)) :
    complexPotentialCovector (fun y => Real.log (q y)) x =
      (complexPotentialCovector (fun z => Real.log (m z)) (T x)).comp (fderiv ℝ T x) +
        (2 : ℝ) • Complex.imCLM.comp ((holomorphicLogarithmicDifferential g x).restrictScalars ℝ) := by
  let r (z : F) := Real.log (m z)
  let k (y : E) := Real.log (Complex.normSq (g y))
  have hTR : DifferentiableAt ℝ T x := hT.restrictScalars ℝ
  have hDiff : DifferentiableAt ℝ r (T x) := hm.log hm₀.ne'
  have hK : DifferentiableAt ℝ k x := (hasFDerivAt_log_normSq_of_analytic hg hg₀).differentiableAt
  have hMNear : ∀ᶠ y in 𝓝 x, m (T y) ≠ 0 :=
    (hm.continuousAt.comp hTR.continuousAt).eventually (isOpen_compl_singleton.eventually_mem hm₀.ne')
  have hGNear : ∀ᶠ y in 𝓝 x, Complex.normSq (g y) ≠ 0 :=
    (Complex.continuous_normSq.continuousAt.comp hg.continuousAt).eventually
      (isOpen_compl_singleton.eventually_mem (Complex.normSq_pos.mpr hg₀).ne')
  have hEq : (fun y => Real.log (q y)) =ᶠ[𝓝 x] fun y => r (T y) + k y := by
    filter_upwards [hFrame, hMNear, hGNear] with y hy hm' hg'
    rw [hy, Real.log_mul hm' hg']
  rw [complexPotentialCovector_congr hEq]
  have hAdd : complexPotentialCovector (fun y => r (T y) + k y) x =
      complexPotentialCovector (r ∘ T) x + complexPotentialCovector k x := by
    have hSum : HasFDerivAt (fun y => r (T y) + k y)
        (fderiv ℝ (r ∘ T) x + fderiv ℝ k x) x :=
      (hDiff.comp x hTR).hasFDerivAt.add hK.hasFDerivAt
    simp only [complexPotentialCovector, hSum.fderiv, ContinuousLinearMap.add_comp, neg_add]
  rw [hAdd, complexPotentialCovector_comp_of_holomorphic hDiff hT]
  exact congrArg (fun a => (complexPotentialCovector r (T x)).comp (fderiv ℝ T x) + a)
    (complexPotentialCovector_log_normSq_eq hg hg₀)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- Logarithmic differentials turn multiplication of nonvanishing
holomorphic transitions into addition. -/
theorem holomorphicLogarithmicDifferential_mul {g h : E → ℂ} {x : E}
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x) (hg₀ : g x ≠ 0) (hh₀ : h x ≠ 0) :
    holomorphicLogarithmicDifferential (fun y => g y * h y) x =
      holomorphicLogarithmicDifferential g x + holomorphicLogarithmicDifferential h x := by
  change holomorphicLogarithmicDifferential (g * h) x = _
  unfold holomorphicLogarithmicDifferential
  rw [(hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv]
  ext v
  simp only [_root_.smul_apply, _root_.add_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hg₀, hh₀]
  ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
/-- A logarithmic differential pulls back along a complex coordinate map. -/
theorem holomorphicLogarithmicDifferential_comp {g : F → ℂ} {T : E → F} {x : E}
    (hg : DifferentiableAt ℂ g (T x)) (hT : DifferentiableAt ℂ T x) :
    holomorphicLogarithmicDifferential (g ∘ T) x =
      (holomorphicLogarithmicDifferential g (T x)).comp (fderiv ℂ T x) := by
  unfold holomorphicLogarithmicDifferential
  rw [fderiv_comp x hg hT]
  rfl

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
/-- The multiplicative transition identity gives the additive
logarithmic cocycle once both covectors are written in the same coordinates. -/
theorem holomorphicLogarithmicDifferential_cocycle {g l : E → ℂ} {h : F → ℂ} {T : E → F} {x : E}
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h (T x)) (hT : DifferentiableAt ℂ T x)
    (hg₀ : g x ≠ 0) (hh₀ : h (T x) ≠ 0)
    (hNear : l =ᶠ[𝓝 x] fun y => g y * h (T y)) :
    holomorphicLogarithmicDifferential l x = holomorphicLogarithmicDifferential g x +
      (holomorphicLogarithmicDifferential h (T x)).comp (fderiv ℂ T x) := by
  have hL : holomorphicLogarithmicDifferential l x =
      holomorphicLogarithmicDifferential (fun y => g y * h (T y)) x := by
    unfold holomorphicLogarithmicDifferential
    rw [hNear.self_of_nhds, hNear.fderiv_eq (𝕜 := ℂ)]
  exact hL.trans ((holomorphicLogarithmicDifferential_mul hg (hh.comp x hT) hg₀ hh₀).trans
    (congrArg (holomorphicLogarithmicDifferential g x + ·) (holomorphicLogarithmicDifferential_comp hh hT)))

end

end Uniruledness.AbelianCover
