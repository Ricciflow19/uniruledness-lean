import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# The Hermitian connection coefficient in a complex coordinate
-/

namespace Uniruledness.AbelianCover

open Complex Filter Set
open scoped Topology

noncomputable section

/-- The coefficient of (dz) in the complex ((1,0)) differential
of a real potential. -/
def complexPotentialDz (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((fderiv ℝ f z 1 : ℝ) - Complex.I * (fderiv ℝ f z Complex.I : ℝ)) / 2

theorem complexPotentialDz_add {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    complexPotentialDz (fun w => f w + g w) z = complexPotentialDz f z + complexPotentialDz g z := by
  change complexPotentialDz (f + g) z = _
  simp only [complexPotentialDz, fderiv_add hf hg, ContinuousLinearMap.add_apply, Complex.ofReal_add]
  ring

theorem complexPotentialDz_const_mul {f : ℂ → ℝ} {z : ℂ} (c : ℝ) (hf : DifferentiableAt ℝ f z) :
    complexPotentialDz (fun w => c * f w) z = (c : ℂ) * complexPotentialDz f z := by
  have h := hf.hasFDerivAt.const_mul c
  rw [complexPotentialDz, h.fderiv, complexPotentialDz]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient of (dz) pulls back by the ordinary complex
derivative of the holomorphic change of coordinates. -/
theorem complexPotentialDz_comp {f : ℂ → ℝ} {u : ℂ → ℂ} {z d : ℂ}
    (hf : DifferentiableAt ℝ f (u z)) (hu : HasDerivAt u d z) :
    complexPotentialDz (f ∘ u) z = complexPotentialDz f (u z) * d := by
  let L := fderiv ℝ f (u z)
  let D := ((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ
  have hD : HasFDerivAt u D z := hu.hasFDerivAt.restrictScalars ℝ
  have hF : HasFDerivAt (f ∘ u) (L.comp D) z := hf.hasFDerivAt.comp z hD
  have hL (v : ℂ) : L v = v.re * L 1 + v.im * L Complex.I := by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im v).symm
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
  simp only [complexPotentialDz, hF.fderiv]
  change (((L ((1 : ℂ) * d) : ℝ) : ℂ) - Complex.I * (L (Complex.I * d) : ℝ)) / 2 =
    (((L 1 : ℝ) : ℂ) - Complex.I * (L Complex.I : ℝ)) / 2 * d
  rw [one_mul, hL d, hL (Complex.I * d)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq] <;> ring

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ((1,0)) differential of twice the real part of a
holomorphic function has its complex derivative as coefficient. -/
theorem complexPotentialDz_two_real_of_hasDerivAt {g : ℂ → ℂ} {z d : ℂ} (hg : HasDerivAt g d z) :
    complexPotentialDz (fun w => 2 * (g w).re) z = d := by
  let L : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.reCLM
  let D := ((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ
  have hD : HasFDerivAt g D z := hg.hasFDerivAt.restrictScalars ℝ
  have hF : HasFDerivAt (fun w => 2 * (g w).re) (L.comp D) z := L.hasFDerivAt.comp z hD
  rw [complexPotentialDz, hF.fderiv]
  change (((2 * ((1 : ℂ) * d).re : ℝ) : ℂ) - Complex.I * (2 * (Complex.I * d).re : ℝ)) / 2 = d
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.normSq] <;> ring

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero holomorphic frame change contributes exactly its
logarithmic derivative to the Hermitian connection coefficient. -/
theorem complexPotentialDz_log_normSq {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (h₀ : g z ≠ 0) :
    complexPotentialDz (fun w => Real.log (Complex.normSq (g w))) z = deriv g z / g z := by
  let q (w : ℂ) := g w / g z
  have hQ : AnalyticAt ℂ q z := hg.div_const
  have hOne : q z = 1 := div_self h₀
  have hQ₀ : q z ∈ slitPlane := hOne.symm ▸ one_mem_slitPlane
  let l (w : ℂ) := Complex.log (q w) + Complex.log (g z)
  have hD : HasDerivAt l (deriv g z / g z) z := by
    have h := ((hg.differentiableAt.hasDerivAt.div_const (g z)).clog hQ₀).add_const (Complex.log (g z))
    change HasDerivAt l (deriv g z / g z / q z) z at h
    rwa [hOne, div_one] at h
  have hNear : ∀ᶠ w in 𝓝 z, q w ∈ slitPlane :=
    hQ.continuousAt.eventually (isOpen_slitPlane.eventually_mem hQ₀)
  have hEq : (fun w => Real.log (Complex.normSq (g w))) =ᶠ[𝓝 z] fun w => 2 * (l w).re := by
    filter_upwards [hNear] with w hw
    have hExp : Complex.exp (l w) = g w := by
      change Complex.exp (Complex.log (q w) + Complex.log (g z)) = g w
      rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero hw), Complex.exp_log h₀]
      exact div_mul_cancel₀ _ h₀
    rw [← hExp, Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add, Real.log_exp, two_mul]
  have hDeriv := (hEq.fderiv (𝕜 := ℝ)).self_of_nhds
  calc
    _ = complexPotentialDz (fun w => 2 * (l w).re) z := by simp only [complexPotentialDz, hDeriv]
    _ = _ := complexPotentialDz_two_real_of_hasDerivAt hD

set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Chern connection coefficient of a positive metric weight
transforms by the logarithmic derivative of a holomorphic frame change. -/
theorem hermitianConnectionDz_change {m : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hm : DifferentiableAt ℝ m z) (hm₀ : 0 < m z) (hg : AnalyticAt ℂ g z) (h₀ : g z ≠ 0) :
    complexPotentialDz (fun w => Real.log (m w * Complex.normSq (g w))) z =
      complexPotentialDz (fun w => Real.log (m w)) z + deriv g z / g z := by
  let f (w : ℂ) := Real.log (m w)
  let k (w : ℂ) := Real.log (Complex.normSq (g w))
  have hNorm {u : ℂ} (hu : u ≠ 0) : Complex.normSq u ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hgR : DifferentiableAt ℝ g z := hg.differentiableAt.restrictScalars ℝ
  have hRe : DifferentiableAt ℝ (fun w => (g w).re) z := Complex.reCLM.differentiableAt.comp z hgR
  have hIm : DifferentiableAt ℝ (fun w => (g w).im) z := Complex.imCLM.differentiableAt.comp z hgR
  have hN : DifferentiableAt ℝ (fun w => Complex.normSq (g w)) z := (hRe.mul hRe).add (hIm.mul hIm)
  have hF : DifferentiableAt ℝ f z := hm.log hm₀.ne'
  have hK : DifferentiableAt ℝ k z := hN.log (hNorm h₀)
  have hPos : ∀ᶠ v in 𝓝 (m z), v ∈ Ioi (0 : ℝ) := isOpen_Ioi.eventually_mem hm₀
  have hNear : (fun w => Real.log (m w * Complex.normSq (g w))) =ᶠ[𝓝 z] fun w => f w + k w := by
    filter_upwards [hm.continuousAt.eventually hPos,
      hg.continuousAt.eventually (isOpen_compl_singleton.eventually_mem h₀)] with w hw hgw
    change 0 < m w at hw
    exact Real.log_mul hw.ne' (hNorm hgw)
  have hDeriv := (hNear.fderiv (𝕜 := ℝ)).self_of_nhds
  calc
    _ = complexPotentialDz (fun w => f w + k w) z := by simp only [complexPotentialDz, hDeriv]
    _ = _ := (complexPotentialDz_add hF hK).trans
      (congrArg (complexPotentialDz f z + ·) (complexPotentialDz_log_normSq hg h₀))

end

end Uniruledness.AbelianCover
