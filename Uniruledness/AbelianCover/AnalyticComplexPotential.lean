import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exterior derivatives of locally holomorphic real potentials
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap Filter
open scoped ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private def complexStructure : E →L[ℝ] E :=
  ((Complex.I • (1 : E →L[ℂ] E)) : E →L[ℂ] E).restrictScalars ℝ

/-- The real one-form `dᶜf = -df ∘ J` in complex linear coordinates. -/
def complexPotentialOneForm (f : E → ℝ) (x : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 (-((fderiv ℝ f x).comp complexStructure))

/-- The continuous linear map underlying the conjugate differential. -/
def complexPotentialCovector (f : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  -((fderiv ℝ f x).comp complexStructure)

@[simp]
theorem complexPotentialCovector_to_oneForm (f : E → ℝ) (x : E) :
    ofSubsingleton ℝ E ℝ 0 (complexPotentialCovector f x) = complexPotentialOneForm f x :=
  rfl

/-- Germ equality of functions gives equality of their conjugate differentials. -/
theorem complexPotentialCovector_congr {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    complexPotentialCovector f x = complexPotentialCovector g x := by
  rw [complexPotentialCovector, complexPotentialCovector, h.fderiv_eq (𝕜 := ℝ)]

/-- The conjugate covector loses one derivative from its real potential. -/
theorem complexPotentialCovector_contDiffOn_of_succ {r : ℕ∞ω} {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (r + 1) f U) :
    ContDiffOn ℝ r (complexPotentialCovector f) U := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip complexStructure
  have hd : ContDiffOn ℝ r (fderiv ℝ f) U := hf.fderiv_of_isOpen hU le_rfl
  exact (L.contDiff.comp_contDiffOn hd).neg

/-- A twice smoothly differentiable potential has a continuously
differentiable conjugate covector in the same coordinates. -/
theorem complexPotentialCovector_contDiffOn {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (complexPotentialCovector f) U := by
  apply complexPotentialCovector_contDiffOn_of_succ hU
  rwa [show (1 : ℕ∞ω) + 1 = 2 by norm_num]

private def imaginaryPotentialZeroForm (g : E → ℂ) (x : E) : E [⋀^Fin 0]→L[ℝ] ℝ :=
  constOfIsEmpty ℝ E (Fin 0) ((g x).im)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Cauchy–Riemann equations identify the conjugate differential of a
holomorphic real part with the exact differential of its imaginary part. -/
theorem complexPotentialOneForm_real_part_eq_exact {g : E → ℂ} {x : E}
    (h : DifferentiableAt ℂ g x) :
    complexPotentialOneForm (fun y => (g y).re) x = extDeriv (imaginaryPotentialZeroForm g) x := by
  let L := fderiv ℂ g x
  have hL : HasFDerivAt g (L.restrictScalars ℝ) x :=
    h.hasFDerivAt.restrictScalars ℝ
  have hRe : fderiv ℝ (fun y => (g y).re) x = Complex.reCLM.comp (L.restrictScalars ℝ) :=
    (Complex.reCLM.hasFDerivAt.comp x hL).fderiv
  have hIm : fderiv ℝ (fun y => (g y).im) x = Complex.imCLM.comp (L.restrictScalars ℝ) :=
    (Complex.imCLM.hasFDerivAt.comp x hL).fderiv
  unfold complexPotentialOneForm imaginaryPotentialZeroForm
  rw [extDeriv_constOfIsEmpty, hRe, hIm]
  congr 1
  ext v
  change -(L (Complex.I • v)).re = (L v).im
  rw [map_smul]
  simp [Complex.mul_re, smul_eq_mul]

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior derivative of the conjugate differential of a
locally holomorphic real potential is zero. -/
theorem extDeriv_complexPotentialOneForm_real_part_eq_zero {g : E → ℂ} {x : E}
    (hHol : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y)
    (hIm : ContDiffAt ℝ (minSmoothness ℝ 2) (fun y => (g y).im) x) :
    extDeriv (complexPotentialOneForm (fun y => (g y).re)) x = 0 := by
  have hNear : complexPotentialOneForm (fun y => (g y).re) =ᶠ[𝓝 x]
      extDeriv (imaginaryPotentialZeroForm g) :=
    hHol.mono fun _ hy => complexPotentialOneForm_real_part_eq_exact hy
  rw [hNear.extDeriv_eq]
  apply extDeriv_extDeriv_apply _ le_rfl
  let c := constOfIsEmptyLIE ℝ E ℝ (Fin 0)
  exact c.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hIm

set_option maxHeartbeats 9600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real curvature term contributed by the squared norm of a
nonzero holomorphic change of frame vanishes. -/
theorem extDeriv_complexPotentialOneForm_log_normSq_eq_zero {g : E → ℂ} {x : E}
    (hg : AnalyticAt ℂ g x) (h₀ : g x ≠ 0) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (Complex.normSq (g y)))) x = 0 := by
  let q (y : E) := g y / g x
  have hQ : AnalyticAt ℂ q x := hg.div_const
  have hQ₀ : q x ∈ slitPlane := by
    change g x / g x ∈ slitPlane
    rw [div_self h₀]
    exact one_mem_slitPlane
  let l (y : E) := Complex.log (q y) + Complex.log (g x)
  have hL : AnalyticAt ℂ l x := (hQ.clog hQ₀).add analyticAt_const
  let b (y : E) : ℂ := 2 * l y
  have hB : AnalyticAt ℂ b x := analyticAt_const.mul hL
  have hNear : ∀ᶠ y in 𝓝 x, q y ∈ slitPlane :=
    hQ.continuousAt.eventually (isOpen_slitPlane.eventually_mem hQ₀)
  have hEq : (fun y => Real.log (Complex.normSq (g y))) =ᶠ[𝓝 x] fun y => (b y).re := by
    filter_upwards [hNear] with y hy
    have hExp : Complex.exp (l y) = g y := by
      change Complex.exp (Complex.log (q y) + Complex.log (g x)) = _
      rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero hy), Complex.exp_log h₀]
      exact div_mul_cancel₀ _ h₀
    rw [← hExp, Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add, Real.log_exp]
    simp [b, Complex.mul_re, two_mul]
  have hDeriv : fderiv ℝ (fun y => Real.log (Complex.normSq (g y))) =ᶠ[𝓝 x]
      fderiv ℝ (fun y => (b y).re) := hEq.fderiv
  have hForm : complexPotentialOneForm (fun y => Real.log (Complex.normSq (g y))) =ᶠ[𝓝 x]
      complexPotentialOneForm (fun y => (b y).re) := by
    filter_upwards [hDeriv] with y hy
    simp only [complexPotentialOneForm, hy]
  rw [hForm.extDeriv_eq]
  apply extDeriv_complexPotentialOneForm_real_part_eq_zero (g := b) (x := x)
    (hB.eventually_analyticAt.mono fun _ hy => hy.differentiableAt)
  have hDiff : ContDiffAt ℂ (minSmoothness ℝ 2) b x := hB.contDiffAt
  exact Complex.imCLM.contDiff.contDiffAt.comp x (hDiff.restrict_scalars ℝ)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The differential of a twice continuously differentiable real potential is C¹. -/
theorem contDiffAt_fderiv_complexPotential {f : E → ℝ} {x : E}
    (h : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
  obtain ⟨S, hS, hCont⟩ := h.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨U, hU, hOpen, hx⟩ := mem_nhds_iff.mp hS
  have hOn : ContDiffOn ℝ 2 f U := hCont.mono hU
  exact (hOn.fderiv_of_isOpen hOpen (by norm_num)).contDiffAt (hOpen.mem_nhds hx)

/-- A twice differentiable potential has a differentiable conjugate differential. -/
theorem differentiableAt_complexPotentialOneForm {f : E → ℝ} {x : E}
    (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (complexPotentialOneForm f) x := by
  have hD := contDiffAt_fderiv_complexPotential h
  let P : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip complexStructure
  have hP : DifferentiableAt ℝ (fun y => P (fderiv ℝ f y)) x :=
    P.differentiableAt.comp x hD.differentiableAt_one
  let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact L.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x hP.neg

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior derivative of the conjugate differential is the
antisymmetrization of the Hessian with one complex-structure factor. -/
theorem extDeriv_complexPotentialOneForm_apply {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    extDeriv (complexPotentialOneForm f) x ![v, w] =
      fderiv ℝ (fderiv ℝ f) x w (Complex.I • v) - fderiv ℝ (fderiv ℝ f) x v (Complex.I • w) := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have hD := (contDiffAt_fderiv_complexPotential hf).differentiableAt_one
  have hEval (u : E) : HasFDerivAt (fun y => complexPotentialOneForm f y (fun _ => u))
      (-(ContinuousLinearMap.apply ℝ ℝ (Complex.I • u)).comp H) x := by
    let L := ContinuousLinearMap.apply ℝ ℝ (Complex.I • u)
    change HasFDerivAt (fun y => -L (fderiv ℝ f y)) (-(L.comp H)) x
    exact (L.hasFDerivAt.comp x hD.hasFDerivAt).neg
  have hW : (0 : Fin 2).removeNth ![v, w] = fun _ => w := by
    funext j
    fin_cases j
    rfl
  have hV : (1 : Fin 2).removeNth ![v, w] = fun _ => v := by
    funext j
    fin_cases j
    rfl
  rw [extDeriv_apply (differentiableAt_complexPotentialOneForm hf), Fin.sum_univ_two,
    hW, hV, (hEval w).fderiv, (hEval v).fderiv]
  change (-1 : ℤ) ^ (0 : ℕ) • (-H v (Complex.I • w)) + (-1 : ℤ) ^ (1 : ℕ) • (-H w (Complex.I • v)) = _
  simp only [pow_zero, pow_one, one_smul, neg_smul]
  ring

/-- The curvature form of a real potential has type `(1,1)`. -/
theorem extDeriv_complexPotentialOneForm_complexStructure_invariant {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    extDeriv (complexPotentialOneForm f) x ![Complex.I • v, Complex.I • w] =
      extDeriv (complexPotentialOneForm f) x ![v, w] := by
  rw [extDeriv_complexPotentialOneForm_apply hf, extDeriv_complexPotentialOneForm_apply hf]
  have hJ (u : E) : Complex.I • (Complex.I • u) = -u := by
    rw [← mul_smul, Complex.I_mul_I, neg_one_smul]
  have hSym := hf.isSymmSndFDerivAt (by norm_num)
  rw [hJ v, hJ w, map_neg, map_neg, hSym.eq (Complex.I • w) v, hSym.eq (Complex.I • v) w]
  ring

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exterior differentiation of these potential forms is additive
for twice continuously differentiable potentials. -/
theorem extDeriv_complexPotentialOneForm_add {f g : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    extDeriv (complexPotentialOneForm (fun y => f y + g y)) x =
      extDeriv (complexPotentialOneForm f) x + extDeriv (complexPotentialOneForm g) x := by
  have hEq : complexPotentialOneForm (fun y => f y + g y) =ᶠ[𝓝 x]
      (fun y => complexPotentialOneForm f y + complexPotentialOneForm g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hfy hgy
    have h := fderiv_add (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
    let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
    change L (-((fderiv ℝ (f + g) y).comp complexStructure)) =
      L (-((fderiv ℝ f y).comp complexStructure)) + L (-((fderiv ℝ g y).comp complexStructure))
    rw [h, ← map_add]
    congr 1
    ext v
    simp [add_comm]
  rw [hEq.extDeriv_eq]
  exact extDeriv_fun_add (differentiableAt_complexPotentialOneForm hf)
    (differentiableAt_complexPotentialOneForm hg)

/-- Multiplying a potential by a real constant multiplies its
conjugate differential by the same constant. -/
theorem complexPotentialOneForm_const_mul {f : E → ℝ} {x : E}
    (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    complexPotentialOneForm (fun y => c * f y) x = c • complexPotentialOneForm f x := by
  have h := hf.hasFDerivAt.const_mul c
  let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  change L (-((fderiv ℝ (fun y => c * f y) x).comp complexStructure)) =
    c • L (-((fderiv ℝ f x).comp complexStructure))
  rw [h.fderiv, ← map_smul]
  congr 1
  ext v
  simp [mul_neg]

/-- The curvature of a potential scales by the constant multiplying
the potential. -/
theorem extDeriv_complexPotentialOneForm_const_mul {f : E → ℝ} {x : E}
    (c : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    extDeriv (complexPotentialOneForm (fun y => c * f y)) x =
      c • extDeriv (complexPotentialOneForm f) x := by
  have hNear : complexPotentialOneForm (fun y => c * f y) =ᶠ[𝓝 x]
      fun y => c • complexPotentialOneForm f y := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact complexPotentialOneForm_const_mul c (hy.differentiableAt (by norm_num))
  rw [hNear.extDeriv_eq]
  change extDeriv (c • complexPotentialOneForm f) x = _
  exact extDeriv_smul c (complexPotentialOneForm f)

/-- The potential curvature is closed wherever the potential is
three times continuously differentiable. -/
theorem extDeriv_complexPotentialCurvature_eq_zero {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) :
    extDeriv (extDeriv (complexPotentialOneForm f)) x = 0 := by
  obtain ⟨S, hS, hCont⟩ := hf.contDiffOn (m := 3) le_rfl (by norm_num)
  obtain ⟨U, hU, hOpen, hx⟩ := mem_nhds_iff.mp hS
  have hOn : ContDiffOn ℝ 3 f U := hCont.mono hU
  have hD : ContDiffAt ℝ 2 (fderiv ℝ f) x :=
    (hOn.fderiv_of_isOpen hOpen (by norm_num)).contDiffAt (hOpen.mem_nhds hx)
  let P : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip complexStructure
  let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have hOne : ContDiffAt ℝ 2 (complexPotentialOneForm f) x :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((P.contDiff.contDiffAt.comp x hD).neg)
  exact extDeriv_extDeriv_apply hOne (by norm_num)

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local Hermitian curvature is preserved under multiplication
of the frame by a nonzero holomorphic function. -/
theorem hermitianCurvature_eq_of_holomorphic_frame_change {m : E → ℝ} {g : E → ℂ} {x : E}
    (hm : ContDiffAt ℝ 2 m x) (hm₀ : 0 < m x) (hg : AnalyticAt ℂ g x) (h₀ : g x ≠ 0) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (m y * Complex.normSq (g y)))) x =
      extDeriv (complexPotentialOneForm (fun y => Real.log (m y))) x := by
  let f (y : E) := Real.log (m y)
  let k (y : E) := Real.log (Complex.normSq (g y))
  have hf : ContDiffAt ℝ 2 f x := hm.log hm₀.ne'
  have hgR : ContDiffAt ℝ 2 g x := hg.contDiffAt.restrict_scalars ℝ
  have hre : ContDiffAt ℝ 2 (fun y => (g y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hgR
  have him : ContDiffAt ℝ 2 (fun y => (g y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hgR
  have hN : ContDiffAt ℝ 2 (fun y => Complex.normSq (g y)) x := (hre.mul hre).add (him.mul him)
  have hNorm {z : ℂ} (hz : z ≠ 0) : Complex.normSq z ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hk : ContDiffAt ℝ 2 k x := hN.log (hNorm h₀)
  have hPos : ∀ᶠ v in 𝓝 (m x), v ∈ Set.Ioi (0 : ℝ) :=
    isOpen_Ioi.eventually_mem hm₀
  have hmN : ∀ᶠ y in 𝓝 x, 0 < m y := hm.continuousAt.eventually hPos
  have hgN : ∀ᶠ y in 𝓝 x, g y ≠ 0 :=
    hg.continuousAt.eventually (isOpen_compl_singleton.eventually_mem h₀)
  have hEq : (fun y => Real.log (m y * Complex.normSq (g y))) =ᶠ[𝓝 x] fun y => f y + k y := by
    filter_upwards [hmN, hgN] with y hmy hgy
    exact Real.log_mul hmy.ne' (hNorm hgy)
  have hDeriv := hEq.fderiv (𝕜 := ℝ)
  have hForms :
      complexPotentialOneForm (fun y => Real.log (m y * Complex.normSq (g y))) =ᶠ[𝓝 x]
        complexPotentialOneForm (fun y => f y + k y) := by
    filter_upwards [hDeriv] with y hy
    simp only [complexPotentialOneForm, hy]
  rw [hForms.extDeriv_eq, extDeriv_complexPotentialOneForm_add hf hk]
  change _ + extDeriv (complexPotentialOneForm (fun y => Real.log (Complex.normSq (g y)))) x = _
  rw [extDeriv_complexPotentialOneForm_log_normSq_eq_zero hg h₀, add_zero]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The conjugate differential commutes with pullback along a
holomorphic map. -/
theorem complexPotentialOneForm_comp_of_holomorphic {f : F → ℝ} {u : E → F} {x : E}
    (hf : DifferentiableAt ℝ f (u x)) (hu : DifferentiableAt ℂ u x) :
    complexPotentialOneForm (f ∘ u) x =
      (complexPotentialOneForm f (u x)).compContinuousLinearMap (fderiv ℝ u x) := by
  let L := fderiv ℂ u x
  have huR : HasFDerivAt u (L.restrictScalars ℝ) x := hu.hasFDerivAt.restrictScalars ℝ
  have hComp := (hf.hasFDerivAt.comp x huR).fderiv
  unfold complexPotentialOneForm
  rw [hComp, huR.fderiv]
  ext v
  change -(fderiv ℝ f (u x)) (L (Complex.I • v 0)) =
    -(fderiv ℝ f (u x)) (Complex.I • L (v 0))
  rw [map_smul]

/-- The conjugate covector commutes with holomorphic coordinate changes. -/
theorem complexPotentialCovector_comp_of_holomorphic {f : F → ℝ} {u : E → F} {x : E}
    (hf : DifferentiableAt ℝ f (u x)) (hu : DifferentiableAt ℂ u x) :
    complexPotentialCovector (f ∘ u) x =
      (complexPotentialCovector f (u x)).comp (fderiv ℝ u x) := by
  ext v
  have h := complexPotentialOneForm_comp_of_holomorphic hf hu
  exact congrArg (fun a : E [⋀^Fin 1]→L[ℝ] ℝ => a (fun _ => v)) h

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The curvature of a smooth potential pulls back along a
holomorphic map as a two-form. -/
theorem extDeriv_complexPotentialOneForm_comp_of_holomorphic [CompleteSpace F]
    {f : F → ℝ} {u : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f (u x)) (hu : AnalyticAt ℂ u x) :
    extDeriv (complexPotentialOneForm (f ∘ u)) x =
      (extDeriv (complexPotentialOneForm f) (u x)).compContinuousLinearMap (fderiv ℝ u x) := by
  have hF : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (u y) :=
    (hu.continuousAt.eventually (hf.eventually (by norm_num))).mono
      fun _ hy => hy.differentiableAt (by norm_num)
  have hU : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ u y :=
    hu.eventually_analyticAt.mono fun _ hy => hy.differentiableAt
  have hEq : complexPotentialOneForm (f ∘ u) =ᶠ[𝓝 x]
      fun y => (complexPotentialOneForm f (u y)).compContinuousLinearMap (fderiv ℝ u y) := by
    filter_upwards [hF, hU] with _ hfy huy
    exact complexPotentialOneForm_comp_of_holomorphic hfy huy
  rw [hEq.extDeriv_eq]
  have hSmooth : ContDiffAt ℂ (minSmoothness ℝ 2) u x := hu.contDiffAt
  exact extDeriv_pullback (differentiableAt_complexPotentialOneForm hf)
    (hSmooth.restrict_scalars ℝ) le_rfl

end

end Uniruledness.AbelianCover
