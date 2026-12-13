import Uniruledness.AbelianCover.AnalyticComplexPotential
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Algebra.BigOperators.Pi

/-!
# The complex differential of a real local potential
-/

namespace Uniruledness.AbelianCover

open Complex
open scoped ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private theorem complex_smul_decompose {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] (a : ℂ) (w : W) :
    a • w = a.re • w + a.im • (I • w) := by
  have hs (r : ℝ) (x : W) : (r : ℂ) • x = r • x :=
    IsScalarTower.algebraMap_smul ℂ r x
  calc
    a • w = ((a.re : ℂ) + (a.im : ℂ) * I) • w := congrArg (· • w) (Complex.re_add_im a).symm
    _ = (a.re : ℂ) • w + (a.im : ℂ) • (I • w) := by rw [add_smul, mul_smul]
    _ = a.re • w + a.im • (I • w) := congrArg₂ (· + ·) (hs a.re w) (hs a.im (I • w))

private theorem map_complex_smul_of_map_I (L : E →L[ℝ] F)
    (hI : ∀ v, L (I • v) = I • L v) (a : ℂ) (v : E) :
    L (a • v) = a • L v := by
  calc
    L (a • v) = L (a.re • v + a.im • (I • v)) := congrArg L (complex_smul_decompose a v)
    _ = a.re • L v + a.im • (I • L v) := by rw [L.map_add, L.map_smul, L.map_smul, hI]
    _ = a • L v := (complex_smul_decompose a (L v)).symm

/-- A continuous real-linear map that commutes with multiplication by
`I` is complex-linear. -/
def complexLinearOfCommutesI (L : E →L[ℝ] F)
    (hI : ∀ v, L (I • v) = I • L v) : E →L[ℂ] F where
  __ := L
  map_smul' := map_complex_smul_of_map_I L hI

variable (f : E → ℝ)

/-- Twice the (1,0) differential of a real function evaluated on a
fixed complex tangent direction. -/
def potentialComplexDifferential (a : E) (x : E) : ℂ :=
  (fderiv ℝ f x a : ℂ) - I * (fderiv ℝ f x (I • a) : ℂ)

private def evalComplex (a : E) : (E →L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ a) -
    I • Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (I • a))

omit [IsScalarTower ℝ ℂ E] in
private theorem evalComplex_apply (a : E) (l : E →L[ℝ] ℝ) :
    evalComplex a l = (l a : ℂ) - I * (l (I • a) : ℂ) := rfl

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the conjugate curvature vanishes, each component of the complex
differential satisfies the Cauchy–Riemann equation. -/
theorem potentialComplexDifferential_differentiableAt_of_curvature_eq_zero (a : E) {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hZero : extDeriv (complexPotentialOneForm f) x = 0) :
    DifferentiableAt ℂ (potentialComplexDifferential f a) x := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let L := (evalComplex a).comp H
  have hD : HasFDerivAt (potentialComplexDifferential f a) L x :=
    (evalComplex a).hasFDerivAt.comp x
      (contDiffAt_fderiv_complexPotential hf).differentiableAt_one.hasFDerivAt
  have hSym := hf.isSymmSndFDerivAt (by norm_num)
  have hH (u w : E) : H (I • u) w = H u (I • w) := by
    have h := extDeriv_complexPotentialOneForm_apply hf u w
    rw [hZero] at h
    change 0 = H w (I • u) - H u (I • w) at h
    exact (hSym.eq (I • u) w).trans (sub_eq_zero.mp h.symm)
  have hII (u : E) : I • (I • u) = -u := by
    rw [← mul_smul, I_mul_I, neg_one_smul]
  have hLI (u : E) : L (I • u) = I • L u := by
    change evalComplex a (H (I • u)) = I * evalComplex a (H u)
    rw [evalComplex_apply, evalComplex_apply, hH u a, hH u (I • a), hII, map_neg, ofReal_neg]
    rw [mul_sub, ← mul_assoc, I_mul_I]
    ring
  let LC := complexLinearOfCommutesI L hLI
  have hLC : LC.restrictScalars ℝ = L := by
    ext v
    rfl
  exact (hasFDerivAt_of_restrictScalars ℝ hD hLC).differentiableAt

/-- For a holomorphic real-part potential its complex differential is the
ordinary complex differential of the holomorphic function. -/
theorem potentialComplexDifferential_realPart {g : E → ℂ} {x : E}
    (hg : DifferentiableAt ℂ g x) (a : E) :
    potentialComplexDifferential (fun y => (g y).re) a x = fderiv ℂ g x a := by
  let L := fderiv ℂ g x
  have hr : fderiv ℝ (fun y => (g y).re) x =
      Complex.reCLM.comp (L.restrictScalars ℝ) :=
    (Complex.reCLM.hasFDerivAt.comp x (hg.hasFDerivAt.restrictScalars ℝ)).fderiv
  unfold potentialComplexDifferential
  rw [hr]
  change ((L a).re : ℂ) - I * ((L (I • a)).re : ℂ) = L a
  rw [L.map_smul, smul_eq_mul, I_mul_re, ofReal_neg, mul_neg, sub_neg_eq_add, mul_comm I]
  exact re_add_im _

/-- Twice the (1,0) differential of a real potential, as a covector. -/
def potentialComplexCovector (x : E) : E →L[ℂ] ℂ := by
  let L := ofRealCLM.comp (fderiv ℝ f x) + I • ofRealCLM.comp (complexPotentialCovector f x)
  have hL (a : E) : L a = potentialComplexDifferential f a x := by
    change (fderiv ℝ f x a : ℂ) + I * ((-(fderiv ℝ f x (I • a)) : ℝ) : ℂ) = _
    rw [ofReal_neg, mul_neg, potentialComplexDifferential, sub_eq_add_neg]
  have hI (a : E) : L (I • a) = I • L a := by
    rw [hL, hL]
    unfold potentialComplexDifferential
    rw [← mul_smul, I_mul_I, neg_one_smul, map_neg, ofReal_neg, smul_eq_mul,
      mul_sub, ← mul_assoc, I_mul_I]
    ring
  exact complexLinearOfCommutesI L hI

@[simp]
theorem potentialComplexCovector_apply (x a : E) :
    potentialComplexCovector f x a = potentialComplexDifferential f a x := by
  change (fderiv ℝ f x a : ℂ) + I * ((-(fderiv ℝ f x (I • a)) : ℝ) : ℂ) = _
  rw [ofReal_neg, mul_neg, potentialComplexDifferential, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
private theorem covector_eq_sum_coordinate {n : ℕ} (L : (Fin n → ℂ) →L[ℂ] ℂ) :
    L = ∑ j : Fin n, L (Pi.single j 1) • ContinuousLinearMap.proj j := by
  ext a
  have ha : a = ∑ j : Fin n, a j • Pi.single j (1 : ℂ) := pi_eq_sum_univ' a
  calc
    L a = ∑ j : Fin n, a j • L (Pi.single j 1) := by
      conv_lhs => rw [ha]
      rw [map_sum]
      simp only [map_smul]
    _ = (∑ j : Fin n, L (Pi.single j 1) • ContinuousLinearMap.proj j) a := by
      simp only [sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

/-- The complex covector of a smooth local potential is smooth. -/
theorem potentialComplexCovector_contDiffAt {n : ℕ} {p : (Fin n → ℂ) → ℝ}
    {x : Fin n → ℂ} (hp : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (potentialComplexCovector p) x := by
  have hDeriv : ContDiffAt ℝ ∞ (fderiv ℝ p) x := hp.fderiv_right (by simp)
  have hEval (j : Fin n) : ContDiffAt ℝ ∞
      (fun y => potentialComplexCovector p y (Pi.single j (1 : ℂ))) x := by
    simpa only [Function.comp_def, potentialComplexCovector_apply, evalComplex_apply, potentialComplexDifferential] using
      (evalComplex (Pi.single j (1 : ℂ))).contDiff.contDiffAt.comp x hDeriv
  have hSum : potentialComplexCovector p = fun y =>
      ∑ j : Fin n, potentialComplexCovector p y (Pi.single j 1) •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j) := by
    funext y
    exact covector_eq_sum_coordinate _
  rw [hSum]
  exact ContDiffAt.sum fun j _ => (hEval j).smul contDiffAt_const

/-- On a finite complex coordinate space, the covector itself is
holomorphic wherever the real potential is pluriharmonic. -/
theorem potentialComplexCovector_differentiableAt_of_curvature_eq_zero {n : ℕ} {p : (Fin n → ℂ) → ℝ}
    {x : Fin n → ℂ} (hp : ContDiffAt ℝ 2 p x) (hZero : extDeriv (complexPotentialOneForm p) x = 0) :
    DifferentiableAt ℂ (potentialComplexCovector p) x := by
  have h (j : Fin n) : DifferentiableAt ℂ
      (fun y => potentialComplexCovector p y (Pi.single j (1 : ℂ))) x := by
    simp only [potentialComplexCovector_apply]
    exact potentialComplexDifferential_differentiableAt_of_curvature_eq_zero p _ hp hZero
  have hsum : potentialComplexCovector p = fun y =>
      ∑ j : Fin n, potentialComplexCovector p y (Pi.single j 1) • ContinuousLinearMap.proj j := by
    funext y
    exact covector_eq_sum_coordinate _
  rw [hsum]
  exact DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ =>
    (h j).smul (differentiableAt_const (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j)))

end

end Uniruledness.AbelianCover
