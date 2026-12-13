import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Uniruledness.AbelianCover.DeterminantFirstJet

/-!
# Differentiating a metric determinant along a real curve
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {𝕂 : Type*} [RCLike 𝕂]

private def differentiableAtRing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : E) : Subring (E → 𝕂) where
  carrier := {f | DifferentiableAt ℝ f s}
  zero_mem' := differentiableAt_const 0
  one_mem' := differentiableAt_const 1
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  neg_mem' := fun hf => hf.neg

private def differentiableAtMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → Matrix I I 𝕂) (s : E) (hH : ∀ i j, DifferentiableAt ℝ (fun t => H t i j) s) :
    Matrix I I (differentiableAtRing (𝕂 := 𝕂) s) := fun i j => ⟨fun t => H t i j, hH i j⟩

private theorem differentiableAtMatrix_det_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → Matrix I I 𝕂) (s : E) (hH : ∀ i j, DifferentiableAt ℝ (fun t => H t i j) s) :
    (differentiableAtMatrix H s hH).det.val = fun t => (H t).det := by
  funext t
  let eval : differentiableAtRing (𝕂 := 𝕂) s →+* 𝕂 :=
    { toFun := fun f => f.val t
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact eval.map_det (differentiableAtMatrix H s hH)

private def realCurveFirstJet (s : ℝ) : differentiableAtRing (𝕂 := 𝕂) s →+* DualNumber 𝕂 where
  toFun f := ⟨f.val s, deriv f.val s⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' f g := by
    apply TrivSqZeroExt.ext
    · rfl
    · change deriv (f.val + g.val) s = deriv f.val s + deriv g.val s
      exact deriv_add f.property g.property
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · rfl
    · change deriv (f.val * g.val) s = f.val s * deriv g.val s + deriv f.val s * g.val s
      rw [deriv_mul f.property g.property, add_comm]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Jacobi's identity along a real differentiable curve of real or complex matrices. -/
theorem matrixDet_hasDerivAt_realCurve (H : ℝ → Matrix I I 𝕂) (s : ℝ)
    (hH : ∀ i j, DifferentiableAt ℝ (fun t => H t i j) s) (h₀ : IsUnit (H s).det) :
    HasDerivAt (fun t => (H t).det)
      ((H s).det * ((H s)⁻¹ * Matrix.of (fun i j => deriv (fun t => H t i j) s)).trace) s := by
  let R := differentiableAtRing (𝕂 := 𝕂) s
  let A : Matrix I I R := differentiableAtMatrix H s hH
  let D : Matrix I I 𝕂 := fun i j => deriv (fun t => H t i j) s
  have hDet : (A.det : R).val = fun t => (H t).det := differentiableAtMatrix_det_val H s hH
  have hDiff : DifferentiableAt ℝ (fun t => (H t).det) s := hDet ▸ A.det.property
  have hJet : TrivSqZeroExt.snd ((realCurveFirstJet s) A.det) =
      TrivSqZeroExt.snd (A.map (realCurveFirstJet s)).det :=
    congrArg TrivSqZeroExt.snd ((realCurveFirstJet s).map_det A)
  have hDeriv : deriv (fun t => (H t).det) s = (H s).det * ((H s)⁻¹ * D).trace := by
    change deriv A.det.val s =
      TrivSqZeroExt.snd (Matrix.det (R := DualNumber 𝕂) (fun i j => ⟨H s i j, D i j⟩)) at hJet
    rw [hDet, dualNumberDeterminant_snd, mixedDeterminant_coeff_one _ _ h₀] at hJet
    exact hJet
  exact hDeriv ▸ hDiff.hasDerivAt

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a positive determinant density, its logarithmic derivative is
the real part of the determinant-weighted relative trace divided by the density. -/
theorem realLogDeterminant_hasDerivAt_realCurve (H : ℝ → Matrix I I ℂ) (s : ℝ)
    (hH : ∀ i j, DifferentiableAt ℝ (fun t => H t i j) s) (h₀ : 0 < (H s).det.re) :
    HasDerivAt (fun t => Real.log (H t).det.re)
      ((((H s).det * ((H s)⁻¹ * Matrix.of (fun i j => deriv (fun t => H t i j) s)).trace).re) /
        (H s).det.re) s := by
  have hNZ : (H s).det ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h₀
    exact (lt_irrefl _ h₀)
  have hD := matrixDet_hasDerivAt_realCurve H s hH (isUnit_iff_ne_zero.mpr hNZ)
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hD
  exact hR.log h₀.ne'

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the logarithmic density of a Hermitian metric is
the real part of the relative trace of its derivative. -/
theorem realLogHermitianDeterminant_hasDerivAt_realCurve (H : ℝ → Matrix I I ℂ) (s : ℝ)
    (hH : ∀ i j, DifferentiableAt ℝ (fun t => H t i j) s) (hHermitian : Matrix.IsHermitian (H s))
    (h₀ : 0 < (H s).det.re) :
    HasDerivAt (fun t => Real.log (H t).det.re)
      (((H s)⁻¹ * Matrix.of (fun i j => deriv (fun t => H t i j) s)).trace.re) s := by
  let M := (H s)⁻¹ * Matrix.of (fun i j => deriv (fun t => H t i j) s)
  have hSelf : star (H s).det = (H s).det := by
    have hEq : Matrix.conjTranspose (H s) = H s := hHermitian
    rw [← Matrix.det_conjTranspose, hEq]
  have hImag : (H s).det.im = 0 := by
    have h := congrArg Complex.im hSelf
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hD := realLogDeterminant_hasDerivAt_realCurve H s hH h₀
  have hEq : ((H s).det * M.trace).re / (H s).det.re = M.trace.re := by
    rw [Complex.mul_re, hImag, zero_mul, sub_zero, mul_comm (H s).det.re M.trace.re]
    exact mul_div_cancel_right₀ _ h₀.ne'
  exact hEq ▸ hD

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient directional derivative of the Hermitian log density
is the real part of the relative trace in that direction. -/
theorem fderiv_realLogHermitianDeterminant_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (H : E → Matrix I I ℂ) (x v : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x) (hHermitian : Matrix.IsHermitian (H x))
    (h₀ : 0 < (H x).det.re) :
    fderiv ℝ (fun y => Real.log (H y).det.re) x v =
      ((H x)⁻¹ * Matrix.of (fun i j => fderiv ℝ (fun y => H y i j) x v)).trace.re := by
  let line (t : ℝ) := x + t • v
  have hLine : HasDerivAt line v 0 := by
    simpa only [line, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx : line 0 = x := by simp [line]
  have hEntry (i j : I) : HasDerivAt (fun t => H (line t) i j)
      (fderiv ℝ (fun y => H y i j) x v) 0 := by
    have h := (hH i j).hasFDerivAt
    rw [← hx] at h ⊢
    exact h.comp_hasDerivAt 0 hLine
  have hDet : DifferentiableAt ℝ (fun y => (H y).det) x :=
    differentiableAtMatrix_det_val H x hH ▸ (differentiableAtMatrix H x hH).det.property
  have hLog : DifferentiableAt ℝ (fun y => Real.log (H y).det.re) x :=
    (Complex.reCLM.differentiableAt.comp x hDet).log h₀.ne'
  have hA : HasDerivAt (fun t => Real.log (H (line t)).det.re)
      (fderiv ℝ (fun y => Real.log (H y).det.re) x v) 0 := by
    have h := hLog.hasFDerivAt
    rw [← hx] at h ⊢
    exact h.comp_hasDerivAt 0 hLine
  have hB := realLogHermitianDeterminant_hasDerivAt_realCurve (H ∘ line) 0
    (fun i j => (hEntry i j).differentiableAt) (by simpa only [Function.comp_apply, hx] using hHermitian)
    (by simpa only [Function.comp_apply, hx] using h₀)
  have hEq : (fun i j => deriv (fun t => (H ∘ line) t i j) 0) =
      fun i j => fderiv ℝ (fun y => H y i j) x v := by
    funext i j
    exact (hEntry i j).deriv
  rw [hEq] at hB
  simpa only [Function.comp_apply, hx] using hA.unique hB

end

end Uniruledness.AbelianCover
