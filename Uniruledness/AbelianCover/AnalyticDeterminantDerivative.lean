import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Uniruledness.AbelianCover.DeterminantConnectionGauge

/-!
# Differentiating a metric determinant along a real curve
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private def differentiableAtRing (s : ℝ) : Subring (ℝ → ℂ) where
  carrier := {f | DifferentiableAt ℝ f s}
  zero_mem' := differentiableAt_const 0
  one_mem' := differentiableAt_const 1
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  neg_mem' := fun hf => hf.neg

private def realCurveFirstJet (s : ℝ) : differentiableAtRing s →+* DualNumber ℂ where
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
/-- Jacobi's identity for a complex matrix along a real differentiable
curve, using the same determinant first jet as the algebraic connection. -/
theorem matrixDet_hasDerivAt_realCurve (H : ℝ → Matrix I I ℂ) (s : ℝ)
    (hH : ∀ i j, DifferentiableAt ℝ (fun t => H t i j) s) (h₀ : IsUnit (H s).det) :
    HasDerivAt (fun t => (H t).det)
      ((H s).det * ((H s)⁻¹ * fun i j => deriv (fun t => H t i j) s).trace) s := by
  let R := differentiableAtRing s
  let A : Matrix I I R := fun i j => ⟨fun t => H t i j, hH i j⟩
  let D : Matrix I I ℂ := fun i j => deriv (fun t => H t i j) s
  let eval (t : ℝ) : R →+* ℂ :=
    { toFun := fun f => f.val t
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have hDet : (A.det : R).val = fun t => (H t).det := by
    funext t
    exact (eval t).map_det A
  have hDiff : DifferentiableAt ℝ (fun t => (H t).det) s := hDet ▸ A.det.property
  have hJet : ((realCurveFirstJet s) A.det).snd = (A.map (realCurveFirstJet s)).det.snd :=
    congrArg TrivSqZeroExt.snd ((realCurveFirstJet s).map_det A)
  have hDeriv : deriv (fun t => (H t).det) s = (H s).det * ((H s)⁻¹ * D).trace := by
    change deriv A.det.val s = (Matrix.det (fun i j => (⟨H s i j, D i j⟩ : DualNumber ℂ))).snd at hJet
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
      ((((H s).det * ((H s)⁻¹ * fun i j => deriv (fun t => H t i j) s).trace).re) /
        (H s).det.re) s := by
  have hNZ : (H s).det ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at h₀
    exact (lt_irrefl _ h₀)
  have hD := matrixDet_hasDerivAt_realCurve H s hH (isUnit_iff_ne_zero.mpr hNZ)
  have hR := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hD
  exact hR.log h₀.ne'

end

end Uniruledness.AbelianCover
