import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

/-!
# Positivity on holomorphic curves
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- Positivity of a real two-form on every nonzero complex tangent line. -/
def PositiveOnComplexLines (ω : E [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ v : E, v ≠ 0 → 0 < ω ![v, Complex.I • v]

/-- Complex-linear injective pullback preserves positivity on complex lines. -/
theorem positiveOnComplexLines_pullback {ω : F [⋀^Fin 2]→L[ℝ] ℝ}
    (hω : PositiveOnComplexLines ω) (L : E →L[ℂ] F) (hL : Function.Injective L) :
    PositiveOnComplexLines (ω.compContinuousLinearMap (L.restrictScalars ℝ)) := by
  intro v hv
  have hV : (fun j : Fin 2 => L (![v, Complex.I • v] j)) = ![L v, Complex.I • L v] := by
    funext j
    fin_cases j <;> simp
  change 0 < ω (fun j : Fin 2 => L (![v, Complex.I • v] j))
  rw [hV]
  exact hω (L v) (fun h => hv (hL (h.trans L.map_zero.symm)))

set_option backward.isDefEq.respectTransparency false in
/-- In an immersed holomorphic curve coordinate the pullback of a positive
complex two-form has strictly positive area density. -/
theorem positiveOnComplexLines_holomorphicCurve_area {ω : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hω : PositiveOnComplexLines ω) {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hImmersion : fderiv ℂ f z 1 ≠ 0) :
    0 < (ω.compContinuousLinearMap (fderiv ℝ f z)) ![1, Complex.I] := by
  let L := fderiv ℂ f z
  have hD : fderiv ℝ f z = L.restrictScalars ℝ := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hD]
  have hV : (fun j : Fin 2 => L (![1, Complex.I] j)) = ![L 1, Complex.I • L 1] := by
    funext j
    fin_cases j
    · rfl
    · change L Complex.I = Complex.I • L 1
      simpa only [smul_eq_mul, mul_one] using L.map_smul Complex.I (1 : ℂ)
  change 0 < ω (fun j : Fin 2 => L (![1, Complex.I] j))
  rw [hV]
  exact hω (L 1) hImmersion

end

end Uniruledness.AbelianCover
