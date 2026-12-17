import Uniruledness.AbelianCover.ClosedCoordinateTwoFormPowers
import Uniruledness.AbelianCover.CoordinateTopFormChangeOfVariables

/-!
# Vanishing of a top wedge with one anti-invariant factor
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private abbrev TwoForm := E [⋀^Fin 2]→L[ℝ] ℝ

private def complexRotation : E →L[ℂ] E :=
  I • ContinuousLinearMap.id ℂ E

private def realComplexRotation : E →L[ℝ] E :=
  (complexRotation (E := E)).restrictScalars ℝ

private theorem twoForm_pullback_rotation (η ζ : TwoForm (E := E))
    (h : ∀ u v : E, η ![I • u, I • v] = ζ ![u, v]) :
    η.compContinuousLinearMap (realComplexRotation (E := E)) = ζ := by
  ext a
  have ha : ![a 0, a 1] = a := by
    funext j
    fin_cases j <;> rfl
  have hJa : ![I • a 0, I • a 1] = fun j => I • a j := by
    funext j
    fin_cases j <;> rfl
  change η (fun j => I • a j) = ζ a
  exact (congrArg η hJa.symm).trans ((h (a 0) (a 1)).trans (congrArg ζ ha))

private theorem topForm_eq_zero_of_rotation_neg [FiniteDimensional ℂ E] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ E) (Ω : E [⋀^Fin m]→L[ℝ] ℝ)
    (hΩ : Ω.compContinuousLinearMap (realComplexRotation (E := E)) = -Ω) : Ω = 0 := by
  let A := realComplexRotation (E := E)
  have hDet : 0 ≤ A.det := by
    change 0 ≤ ((complexRotation (E := E)).toLinearMap.restrictScalars ℝ).det
    rw [LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq]
    exact Complex.normSq_nonneg _
  have hb := congrArg (fun f : E [⋀^Fin m]→L[ℝ] ℝ => f b) hΩ
  change Ω (fun i => A (b i)) = - Ω b at hb
  rw [topForm_apply_linear b] at hb
  have hProd : (A.det + 1) * Ω b = 0 := by linarith
  have hZero : Ω b = 0 := (mul_eq_zero.mp hProd).resolve_left (by positivity)
  have hAlt : Ω.toAlternatingMap = 0 :=
    (Ω.toAlternatingMap.map_basis_eq_zero_iff b).mp hZero
  ext v
  exact DFunLike.congr_fun hAlt v

/-- A top wedge of two invariant factors and one anti-invariant factor
vanishes. The invariant background two-form may appear with any power. -/
theorem invariant_antiInvariant_twoForm_topWedge_eq_zero [FiniteDimensional ℂ E]
    {k : ℕ} (b : Module.Basis (Fin (2 * k + 4)) ℝ E) (η ψ ω : TwoForm (E := E))
    (hη : ∀ u v : E, η ![I • u, I • v] = η ![u, v])
    (hψ : ∀ u v : E, ψ ![I • u, I • v] = -ψ ![u, v])
    (hω : ∀ u v : E, ω ![I • u, I • v] = ω ![u, v]) :
    coordinateWedgeTwo η (coordinateWedgeTwo ψ (coordinateTwoFormPower ω k)) = 0 := by
  apply topForm_eq_zero_of_rotation_neg b
  let A := realComplexRotation (E := E)
  have hη' : η.compContinuousLinearMap A = η := twoForm_pullback_rotation η η hη
  have hψ' : ψ.compContinuousLinearMap A = -ψ := twoForm_pullback_rotation ψ (-ψ) hψ
  have hω' : ω.compContinuousLinearMap A = ω := twoForm_pullback_rotation ω ω hω
  change (coordinateWedgeTwo η (coordinateWedgeTwo ψ (coordinateTwoFormPower ω k))).compContinuousLinearMap A = _
  rw [← coordinateWedgeTwo_pullback, ← coordinateWedgeTwo_pullback, ← coordinateTwoFormPower_pullback,
    hη', hψ', hω']
  have hNeg : coordinateWedgeTwo (-ψ) (coordinateTwoFormPower ω k) =
      -coordinateWedgeTwo ψ (coordinateTwoFormPower ω k) :=
    map_neg (coordinateWedgeTwoLinearLeft (coordinateTwoFormPower ω k)) ψ
  rw [hNeg]
  exact map_neg (coordinateWedgeTwoLinearRight η) _

end

end Uniruledness.AbelianCover
