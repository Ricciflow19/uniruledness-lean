import Mathlib.Tactic.Module
import Uniruledness.AbelianCover.CliffordPlaneSpinLift

/-!
# The action of a plane rotor on its two unit axes
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)

private theorem polar_negativeUnit_diag (u : M) (hu : Q u = -1) :
    QuadraticMap.polar Q u u = -2 := by
  rw [QuadraticMap.polar_self, hu]
  norm_num

/-- The first unit axis is sent to the first column of the double-angle
rotation matrix. -/
theorem cliffordPlaneRotor_conjugation_first (u v : M) (hu : Q u = -1) (hv : Q v = -1)
    (hUV : Q.IsOrtho u v) (t : ℝ) :
    cliffordPlaneRotor Q u v t * ι Q u * star (cliffordPlaneRotor Q u v t) =
      ι Q ((2 * Real.cos t ^ 2 - 1) • u + (2 * Real.cos t * Real.sin t) • v) := by
  let w := Real.cos t • u + Real.sin t • v
  have hDiag := polar_negativeUnit_diag Q u hu
  have hReflection : -(QuadraticMap.polar Q u u • u + u) = u := by
    rw [hDiag]
    module
  have hW : QuadraticMap.polar Q w u = -(2 * Real.cos t) := by
    dsimp only [w]
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      hDiag, hUV.symm.polar_eq_zero]
    simp [smul_eq_mul] <;> ring
  rw [cliffordPlaneRotor_conjugation Q u v u hu hv hUV]
  change ι Q (-(QuadraticMap.polar Q w (-(QuadraticMap.polar Q u u • u + u)) • w +
    -(QuadraticMap.polar Q u u • u + u))) = _
  rw [hReflection, hW]
  apply congrArg (ι Q)
  dsimp only [w]
  module

/-- The second unit axis is sent to the second column of the same
double-angle rotation matrix. -/
theorem cliffordPlaneRotor_conjugation_second (u v : M) (hu : Q u = -1) (hv : Q v = -1)
    (hUV : Q.IsOrtho u v) (t : ℝ) :
    cliffordPlaneRotor Q u v t * ι Q v * star (cliffordPlaneRotor Q u v t) =
      ι Q (-(2 * Real.cos t * Real.sin t) • u + (2 * Real.cos t ^ 2 - 1) • v) := by
  let w := Real.cos t • u + Real.sin t • v
  have hDiag := polar_negativeUnit_diag Q v hv
  have hReflection : -(QuadraticMap.polar Q u v • u + v) = -v := by
    rw [hUV.polar_eq_zero, zero_smul, zero_add]
  have hW : QuadraticMap.polar Q w (-v) = 2 * Real.sin t := by
    dsimp only [w]
    rw [QuadraticMap.polar_neg_right, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, hUV.polar_eq_zero, hDiag]
    simp [smul_eq_mul] <;> ring
  have hAngle : (2 * Real.cos t ^ 2 - 1) = 1 - 2 * Real.sin t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [cliffordPlaneRotor_conjugation Q u v v hu hv hUV]
  change ι Q (-(QuadraticMap.polar Q w (-(QuadraticMap.polar Q u v • u + v)) • w +
    -(QuadraticMap.polar Q u v • u + v))) = _
  rw [hReflection, hW, hAngle]
  apply congrArg (ι Q)
  dsimp only [w]
  module

end

end Uniruledness.AbelianCover
