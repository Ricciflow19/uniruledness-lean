import Uniruledness.AbelianCover.CliffordPlaneSpinLift
import Mathlib.Tactic.Module

/-!
# A Spin path for the three exceptional-wall rotations
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)

/-- Increasing the half-angle by π reverses the sign of the rotor. -/
theorem cliffordPlaneRotor_add_pi (u v : M) (t : ℝ) :
    cliffordPlaneRotor Q u v (t + Real.pi) = -cliffordPlaneRotor Q u v t := by
  have hRotation : (-Real.cos t) • u + (-Real.sin t) • v =
      -(Real.cos t • u + Real.sin t • v) := by
    module
  simp only [cliffordPlaneRotor, Real.cos_add_pi, Real.sin_add_pi, hRotation, map_neg, neg_mul]

private theorem cliffordPlaneRotor_sub_pi (u v : M) (t : ℝ) :
    cliffordPlaneRotor Q u v (t - Real.pi) = -cliffordPlaneRotor Q u v t := by
  have h := cliffordPlaneRotor_add_pi Q u v (t - Real.pi)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-- Half-angles of the three complex scalars in the Jacobian on the
exceptional circle, parametrized by `exp (2π i t)`. -/
def exceptionalWallSpinHalfAngle (t : ℝ) : Fin 3 → ℝ :=
  ![2 * Real.pi * t, -Real.pi * t, Real.pi / 2 - 2 * Real.pi * t]

/-- The product of the Spin lifts of the three coordinate rotations. -/
def exceptionalWallSpinPath (u v : Fin 3 → M) (t : ℝ) : CliffordAlgebra Q :=
  cliffordPlaneRotor Q (u 0) (v 0) (exceptionalWallSpinHalfAngle t 0) *
    cliffordPlaneRotor Q (u 1) (v 1) (exceptionalWallSpinHalfAngle t 1) *
    cliffordPlaneRotor Q (u 2) (v 2) (exceptionalWallSpinHalfAngle t 2)

theorem exceptionalWallSpinPath_mem_spin (u v : Fin 3 → M)
    (hu : ∀ i, Q (u i) = -1) (hv : ∀ i, Q (v i) = -1)
    (huv : ∀ i, Q.IsOrtho (u i) (v i)) (t : ℝ) :
    exceptionalWallSpinPath Q u v t ∈ spinGroup Q := by
  have h i := cliffordPlaneRotor_mem_spin Q (u i) (v i) (hu i) (hv i) (huv i)
    (exceptionalWallSpinHalfAngle t i)
  exact (spinGroup Q).mul_mem ((spinGroup Q).mul_mem (h 0) (h 1)) (h 2)

/-- The first and third rotations lift periodically, while the middle
rotation reverses sign over one period of the wall circle. -/
theorem exceptionalWallSpinPath_add_one (u v : Fin 3 → M) (t : ℝ) :
    exceptionalWallSpinPath Q u v (t + 1) = -exceptionalWallSpinPath Q u v t := by
  have h₀ : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + Real.pi + Real.pi := by ring
  have h₁ : -Real.pi * (t + 1) = -Real.pi * t - Real.pi := by ring
  have h₂ : Real.pi / 2 - 2 * Real.pi * (t + 1) =
      Real.pi / 2 - 2 * Real.pi * t - Real.pi - Real.pi := by ring
  let R (i : Fin 3) := cliffordPlaneRotor Q (u i) (v i)
  change R 0 (2 * Real.pi * (t + 1)) * R 1 (-Real.pi * (t + 1)) *
      R 2 (Real.pi / 2 - 2 * Real.pi * (t + 1)) =
    -(R 0 (2 * Real.pi * t) * R 1 (-Real.pi * t) * R 2 (Real.pi / 2 - 2 * Real.pi * t))
  rw [h₀, h₁, h₂]
  simp only [R, cliffordPlaneRotor_add_pi, cliffordPlaneRotor_sub_pi, neg_neg, mul_neg, neg_mul]

end

end Uniruledness.AbelianCover
