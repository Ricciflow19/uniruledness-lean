import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# Plane rotors in the real Clifford spin group
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)

private theorem clifford_negativeUnit_inverse (u : M) (hu : Q u = -1) :
    (-ι Q u) * ι Q u = 1 ∧ ι Q u * (-ι Q u) = 1 := by
  constructor
  · rw [neg_mul, ι_sq_scalar, hu, map_neg, map_one, neg_neg]
  · rw [mul_neg, ι_sq_scalar, hu, map_neg, map_one, neg_neg]

private theorem clifford_negativeUnit_mem_pin (u : M) (hu : Q u = -1) : ι Q u ∈ pinGroup Q := by
  have h := clifford_negativeUnit_inverse Q u hu
  let a : (CliffordAlgebra Q)ˣ := ⟨ι Q u, -ι Q u, h.2, h.1⟩
  have ha : a ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨u, rfl⟩
  refine ⟨⟨a, ha, rfl⟩, ?_⟩
  rw [Unitary.mem_iff, star_ι]
  exact h

private theorem clifford_planeUnit (u v : M) (hu : Q u = -1) (hv : Q v = -1) (hUV : Q.IsOrtho u v)
    (t : ℝ) : Q (Real.cos t • u + Real.sin t • v) = -1 := by
  have hPolar : Q.polarBilin u v = 0 := QuadraticMap.isOrtho_polarBilin.mpr hUV
  have hScaled : Q.IsOrtho (Real.cos t • u) (Real.sin t • v) := by
    apply QuadraticMap.isOrtho_polarBilin.mp
    simp [map_smul, LinearMap.smul_apply, hPolar]
  rw [QuadraticMap.isOrtho_def] at hScaled
  rw [hScaled]
  simp only [Q.map_smul, hu, hv, smul_eq_mul]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The product of a rotating unit vector and a fixed unit vector,
in the negative quadratic-form convention. -/
def cliffordPlaneRotor (u v : M) (t : ℝ) : CliffordAlgebra Q :=
  ι Q (Real.cos t • u + Real.sin t • v) * ι Q u

/-- Orthogonal negative unit vectors give a full family of Spin elements. -/
theorem cliffordPlaneRotor_mem_spin (u v : M) (hu : Q u = -1) (hv : Q v = -1) (hUV : Q.IsOrtho u v)
    (t : ℝ) : cliffordPlaneRotor Q u v t ∈ spinGroup Q := by
  let w := Real.cos t • u + Real.sin t • v
  have hW : Q w = -1 := clifford_planeUnit Q u v hu hv hUV t
  apply spinGroup.mem_iff.mpr
  exact ⟨(pinGroup Q).mul_mem (clifford_negativeUnit_mem_pin Q w hW)
    (clifford_negativeUnit_mem_pin Q u hu), ι_mul_ι_mem_evenOdd_zero Q w u⟩

theorem cliffordPlaneRotor_zero (u v : M) (hu : Q u = -1) :
    cliffordPlaneRotor Q u v 0 = -1 := by
  simp [cliffordPlaneRotor, ι_sq_scalar, hu]

theorem cliffordPlaneRotor_pi (u v : M) (hu : Q u = -1) :
    cliffordPlaneRotor Q u v Real.pi = 1 := by
  simp [cliffordPlaneRotor, ι_sq_scalar, hu]

end

end Uniruledness.AbelianCover
