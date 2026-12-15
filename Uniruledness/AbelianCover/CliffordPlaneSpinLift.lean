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

/-- A vector of quadratic value minus one is a unitary Pin element. -/
theorem clifford_negativeUnit_mem_pin (u : M) (hu : Q u = -1) : ι Q u ∈ pinGroup Q := by
  have h := clifford_negativeUnit_inverse Q u hu
  let a : (CliffordAlgebra Q)ˣ := ⟨ι Q u, -ι Q u, h.2, h.1⟩
  have ha : a ∈ lipschitzGroup Q := Subgroup.subset_closure ⟨u, rfl⟩
  refine ⟨⟨a, ha, rfl⟩, ?_⟩
  change star (ι Q u) * ι Q u = 1 ∧ ι Q u * star (ι Q u) = 1
  rw [star_ι]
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

/-- Ordinary Clifford conjugation by a negative unit vector. -/
theorem clifford_negativeUnit_conjugation (w x : M) (hw : Q w = -1) :
    ι Q w * ι Q x * star (ι Q w) = ι Q (-(QuadraticMap.polar Q w x • w + x)) := by
  rw [star_ι, mul_neg, ι_mul_ι_mul_ι, hw, neg_one_smul, sub_neg_eq_add, map_neg]

/-- Conjugation by the rotor composes the two vector conjugations. -/
theorem cliffordPlaneRotor_conjugation (u v x : M) (hu : Q u = -1) (hv : Q v = -1)
    (hUV : Q.IsOrtho u v) (t : ℝ) :
    let w := Real.cos t • u + Real.sin t • v
    let y := -(QuadraticMap.polar Q u x • u + x)
    cliffordPlaneRotor Q u v t * ι Q x * star (cliffordPlaneRotor Q u v t) =
      ι Q (-(QuadraticMap.polar Q w y • w + y)) := by
  intro w y
  have hW : Q w = -1 := clifford_planeUnit Q u v hu hv hUV t
  change (ι Q w * ι Q u) * ι Q x * star (ι Q w * ι Q u) = _
  calc
    _ = ι Q w * (ι Q u * ι Q x * star (ι Q u)) * star (ι Q w) := by simp only [star_mul, mul_assoc]
    _ = _ := by
      rw [clifford_negativeUnit_conjugation Q u x hu]
      exact clifford_negativeUnit_conjugation Q w y hW

/-- A plane rotor fixes every vector perpendicular to the rotation plane. -/
theorem cliffordPlaneRotor_fixes_orthogonal (u v x : M) (hu : Q u = -1) (hv : Q v = -1)
    (hUV : Q.IsOrtho u v) (hUX : Q.IsOrtho u x) (hVX : Q.IsOrtho v x) (t : ℝ) :
    cliffordPlaneRotor Q u v t * ι Q x * star (cliffordPlaneRotor Q u v t) = ι Q x := by
  have hW : QuadraticMap.polar Q (Real.cos t • u + Real.sin t • v) x = 0 := by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left,
      hUX.polar_eq_zero, hVX.polar_eq_zero]
    simp
  rw [cliffordPlaneRotor_conjugation Q u v x hu hv hUV, hUX.polar_eq_zero, zero_smul, zero_add,
    QuadraticMap.polar_neg_right, hW, neg_zero, zero_smul, zero_add, neg_neg]

end

end Uniruledness.AbelianCover
