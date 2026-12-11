import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Basis independence of scalar contraction
-/

namespace Uniruledness.AbelianCover

open Matrix

noncomputable section

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Simultaneous change of basis of a metric and a covariant two-tensor
preserves their scalar contraction. -/
theorem relativeTrace_changeBasis (G B P : Matrix I I R) (hP : IsUnit P.det) :
    ((Pᵀ * G * P)⁻¹ * (Pᵀ * B * P)).trace = (G⁻¹ * B).trace := by
  have hPT : IsUnit Pᵀ.det := Matrix.isUnit_det_transpose P hP
  have hConjugate : (Pᵀ * G * P)⁻¹ * (Pᵀ * B * P) = P⁻¹ * (G⁻¹ * B) * P := by
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left Pᵀ _ hPT]
  rw [hConjugate, Matrix.trace_conj' ((Matrix.isUnit_iff_isUnit_det P).mpr hP)]

/-- The scalar contraction of two bilinear forms can be computed in
either of two bases. In the Riemannian case `g` is the metric and `r`
is the Ricci form. -/
theorem bilinearScalarContraction_eq {V : Type*} [AddCommGroup V] [Module R V]
    (b c : Module.Basis I R V) (g r : LinearMap.BilinForm R V) :
    ((g.toMatrix c)⁻¹ * r.toMatrix c).trace = ((g.toMatrix b)⁻¹ * r.toMatrix b).trace := by
  have hP : IsUnit (b.toMatrix c).det :=
    Matrix.isUnit_det_of_left_inverse (c.toMatrix_mul_toMatrix_flip b)
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c g,
    ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c r]
  exact relativeTrace_changeBasis _ _ _ hP

end

end Uniruledness.AbelianCover
