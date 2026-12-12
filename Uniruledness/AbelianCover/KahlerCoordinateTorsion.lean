import Uniruledness.AbelianCover.HermitianMatrixPartial

/-!
# Torsion in a holomorphic coordinate frame
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators Matrix

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

private def holomorphicDirectionalPart (D : E →ₗ[ℝ] ℂ) : E →ₗ[ℂ] ℂ where
  toFun v := (2 : ℂ)⁻¹ * (D v - Complex.I * D (Complex.I • v))
  map_add' u v := by
    rw [smul_add, map_add, map_add]
    ring
  map_smul' a v := by
    change (2 : ℂ)⁻¹ * (_ - Complex.I * _) = a * ((2 : ℂ)⁻¹ * (_ - Complex.I * _))
    have hReal (r : ℝ) (w : E) : D ((r : ℂ) • w) = (r : ℂ) * D w := by
      have h : (r : ℂ) • w = r • w := IsScalarTower.algebraMap_smul ℂ r w
      rw [h, D.map_smul]
      rfl
    have hSquare (w : E) : Complex.I • Complex.I • w = -w := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [smul_comm Complex.I a]
    conv_lhs =>
      rw [← Complex.re_add_im a]
    simp only [add_smul, mul_smul, map_add, hReal, hSquare, map_neg]
    conv_rhs =>
      rw [← Complex.re_add_im a]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The holomorphic part of the real entrywise derivative is
complex-linear in the coordinate direction. -/
def hermitianMatrixPartialLinear (H : E → Matrix I I ℂ) (x : E) : E →ₗ[ℂ] Matrix I I ℂ where
  toFun := hermitianMatrixPartial H x
  map_add' u v := by
    ext i j
    exact (holomorphicDirectionalPart (fderiv ℝ (fun y => H y i j) x).toLinearMap).map_add u v
  map_smul' a v := by
    ext i j
    exact (holomorphicDirectionalPart (fderiv ℝ (fun y => H y i j) x).toLinearMap).map_smul a v

omit [Fintype I] [DecidableEq I] in
@[simp]
theorem hermitianMatrixPartialLinear_apply (H : E → Matrix I I ℂ) (x v : E) :
    hermitianMatrixPartialLinear H x v = hermitianMatrixPartial H x v := rfl

private theorem sum_single_smul (u : I → ℂ) : ∑ j, u j • Pi.single j 1 = u := by
  funext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]

/-- The entrywise Kähler coordinate identities imply that
the connection H⁻¹ ∂H has zero torsion on constant-coordinate vector fields. -/
theorem hermitianMatrixPartial_connection_torsionFree (H : (I → ℂ) → Matrix I I ℂ)
    (x : I → ℂ)
    (hClosed : ∀ i j k, hermitianMatrixPartial H x (Pi.single i 1) k j =
      hermitianMatrixPartial H x (Pi.single j 1) k i)
    (u v : I → ℂ) :
    ((H x)⁻¹ * hermitianMatrixPartial H x u) *ᵥ v =
      ((H x)⁻¹ * hermitianMatrixPartial H x v) *ᵥ u := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  let P := hermitianMatrixPartialLinear H x
  change P u *ᵥ v = P v *ᵥ u
  have hEntry (w : I → ℂ) (i j : I) : P w i j = ∑ k, w k * P (Pi.single k 1) i j := by
    conv_lhs =>
      rw [← sum_single_smul w, map_sum]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  have hExpand (w t : I → ℂ) (i : I) :
      (P w *ᵥ t) i = ∑ j, ∑ k, w k * P (Pi.single k 1) i j * t j := by
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rw [hEntry, Finset.sum_mul]
  ext i
  rw [hExpand, hExpand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show P (Pi.single j 1) i k = P (Pi.single k 1) i j from hClosed j k i]
  ring

end

end Uniruledness.AbelianCover
