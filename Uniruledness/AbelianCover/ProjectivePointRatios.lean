import Uniruledness.AbelianCover.BranchProjectiveIncidenceScheme

/-!
# Evaluation of homogeneous fractions at a projective point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry HomogeneousLocalization

noncomputable section

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]
variable {F : Type u} [Field F] [Algebra R F]

private abbrev G := MvPolynomial.homogeneousSubmodule (Fin 4) R

/-- The degree-zero localization evaluates a homogeneous fraction at the
coordinate tuple by dividing by the corresponding power of its denominator. -/
def branchProjectivePointAwayEval (w : Fin 4 → F) (j : Fin 4) (hj : w j ≠ 0) :
    HomogeneousLocalization.Away (G R) (MvPolynomial.X j) →+* F :=
  let f := MvPolynomial.eval₂Hom (algebraMap R F) w
  have hUnit : IsUnit (f (MvPolynomial.X j)) := by
    change IsUnit (MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.X j))
    rw [MvPolynomial.eval₂Hom_X']
    exact isUnit_iff_ne_zero.mpr hj
  (Localization.awayLift f (MvPolynomial.X j) hUnit).comp
    (algebraMap (HomogeneousLocalization.Away (G R) (MvPolynomial.X j)) (Localization.Away (MvPolynomial.X j)))

theorem branchProjectivePointAwayEval_mk (w : Fin 4 → F) (j : Fin 4) (hj : w j ≠ 0)
    (n : ℕ) (p : MvPolynomial (Fin 4) R) (hp : p ∈ G R (n • 1)) :
    branchProjectivePointAwayEval R w j hj
      (HomogeneousLocalization.Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) n p hp) =
      MvPolynomial.eval₂Hom (algebraMap R F) w p / w j ^ n := by
  let f := MvPolynomial.eval₂Hom (algebraMap R F) w
  have h : f (MvPolynomial.X j) * (w j)⁻¹ = 1 := by
    change MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.X j) * (w j)⁻¹ = 1
    rw [MvPolynomial.eval₂Hom_X', mul_inv_cancel₀ hj]
  simp only [branchProjectivePointAwayEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  exact (Localization.awayLift_mk f (MvPolynomial.X j) p (w j)⁻¹ h n).trans
    (by rw [inv_pow, div_eq_mul_inv])

/-- The affine coordinates of the point in a chosen standard chart are
the homogeneous coordinates divided by the chosen denominator. -/
theorem branchProjectivePointAwayEval_coordinate (w : Fin 4 → F) (j : Fin 4) (hj : w j ≠ 0)
    (i : Fin 4) :
    branchProjectivePointAwayEval R w j hj
      (HomogeneousLocalization.Away.mk (G R) (MvPolynomial.isHomogeneous_X _ _) 1
        (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X _ _)) = w i / w j := by
  calc
    _ = MvPolynomial.eval₂Hom (algebraMap R F) w (MvPolynomial.X i) / w j ^ 1 :=
      branchProjectivePointAwayEval_mk R w j hj 1 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X _ _)
    _ = _ := by rw [MvPolynomial.eval₂Hom_X', pow_one]

end

end Uniruledness.AbelianCover
