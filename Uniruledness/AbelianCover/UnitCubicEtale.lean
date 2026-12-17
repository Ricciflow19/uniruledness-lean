import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Cubic roots of units are étale away from characteristic three
-/

namespace Uniruledness.AbelianCover

open Polynomial

variable {R : Type*} [CommRing R]

/-- The monic equation for adjoining one cubic root. -/
noncomputable def unitCubicPolynomial (a : R) : R[X] := X ^ 3 - C a

private noncomputable def unitCubicPair (a three : Rˣ) (hthree : (three : R) = 3) :
    StandardEtalePair R where
  f := unitCubicPolynomial (a : R)
  monic_f := monic_X_pow_sub_C _ (by decide)
  g := C (a : R)
  cond := by
    let v : R := ↑(three⁻¹)
    have hInv : (3 : R) * v = 1 := by
      rw [← hthree]
      change (↑three : R) * ↑(three⁻¹) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hDerivative : derivative (unitCubicPolynomial (a : R)) =
        C (3 : R) * (X : R[X]) ^ 2 := by
      rw [unitCubicPolynomial, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
      rfl
    refine ⟨C v * X, -1, 1, ?_⟩
    rw [hDerivative, pow_one]
    calc
      _ = (C (3 : R) * C v) * (X : R[X]) ^ 3 - unitCubicPolynomial (a : R) := by ring
      _ = _ := by rw [← map_mul, hInv, map_one, one_mul, unitCubicPolynomial]; ring

/-- Adjoining a solution of `T^3 = a` is standard étale if both `a` and `3` are units. -/
theorem unitCubic_isStandardEtale (a three : Rˣ) (hthree : (three : R) = 3) :
    Algebra.IsStandardEtale R (AdjoinRoot (unitCubicPolynomial (a : R))) := by
  let P := unitCubicPair a three hthree
  let A := AdjoinRoot (unitCubicPolynomial (a : R))
  let x : A := AdjoinRoot.root _
  have hx : P.HasMap x := by
    constructor
    · change aeval (AdjoinRoot.root P.f) P.f = 0
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · change IsUnit (aeval x (C (a : R)))
      rw [aeval_C]
      exact a.isUnit.map (algebraMap R A)
  let toRoot : P.Ring →ₐ[R] A := P.lift x hx
  let toPair : A →ₐ[R] P.Ring :=
    AdjoinRoot.liftAlgHom P.f (Algebra.ofId R P.Ring) P.X P.hasMap_X.1
  have hRoot : toRoot.comp toPair = AlgHom.id R A := by
    apply AdjoinRoot.algHom_ext
    change toRoot (toPair x) = x
    rw [show toPair x = P.X from AdjoinRoot.liftAlgHom_root _ _ _ _]
    exact P.lift_X x hx
  have hPair : toPair.comp toRoot = AlgHom.id R P.Ring := by
    apply StandardEtalePair.hom_ext
    change toPair (toRoot P.X) = P.X
    rw [show toRoot P.X = x from P.lift_X x hx]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  let e : P.Ring ≃ₐ[R] A := AlgEquiv.ofAlgHom toRoot toPair hRoot hPair
  exact Algebra.IsStandardEtale.of_equiv e

theorem unitCubic_etale (a three : Rˣ) (hthree : (three : R) = 3) :
    Algebra.Etale R (AdjoinRoot (unitCubicPolynomial (a : R))) := by
  let _ := unitCubic_isStandardEtale a three hthree
  infer_instance

end Uniruledness.AbelianCover
