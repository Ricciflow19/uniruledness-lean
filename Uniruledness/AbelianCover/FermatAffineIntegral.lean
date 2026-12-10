import Uniruledness.AbelianCover.FermatCubicEisenstein
import Uniruledness.AbelianCover.FermatSecantAffineMorphism
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.UniqueFactorization

/-!
# The affine Fermat chart is integral
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

private noncomputable def oneVariableEquiv :
    MvPolynomial (Fin 1) K ≃+* Polynomial K :=
  (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv

private noncomputable def twoVariableEquiv :
    MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans (Polynomial.mapEquiv (oneVariableEquiv K))

private noncomputable def threeVariableEquiv :
    MvPolynomial (Fin 3) K ≃+* Polynomial (Polynomial (Polynomial K)) :=
  (MvPolynomial.finSuccEquiv K 2).toRingEquiv.trans (Polynomial.mapEquiv (twoVariableEquiv K))

private theorem oneVariableEquiv_X :
    oneVariableEquiv K (MvPolynomial.X 0) = Polynomial.X := by
  change MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (MvPolynomial.X 0) = _
  simp

private theorem twoVariableEquiv_X_zero :
    twoVariableEquiv K (MvPolynomial.X 0) = Polynomial.X := by
  change Polynomial.map (oneVariableEquiv K).toRingHom (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private theorem twoVariableEquiv_X_one :
    twoVariableEquiv K (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (oneVariableEquiv K).toRingHom
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  exact congrArg Polynomial.C (oneVariableEquiv_X K)

/-- The affine defining equation is irreducible, including after any
characteristic-zero extension of the coefficient field. -/
theorem fermatAffineEquation_irreducible : Irreducible (fermatAffineEquation (K := K)) := by
  let E := threeVariableEquiv K
  apply (MulEquiv.irreducible_iff (f := E.toMulEquiv)).mp
  change Irreducible (E (fermatAffineEquation (K := K)))
  have h₀ : E (MvPolynomial.X 0) = Polynomial.X := by
    change Polynomial.map (twoVariableEquiv K).toRingHom
      (MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X 0)) = _
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have h₁ : E (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
    change Polynomial.map (twoVariableEquiv K).toRingHom
      (MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (0 : Fin 2).succ)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    exact congrArg Polynomial.C (twoVariableEquiv_X_zero K)
  have h₂ : E (MvPolynomial.X 2) = Polynomial.C (Polynomial.C Polynomial.X) := by
    change Polynomial.map (twoVariableEquiv K).toRingHom
      (MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (1 : Fin 2).succ)) = _
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    exact congrArg Polynomial.C (twoVariableEquiv_X_one K)
  rw [fermatAffineEquation, Fin.sum_univ_three, map_add, map_one]
  simp only [map_add, map_pow, h₀, h₁, h₂]
  simpa only [map_add, map_pow, map_one, add_assoc] using fermatCubic_iterated_irreducible K

instance fermatAffineChart_isDomain : IsDomain (FermatAffineChart (K := K)) := by
  have h := (fermatAffineEquation_irreducible K).prime
  letI : (Ideal.span ({fermatAffineEquation (K := K)} : Set (MvPolynomial (Fin 3) K))).IsPrime :=
    (Ideal.span_singleton_prime h.ne_zero).mpr h
  infer_instance

end

end Uniruledness.AbelianCover
