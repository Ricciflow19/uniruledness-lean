import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Laurent

namespace Uniruledness.AppendixA

open LaurentPolynomial

universe u

variable (R : Type u) [CommRing R]

/-- The least exponent of a nonzero Laurent polynomial, i.e. its order at the coordinate origin. -/
noncomputable def orderAtChartOrigin (p : LaurentPolynomial R) : ℤ :=
  -((LaurentPolynomial.invert p).degree.unbotD 0)

@[simp] theorem orderAtChartOrigin_C_mul_T (c : R) (hc : c ≠ 0) (n : ℤ) :
    orderAtChartOrigin R (C c * T n) = n := by
  simp [orderAtChartOrigin, LaurentPolynomial.degree_C_mul_T _ _ hc]

variable [IsDomain R]

@[simp] theorem orderAtChartOrigin_T (n : ℤ) : orderAtChartOrigin R (T n) = n := by
  simp [orderAtChartOrigin]

/-- Every Laurent unit over a domain is a monomial with a nonzero
constant coefficient. -/
theorem laurentUnit_monomial (u : (LaurentPolynomial R)ˣ) :
    ∃ (c : R) (n : ℤ), c ≠ 0 ∧ (u : LaurentPolynomial R) = C c * T n := by
  obtain ⟨m, p, hp⟩ := LaurentPolynomial.exists_T_pow (u : LaurentPolynomial R)
  have hu : IsUnit (algebraMap (Polynomial R) (LaurentPolynomial R) p) := by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, hp]
    exact u.isUnit.mul (LaurentPolynomial.isUnit_T m)
  obtain ⟨j, hj⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := LaurentPolynomial R)
    (Polynomial.X : Polynomial R)).mp hu
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow Polynomial.prime_X j).mp hj
  obtain ⟨v, hv⟩ := hk.symm
  obtain ⟨c, hc, hvC⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have hpC : p = Polynomial.C c * Polynomial.X ^ k := by
    rw [← hv, ← hvC, mul_comm]
  refine ⟨c, (k : ℤ) - (m : ℤ), hc.ne_zero, ?_⟩
  apply (LaurentPolynomial.isUnit_T (R := R) m).mul_right_cancel
  rw [← hp, hpC, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, mul_T_assoc, sub_add_cancel]

/-- Multiplication by a nonzero constant does not change the order of a Laurent unit. -/
theorem orderAtChartOrigin_C_mul_unit (c : R) (hc : c ≠ 0)
    (u : (LaurentPolynomial R)ˣ) :
    orderAtChartOrigin R (C c * (u : LaurentPolynomial R)) = orderAtChartOrigin R u := by
  obtain ⟨a, n, ha, hu⟩ := laurentUnit_monomial R u
  have h : C c * (u : LaurentPolynomial R) = C (c * a) * T n := by
    rw [hu, ← mul_assoc, map_mul]
  rw [h, hu, orderAtChartOrigin_C_mul_T R _ (mul_ne_zero hc ha),
    orderAtChartOrigin_C_mul_T R a ha]

/-- The sum of the two endpoint orders of a section with monomial frame change. -/
theorem orderAtChartOrigins_of_transition {n : ℤ} (left right : (LaurentPolynomial R)ˣ)
    (h : (left : LaurentPolynomial R) = T n * LaurentPolynomial.invert (right : LaurentPolynomial R)) :
    orderAtChartOrigin R left + orderAtChartOrigin R right = n := by
  obtain ⟨c, k, hc, hr⟩ := laurentUnit_monomial R right
  rw [hr, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
    mul_left_comm (T n), ← T_add] at h
  rw [h, hr, orderAtChartOrigin_C_mul_T R c hc, orderAtChartOrigin_C_mul_T R c hc]
  omega

/-- A nonzero polynomial section in two inverse coordinates has nonnegative transition degree. -/
theorem orderAtChartOrigin_nonneg_of_polynomial_clutch
    (u : (LaurentPolynomial R)ˣ) {p q : Polynomial R} (hq : q ≠ 0)
    (h : Polynomial.toLaurent p = (u : LaurentPolynomial R) * invert (Polynomial.toLaurent q)) :
    0 ≤ orderAtChartOrigin R u := by
  obtain ⟨c, n, hc, hu⟩ := laurentUnit_monomial R u
  rw [hu, orderAtChartOrigin_C_mul_T R c hc]
  rw [hu, ← single_eq_C_mul_T] at h
  by_contra! hn
  obtain ⟨j, hj⟩ : ∃ j, q.coeff j ≠ 0 := by
    by_contra! hz
    apply hq
    apply AddMonoidAlgebra.ext
    exact Finsupp.ext fun i => (hz i).trans (Polynomial.coeff_zero _).symm
  let m := n - (j : ℤ)
  have hm : m < 0 := by dsimp [m]; omega
  have hp : (Polynomial.toLaurent p).coeff m = 0 := by
    by_contra hp'
    have hmem := Finsupp.mem_support_iff.mpr hp'
    rw [support_coeff_toLaurent, Finset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    have hi' : (i : ℤ) = m := hi
    omega
  have hqj : (Polynomial.toLaurent q).coeff (j : ℤ) = q.coeff j := by
    rw [coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding : ℕ ↪ ℤ).injective _ j
  have hCoeff := congrArg (fun f : LaurentPolynomial R => f.coeff m) h
  change (Polynomial.toLaurent p).coeff m =
    (AddMonoidAlgebra.single n c * invert (Polynomial.toLaurent q)).coeff m at hCoeff
  rw [hp, AddMonoidAlgebra.coeff_single_mul_apply, invert_apply] at hCoeff
  have hr : -(-n + m) = (j : ℤ) := by dsimp [m]; omega
  rw [hr, hqj] at hCoeff
  exact (mul_ne_zero hc hj) hCoeff.symm

end Uniruledness.AppendixA
