import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The two Eisenstein steps for the affine Fermat cubic
-/

namespace Uniruledness.AbelianCover

open Polynomial

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

theorem irreducible_X_cube_add_C_of_dvd_once {p c : R}
    (hp : Prime p) (hc : p ∣ c) (hn : ¬p ^ 2 ∣ c) :
    Irreducible ((X : R[X]) ^ 3 + C c) := by
  let f : R[X] := X ^ 3 + C c
  let I := Ideal.span ({p} : Set R)
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hm : f.Monic := monic_X_pow_add_C c (by decide)
  have hDeg : f.natDegree = 3 := natDegree_X_pow_add_C
  have hCoeff (n : ℕ) (hn : n < f.natDegree) : f.coeff n ∈ I := by
    have hne : n ≠ 3 := Nat.ne_of_lt (hDeg ▸ hn)
    by_cases h : n = 0
    · subst n
      simpa [f, I, coeff_X_pow, Ideal.mem_span_singleton] using hc
    · simpa only [f, coeff_add, coeff_X_pow, coeff_C, h, hne, Ne.symm h, Ne.symm hne, if_false,
        zero_add] using I.zero_mem
  have h₀ : f.coeff 0 ∉ I ^ 2 := by
    simpa [f, I, coeff_X_pow, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hn
  exact (hm.isEisensteinAt_of_mem_of_notMem hI.ne_top (fun {n} => hCoeff n) h₀).irreducible
    hI hm.isPrimitive (by rw [hDeg]; decide)

theorem irreducible_X_cube_add_C_of_prime {p : R} (hp : Prime p) :
    Irreducible ((X : R[X]) ^ 3 + C p) := by
  apply irreducible_X_cube_add_C_of_dvd_once hp (dvd_refl p)
  rintro ⟨q, hq⟩
  have h : p * 1 = p * (p * q) := by simpa [pow_two, mul_assoc] using hq
  have hinv : p * q = 1 := (mul_left_cancel₀ hp.ne_zero h).symm
  exact hp.not_unit ⟨⟨p, q, hinv, (mul_comm q p).trans hinv⟩, rfl⟩

variable (K : Type*) [Field K] [CharZero K]

/-- The first constant term is divisible by (X+1) to order exactly one. -/
theorem fermatCubic_firstConstant_primeFactor :
    let p := (X : K[X]) + 1
    let c := (X : K[X]) ^ 3 + 1
    Prime p ∧ p ∣ c ∧ ¬p ^ 2 ∣ c := by
  let p := (X : K[X]) + 1
  let q := (X : K[X]) ^ 2 - X + 1
  let c := (X : K[X]) ^ 3 + 1
  have hp : p = X - C (-1 : K) := by simp [p, sub_eq_add_neg]
  have hPrime : Prime p := hp.symm ▸ prime_X_sub_C (-1 : K)
  have hFactor : c = p * q := by dsimp [c, p, q]; ring
  refine ⟨hPrime, ⟨q, hFactor⟩, ?_⟩
  rintro ⟨b, hb⟩
  change c = p ^ 2 * b at hb
  rw [hFactor, pow_two, mul_assoc] at hb
  have hDvd : p ∣ q := ⟨b, mul_left_cancel₀ hPrime.ne_zero hb⟩
  rw [hp, dvd_iff_isRoot] at hDvd
  have hz : q.eval (-1 : K) = 0 := hDvd
  norm_num [q] at hz

/-- The next cubic is prime in the polynomial ring in two variables. -/
theorem fermatCubic_secondConstant_prime :
    Prime ((X : (K[X])[X]) ^ 3 + C ((X : K[X]) ^ 3 + 1)) := by
  obtain ⟨hp, hd, hn⟩ := fermatCubic_firstConstant_primeFactor K
  exact (irreducible_X_cube_add_C_of_dvd_once hp hd hn).prime

/-- The final cubic is irreducible over the polynomial ring in the
other two variables. -/
theorem fermatCubic_iterated_irreducible :
    Irreducible ((X : ((K[X])[X])[X]) ^ 3 + C ((X : (K[X])[X]) ^ 3 + C ((X : K[X]) ^ 3 + 1))) :=
  irreducible_X_cube_add_C_of_prime (fermatCubic_secondConstant_prime K)

end

end Uniruledness.AbelianCover
