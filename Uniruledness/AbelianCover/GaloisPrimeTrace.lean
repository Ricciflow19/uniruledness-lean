import Mathlib.Data.Finsupp.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Galois multiplicities in finite divisor push-pull
-/

namespace Uniruledness.AbelianCover

open Ideal Module
open scoped BigOperators Pointwise

noncomputable section

variable {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]

/-- The automorphisms transporting one prime to another prime above the
same base point are a coset of the first prime's stabilizer. -/
def galoisPrimeTransportEquiv (p : Ideal A) (P Q : Ideal B)
    [P.IsPrime] [Q.IsPrime] [P.LiesOver p] [Q.LiesOver p] :
    MulAction.stabilizer G P ≃ {g : G // g • P = Q} := by
  let h := exists_smul_eq_of_isGaloisGroup p P Q G
  let x := Classical.choose h
  have hx : x • P = Q := Classical.choose_spec h
  refine
    { toFun := fun y => ⟨x * y.val, ?_⟩
      invFun := fun y => ⟨x⁻¹ * y.val, ?_⟩
      left_inv := fun y => ?_
      right_inv := fun y => ?_ }
  · have hy : (y : G) • P = P := y.property
    rw [mul_smul, hy, hx]
  · change (x⁻¹ * y.val) • P = P
    rw [mul_smul, y.property, ← hx, inv_smul_smul]
  · apply Subtype.ext
    change x⁻¹ * (x * y.val) = y.val
    simp
  · apply Subtype.ext
    change x * (x⁻¹ * y.val) = y.val
    simp

variable [IsDomain A] [IsDomain B] [Module.Finite A B] [Flat A B]

/-- The number of deck elements taking a prime to each conjugate equals
the ramification index times the residue degree. This is the
coefficient of that conjugate in finite push-pull of a prime divisor. -/
theorem galoisPrimeTransport_card (p : Ideal A) (P Q : Ideal B)
    [p.IsPrime] [P.IsPrime] [Q.IsPrime] [P.LiesOver p] [Q.LiesOver p]
    [Algebra.HasSeparableResidueFieldsAt A B p] :
    Nat.card {g : G // g • P = Q} = p.ramificationIdxIn B * p.inertiaDegIn B :=
  (Nat.card_congr (galoisPrimeTransportEquiv (G := G) p P Q)).symm.trans
    (Ideal.card_stabilizer_eq (G := G) p P)

open scoped Classical in
/-- The same count expressed as the coefficient in the sum of conjugate
prime divisors. -/
theorem galoisPrimeTrace_coefficient (p : Ideal A) (P Q : Ideal B)
    [p.IsPrime] [P.IsPrime] [Q.IsPrime] [P.LiesOver p] [Q.LiesOver p]
    [Algebra.HasSeparableResidueFieldsAt A B p] [Fintype G] :
    (∑ g : G, if g • P = Q then (1 : ℕ) else 0) = p.ramificationIdxIn B * p.inertiaDegIn B := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : (Finset.univ.filter (fun g : G => g • P = Q)).card = Nat.card {g : G // g • P = Q} := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ (fun x => by simp)).symm
  rw [h, galoisPrimeTransport_card p P Q] <;> simp

open scoped Classical in
/-- The deck trace of a prime has the push-pull coefficient at every
prime of the extension, including primes over different base points. -/
theorem galoisPrimeTrace_pushPull_coefficient (P Q : Ideal B)
    [P.IsPrime] [Q.IsPrime] [Algebra.HasSeparableResidueFieldsAt A B (P.under A)] [Fintype G] :
    (∑ g : G, if g • P = Q then (1 : ℕ) else 0) =
      if Q.under A = P.under A then P.inertiaDeg A * Q.ramificationIdx A else 0 := by
  classical
  let p := P.under A
  letI : p.IsPrime := inferInstanceAs ((P.under A).IsPrime)
  letI : P.LiesOver p := ⟨rfl⟩
  by_cases h : Q.under A = p
  · letI : Q.LiesOver p := ⟨h.symm⟩
    rw [if_pos h, galoisPrimeTrace_coefficient (G := G) p P Q,
      ramificationIdxIn_eq_ramificationIdx p Q G, inertiaDegIn_eq_inertiaDeg p P G, mul_comm]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro g _
    have hg : g • P ≠ Q := by
      intro he
      apply h
      rw [← he, Ideal.under_smul]
    rw [if_neg hg]

open scoped Classical in
/-- The deck trace agrees coefficientwise with finite push-pull on
finite formal sums of primes. Only the residue degree of the source
prime and the ramification index of the target prime enter. -/
theorem galoisDivisorTrace_pushPull_coefficient [Fintype G]
    [∀ P : PrimeSpectrum B, Algebra.HasSeparableResidueFieldsAt A B (P.asIdeal.under A)]
    (D : PrimeSpectrum B →₀ ℤ) (Q : PrimeSpectrum B) :
    (∑ g : G, D.sum fun P n => if g • P.asIdeal = Q.asIdeal then n else 0) =
      D.sum fun P n => if Q.asIdeal.under A = P.asIdeal.under A then
        n * (P.asIdeal.inertiaDeg A * Q.asIdeal.ramificationIdx A : ℕ) else 0 := by
  classical
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P _
  letI : P.asIdeal.IsPrime := P.isPrime
  letI : Q.asIdeal.IsPrime := Q.isPrime
  have hN := galoisPrimeTrace_pushPull_coefficient (A := A) (G := G) P.asIdeal Q.asIdeal
  have hZ : (∑ g : G, if g • P.asIdeal = Q.asIdeal then (1 : ℤ) else 0) =
      if Q.asIdeal.under A = P.asIdeal.under A then
        ((P.asIdeal.inertiaDeg A * Q.asIdeal.ramificationIdx A : ℕ) : ℤ) else 0 := by
    exact_mod_cast hN
  calc
    _ = D P * ∑ g : G, if g • P.asIdeal = Q.asIdeal then (1 : ℤ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      split <;> simp [*]
    _ = _ := by rw [hZ]; split <;> simp [*]

end

end Uniruledness.AbelianCover
