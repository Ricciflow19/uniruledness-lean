import Mathlib.NumberTheory.RamificationInertia.Galois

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

end

end Uniruledness.AbelianCover
