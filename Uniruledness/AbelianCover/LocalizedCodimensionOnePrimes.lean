import Mathlib.RingTheory.Localization.AtPrime.Extension

/-!
# Primes above a codimension-one point after localizing the base
-/

namespace Uniruledness.AbelianCover

open Algebra Ideal IsLocalRing IsLocalization

noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable (p : Ideal A) [p.IsPrime]
variable (R : Type*) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R p] [IsLocalRing R]
variable (C : Type*) [CommRing C] [Algebra B C]
variable [IsLocalization (algebraMapSubmonoid B p.primeCompl) C]
variable [Algebra A C] [Algebra R C] [IsScalarTower A B C] [IsScalarTower A R C]

/-- Localizing a chart at the complement of a base prime identifies the
primes above it with those above the maximal ideal of the localized base.
The original chart can have arbitrary dimension. -/
def localizedPrimesOverEquiv : p.primesOver B ≃o (maximalIdeal R).primesOver C where
  toFun P :=
    ⟨P.1.map (algebraMap B C), IsLocalization.AtPrime.isPrime_map_of_liesOver B p C P.1,
      IsLocalization.AtPrime.liesOver_map_of_liesOver p R C P.1⟩
  invFun Q :=
    ⟨Q.1.under B, Ideal.IsPrime.under B Q.1,
      IsLocalization.AtPrime.liesOver_comap_of_liesOver p R Q.1⟩
  left_inv P := by
    apply Subtype.ext
    exact IsLocalization.under_map_of_isPrime_disjoint _ _ (primesOver.isPrime p P)
      (Ideal.disjoint_primeCompl_of_liesOver P.1 p)
  right_inv Q := by
    apply Subtype.ext
    exact IsLocalization.map_under (algebraMapSubmonoid B p.primeCompl) C Q.1
  map_rel_iff' {P Q} := by
    change P.1.map (algebraMap B C) ≤ Q.1.map (algebraMap B C) ↔ P.1 ≤ Q.1
    refine ⟨fun h => ?_, Ideal.map_mono⟩
    have hP := IsLocalization.under_map_of_isPrime_disjoint (algebraMapSubmonoid B p.primeCompl) C
      (primesOver.isPrime p P) (Ideal.disjoint_primeCompl_of_liesOver P.1 p)
    have hQ := IsLocalization.under_map_of_isPrime_disjoint (algebraMapSubmonoid B p.primeCompl) C
      (primesOver.isPrime p Q) (Ideal.disjoint_primeCompl_of_liesOver Q.1 p)
    rw [← hP, ← hQ]
    exact Ideal.comap_mono h

@[simp]
theorem localizedPrimesOverEquiv_apply (P : p.primesOver B) :
    (localizedPrimesOverEquiv p R C P).1 = P.1.map (algebraMap B C) := rfl

@[simp]
theorem localizedPrimesOverEquiv_symm_apply (Q : (maximalIdeal R).primesOver C) :
    ((localizedPrimesOverEquiv p R C).symm Q).1 = Q.1.under B := rfl

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local ring at a prime is preserved by the intervening
localization at the complement of the base prime. -/
def localizedPrimesOverLocalRingEquiv (P : p.primesOver B) :
    let D := Localization.AtPrime (localizedPrimesOverEquiv p R C P).1
    letI : Algebra B D := ((algebraMap C D).comp (algebraMap B C)).toAlgebra
    Localization.AtPrime P.1 ≃ₐ[B] D := by
  let Q := (localizedPrimesOverEquiv p R C P).1
  let D := Localization.AtPrime Q
  letI : Algebra B D := ((algebraMap C D).comp (algebraMap B C)).toAlgebra
  letI : IsScalarTower B C D := IsScalarTower.of_algebraMap_eq' rfl
  have hQ : Q.under B = P.1 := IsLocalization.under_map_of_isPrime_disjoint
    (algebraMapSubmonoid B p.primeCompl) C (primesOver.isPrime p P)
    (Ideal.disjoint_primeCompl_of_liesOver P.1 p)
  letI : IsLocalization.AtPrime D P.1 := by
    rw [← hQ]
    exact isLocalization_isLocalization_atPrime_isLocalization (algebraMapSubmonoid B p.primeCompl) D Q
  exact Localization.algEquiv P.1.primeCompl D

end

end Uniruledness.AbelianCover
