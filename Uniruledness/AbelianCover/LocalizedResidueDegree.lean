import Mathlib.RingTheory.RamificationInertia.Inertia
import Uniruledness.AbelianCover.LocalizedCodimensionOnePrimes

/-!
# Residue degrees are preserved by localizing at the base prime
-/

namespace Uniruledness.AbelianCover

open Algebra Ideal IsLocalRing

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- A map surjective on stalks induces an isomorphism of residue fields at each prime. -/
theorem inertiaDeg_eq_one_of_surjectiveOnStalks {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    (hSurj : (algebraMap A C).SurjectiveOnStalks) (Q : Ideal C) [Q.IsPrime] : Q.inertiaDeg A = 1 := by
  let P := Q.under A
  letI := Localization.AtPrime.algebraOfLiesOver P Q
  let L := Algebra.linearMap P.ResidueField Q.ResidueField
  have h : Function.Bijective L := by
    change Function.Bijective (Ideal.ResidueField.map P Q (algebraMap A C) rfl)
    exact hSurj.residueFieldMap_bijective P Q rfl
  rw [Ideal.inertiaDeg_eq P Q]
  exact (LinearEquiv.ofBijective L h).finrank_eq.symm.trans (CommSemiring.finrank_self _)

/-- The residue field extension induced by a localization has degree one. -/
theorem localization_inertiaDeg_eq_one {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    (M : Submonoid A) [IsLocalization M C] (Q : Ideal C) [Q.IsPrime] : Q.inertiaDeg A = 1 :=
  inertiaDeg_eq_one_of_surjectiveOnStalks (RingHom.surjectiveOnStalks_of_isLocalization M C) Q

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable (p : Ideal A) [p.IsPrime]
variable (R : Type*) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R p] [IsLocalRing R]
variable (C : Type*) [CommRing C] [Algebra B C]
variable [IsLocalization (algebraMapSubmonoid B p.primeCompl) C]
variable [Algebra A C] [Algebra R C] [IsScalarTower A B C] [IsScalarTower A R C]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Inertia degrees in the affine chart are the same as in the
semilocal ring used in the norm formula. -/
theorem localizedPrimesOverEquiv_inertiaDeg (P : p.primesOver B) :
    (localizedPrimesOverEquiv p R C P).1.inertiaDeg R = P.1.inertiaDeg A := by
  let Q := (localizedPrimesOverEquiv p R C P).1
  letI : Q.IsPrime := Ideal.primesOver.isPrime _ (localizedPrimesOverEquiv p R C P)
  letI : Q.LiesOver (maximalIdeal R) := Ideal.primesOver.liesOver _ (localizedPrimesOverEquiv p R C P)
  letI : Q.LiesOver P.1 := ⟨(IsLocalization.under_map_of_isPrime_disjoint
    (algebraMapSubmonoid B p.primeCompl) C (Ideal.primesOver.isPrime p P)
    (Ideal.disjoint_primeCompl_of_liesOver P.1 p)).symm⟩
  have hR : (maximalIdeal R).inertiaDeg A = 1 := localization_inertiaDeg_eq_one p.primeCompl _
  have hC : Q.inertiaDeg B = 1 := localization_inertiaDeg_eq_one (algebraMapSubmonoid B p.primeCompl) Q
  calc
    Q.inertiaDeg R = (maximalIdeal R).inertiaDeg A * Q.inertiaDeg R := by rw [hR, one_mul]
    _ = Q.inertiaDeg A := (Ideal.inertiaDeg_tower (R := A) (maximalIdeal R) Q).symm
    _ = P.1.inertiaDeg A * Q.inertiaDeg B := Ideal.inertiaDeg_tower P.1 Q
    _ = P.1.inertiaDeg A := by rw [hC, mul_one]

end

end Uniruledness.AbelianCover
