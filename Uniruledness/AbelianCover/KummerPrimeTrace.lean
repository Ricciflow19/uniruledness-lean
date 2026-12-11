import Uniruledness.AbelianCover.GaloisPrimeTrace
import Uniruledness.AbelianCover.KummerField

/-!
# Galois multiplicities for the cubic radical field
-/

namespace Uniruledness.AbelianCover

open Ideal Module
open scoped Pointwise

noncomputable section

variable {F : Type*} [Field F] [CharZero F] (f : Fin 3 → F)

/-- The common splitting field of the branch equations is Galois
over a base field of characteristic zero. -/
theorem kummerField_isGalois : IsGalois F (KummerField f) where
  to_isSeparable := inferInstance
  to_normal := Normal.of_isSplittingField (branchPolynomial f)

section integralClosure

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [IsIntegrallyClosed A]
  [aAB : Algebra A B] [Module.Finite A B] [Flat A B]
  [aAF : Algebra A F] [IsFractionRing A F]
  [aAL : Algebra A (KummerField f)] [aBL : Algebra B (KummerField f)] [IsFractionRing B (KummerField f)]
  [hTowerF : @IsScalarTower A F (KummerField f) aAF.toSMul
    (inferInstanceAs (Algebra F (KummerField f))).toSMul aAL.toSMul]
  [hTowerB : @IsScalarTower A B (KummerField f) aAB.toSMul aBL.toSMul aAL.toSMul]
  [IsIntegralClosure B A (KummerField f)]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Galois action on an integral closure in the radical field has
exactly the local multiplicity required for the finite divisor
push-pull formula. -/
theorem kummerIntegralClosure_primeTransport_card (p : Ideal A) (P Q : Ideal B)
    [p.IsPrime] [P.IsPrime] [Q.IsPrime] [P.LiesOver p] [Q.LiesOver p]
    [Algebra.HasSeparableResidueFieldsAt A B p] :
    letI := @IsIntegralClosure.MulSemiringAction A F (KummerField f) B
      _ _ _ _ _ _ _ _ _ _ hTowerF hTowerB _ _ _ _
    Nat.card {σ : Gal(KummerField f/F) // σ • P = Q} = p.ramificationIdxIn B * p.inertiaDegIn B := by
  let L := KummerField f
  letI : IsGalois F L := kummerField_isGalois f
  letI : MulSemiringAction Gal(L/F) B :=
    @IsIntegralClosure.MulSemiringAction A F L B _ _ _ _ _ _ _ _ _ _ hTowerF hTowerB _ _ _ _
  letI : IsGaloisGroup Gal(L/F) A B := IsGaloisGroup.of_isFractionRing _ A B F L
  exact galoisPrimeTransport_card (G := Gal(L/F)) p P Q

end integralClosure

end

end Uniruledness.AbelianCover
