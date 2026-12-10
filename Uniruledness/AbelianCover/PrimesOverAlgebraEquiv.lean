import Uniruledness.AbelianCover.LocalizedResidueDegree

/-!
# Primes, orders, and residue degrees under an algebra equivalence
-/

namespace Uniruledness.AbelianCover

open Ideal

noncomputable section

variable {R C D : Type*} [CommRing R] [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
variable (e : C ≃ₐ[R] D) (p : Ideal R)

/-- An algebra equivalence matches the primes over a fixed base ideal. -/
def algEquivPrimesOverEquiv : p.primesOver C ≃ p.primesOver D where
  toFun P := ⟨P.1.map e, inferInstance, inferInstance⟩
  invFun Q := ⟨Q.1.comap e, inferInstance, inferInstance⟩
  left_inv P := by
    apply Subtype.ext
    change (P.1.map e.toRingEquiv).comap e.toRingEquiv = P.1
    rw [Ideal.map_comap_of_equiv, Ideal.comap_of_equiv]
  right_inv Q := Subtype.ext (Q.1.map_comap_eq_self_of_equiv e)

set_option backward.isDefEq.respectTransparency false in
/-- Corresponding primes under the equivalence have the same inertia degree. -/
theorem algEquivPrimesOverEquiv_inertiaDeg (P : p.primesOver C) :
    (algEquivPrimesOverEquiv e p P).1.inertiaDeg R = P.1.inertiaDeg R := by
  let Q := (algEquivPrimesOverEquiv e p P).1
  letI : Q.IsPrime := (algEquivPrimesOverEquiv e p P).2.1
  letI : Algebra C D := e.toRingHom.toAlgebra
  letI : IsScalarTower R C D := IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  letI : Q.LiesOver P.1 :=
    ⟨congrArg (fun T : p.primesOver C => T.1) ((algEquivPrimesOverEquiv e p).left_inv P).symm⟩
  have hSurj : (algebraMap C D).SurjectiveOnStalks :=
    RingHom.surjectiveOnStalks_of_surjective e.surjective
  change Q.inertiaDeg R = P.1.inertiaDeg R
  rw [Ideal.inertiaDeg_tower P.1 Q, inertiaDeg_eq_one_of_surjectiveOnStalks hSurj Q, mul_one]

/-- The algebra equivalence gives the local ring equivalence at each
pair of corresponding primes. -/
def algEquivPrimesOverLocalRingEquiv (P : p.primesOver C) :
    Localization.AtPrime P.1 ≃ₐ[R] Localization.AtPrime (algEquivPrimesOverEquiv e p P).1 :=
  Localization.localAlgEquiv P.1 (algEquivPrimesOverEquiv e p P).1 e
    (congrArg (fun T : p.primesOver C => T.1) ((algEquivPrimesOverEquiv e p).left_inv P).symm)

end

end Uniruledness.AbelianCover
