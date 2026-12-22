import Uniruledness.AbelianCover.AffineCotangentDerivationsLocalize

/-!
# Compatibility of derivation extensions with section restrictions
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {K A B C M N : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]
variable [Algebra A B] [Algebra A C] [Algebra B C]
variable [IsScalarTower K A B] [IsScalarTower K B C] [IsScalarTower A B C]
variable [AddCommGroup M] [Module K M] [Module B M] [IsScalarTower K B M]
variable [AddCommGroup N] [Module K N] [Module A N] [Module B N] [Module C N]
variable [IsScalarTower K A N] [IsScalarTower K B N] [IsScalarTower K C N]
variable [IsScalarTower A B N] [IsScalarTower B C N]

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a localization, compatibility of two derivations with a ring
restriction and a module restriction can be checked on the original ring. -/
theorem derivation_restrict_compatible_of_isLocalization (S : Submonoid A) [IsLocalization S B]
    (d : Derivation K B M) (e : Derivation K C N) (q : M →ₗ[B] N)
    (h : ∀ a : A, e (algebraMap B C (algebraMap A B a)) = q (d (algebraMap A B a))) :
    ∀ b : B, e (algebraMap B C b) = q (d b) := by
  let D := e.compAlgebraMap B
  let E := q.compDer d
  have hEq : D.compAlgebraMap A = E.compAlgebraMap A := by
    apply DFunLike.ext
    exact h
  have hDE := derivation_compAlgebraMap_injective_of_isLocalization S hEq
  exact fun b => DFunLike.congr_fun hDE b

end

end Uniruledness.AbelianCover
