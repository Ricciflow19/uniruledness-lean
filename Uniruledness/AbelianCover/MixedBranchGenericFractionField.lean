import Uniruledness.AbelianCover.BranchGenericCotangentEvaluation
import Uniruledness.AbelianCover.BranchAlgebraFractionField
import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# The common fraction field of a mixed branch coordinate model
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry

universe u

noncomputable section

variable {K A F L : Type u} [Field K] [CommRing A] [IsDomain A] [Field F] [Field L]
variable [Algebra K A] [Algebra K F] [Algebra K L] [Algebra A F] [Algebra F L]
variable [IsScalarTower K A F] [IsScalarTower K F L] [IsFractionRing A F]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

variable (s : Fin 4 → A) (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L)
variable (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))

private abbrev P := CubicRootAlgebra (branchLocalRatio (s ∘ π) v)

/-- Evaluate the cubic coordinate model in the same field as the
generic character algebra. -/
def mixedBranchGenericAlgHom : P s π v →ₐ[K] L where
  toRingHom := (branchAlgebraToField s e).comp (branchMixedModelEquiv s π v hv).symm.toRingHom
  commutes' k := by
    change branchGenericAlgHom (K := K) s e
      ((branchMixedModelEquiv s π v hv).symm (algebraMap K (P s π v) k)) = _
    rw [IsScalarTower.algebraMap_apply K A (P s π v), AlgEquiv.commutes]
    calc
      _ = algebraMap F L (algebraMap A F (algebraMap K A k)) :=
        branchGenericAlgHom_algebraMap (K := K) s e (algebraMap K A k)
      _ = _ := by rw [← IsScalarTower.algebraMap_apply K A F, ← IsScalarTower.algebraMap_apply K F L]

theorem mixedBranchGenericAlgHom_coeff (a : A) :
    mixedBranchGenericAlgHom (K := K) s e π v hv (algebraMap A (P s π v) a) =
      algebraMap F L (algebraMap A F a) := by
  change branchGenericAlgHom (K := K) s e
    ((branchMixedModelEquiv s π v hv).symm (algebraMap A (P s π v) a)) = _
  rw [AlgEquiv.commutes]
  exact branchGenericAlgHom_algebraMap (K := K) s e a

theorem mixedBranchGenericAlgHom_injective :
    Function.Injective (mixedBranchGenericAlgHom (K := K) s e π v hv) :=
  (branchAlgebraToField_injective s e).comp (branchMixedModelEquiv s π v hv).symm.injective

include e hv in
theorem mixedBranchGeneric_isDomain : IsDomain (P s π v) :=
  Function.Injective.isDomain
    ((branchAlgebraToField s e).comp (branchMixedModelEquiv s π v hv).symm.toRingHom)
    ((branchAlgebraToField_injective s e).comp (branchMixedModelEquiv s π v hv).symm.injective)

theorem mixedBranchGeneric_isScalarTower :
    letI := (mixedBranchGenericAlgHom (K := K) s e π v hv).toRingHom.toAlgebra
    IsScalarTower K (P s π v) L := by
  let g := mixedBranchGenericAlgHom (K := K) s e π v hv
  letI : Algebra (P s π v) L := g.toRingHom.toAlgebra
  letI : SMul K (P s π v) := (inferInstance : Algebra K (P s π v)).toSMul
  change IsScalarTower K (P s π v) L
  exact IsScalarTower.of_algebraMap_eq (R := K) (S := P s π v) (A := L)
    (fun k => (g.commutes k).symm)

set_option maxHeartbeats 2300000 in
set_option backward.isDefEq.respectTransparency false in
theorem mixedBranchGeneric_isFractionRing :
    letI := (mixedBranchGenericAlgHom (K := K) s e π v hv).toRingHom.toAlgebra
    IsFractionRing (P s π v) L := by
  letI := (mixedBranchGenericAlgHom (K := K) s e π v hv).toRingHom.toAlgebra
  letI := (branchAlgebraToField s e).toAlgebra
  letI := branchAlgebra_isFractionRing s e
  exact IsFractionRing.of_ringEquiv_left (branchMixedModelEquiv s π v hv).symm.toRingEquiv (fun _ => rfl)

end

end Uniruledness.AbelianCover
