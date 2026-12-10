import Uniruledness.AbelianCover.BranchAlgebraBaseChange
import Uniruledness.AbelianCover.BranchAlgebraGround

/-!
# Generic evaluation of an affine branch algebra
-/

namespace Uniruledness.AbelianCover

universe u

noncomputable section

variable {K A F L : Type u} [CommRing K] [CommRing A] [Field F] [Field L]
variable [Algebra K A] [Algebra K F] [Algebra K L] [Algebra A F] [Algebra F L]
variable [IsScalarTower K A F] [IsScalarTower K F L]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate an affine character algebra in a specified generic field
while retaining the common coefficient algebra. -/
def branchGenericAlgHom (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L) :
    BranchAlgebra s →ₐ[K] L where
  toRingHom := e.toRingHom.comp (branchAlgebraMap (algebraMap A F) s)
  commutes' k := by
    change e (branchAlgebraMap (algebraMap A F) s
      (algebraMap A (BranchAlgebra s) (algebraMap K A k))) = algebraMap K L k
    rw [branchAlgebraMap_algebraMap, e.commutes,
      ← IsScalarTower.algebraMap_apply K A F, ← IsScalarTower.algebraMap_apply K F L]

set_option backward.isDefEq.respectTransparency false in
theorem branchGenericAlgHom_algebraMap (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L) (a : A) :
    branchGenericAlgHom (K := K) s e (algebraMap A (BranchAlgebra s) a) =
      algebraMap F L (algebraMap A F a) := by
  change e (branchAlgebraMap (algebraMap A F) s (algebraMap A (BranchAlgebra s) a)) = _
  rw [branchAlgebraMap_algebraMap, e.commutes]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchGenericAlgHom_basis (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L) (a : CoverCharacter) (r : A) :
    branchGenericAlgHom (K := K) s e (branchBasis s a r) =
      e (branchBasis (algebraMap A F ∘ s) a (algebraMap A F r)) := by
  change e (branchAlgebraMap (algebraMap A F) s (branchBasis s a r)) = _
  rw [branchAlgebraMap_basis]

end

end Uniruledness.AbelianCover
