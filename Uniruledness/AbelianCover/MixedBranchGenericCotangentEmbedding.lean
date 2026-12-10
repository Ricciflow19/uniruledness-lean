import Uniruledness.AbelianCover.BranchGenericCotangentEvaluation
import Uniruledness.AbelianCover.BranchAlgebraFractionField
import Uniruledness.AbelianCover.MixedBranchAlgebraSmoothness
import Uniruledness.AbelianCover.SmoothCotangentFractionField

/-!
# Regular differentials on a mixed branch model embed into the generic field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential

universe u

noncomputable section

variable {K A F L : Type u} [Field K] [CharZero K] [CommRing A] [IsDomain A]
variable [Field F] [Field L] [Algebra K A] [Algebra K F] [Algebra K L] [Algebra A F]
variable [Algebra F L] [IsScalarTower K A F] [IsScalarTower K F L] [IsFractionRing A F]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the mixed smooth branch model the affine cotangent
map to the specified generic field is injective. -/
theorem mixedBranchGenericCotangent_injective (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L)
    (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ i ∈ J, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ J, IsUnit (branchLocalRatio (s ∘ π) v i))
    [Etale (cubeChartCoordinateMap K A r)] :
    Function.Injective (cotangentOfAlgHom (branchGenericAlgHom (K := K) s e)) := by
  let B := BranchAlgebra s
  let β := branchGenericAlgHom (K := K) s e
  letI : IsDomain B := branchAlgebra_isDomain s e
  letI : Algebra B L := (branchAlgebraToField s e).toAlgebra
  letI : IsScalarTower K B L := IsScalarTower.of_algebraMap_eq (fun k => (β.commutes k).symm)
  letI : IsFractionRing B L := branchAlgebra_isFractionRing s e
  letI : Algebra.Smooth K B := mixedBranchAlgebra_smooth s π v hv r J hr hUnit
  intro x y h
  apply smoothCotangentFractionField_injective K B L
  exact h

end

end Uniruledness.AbelianCover
