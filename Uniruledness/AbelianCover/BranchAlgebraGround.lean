import Uniruledness.AbelianCover.BranchAlgebra

/-!
# The ground algebra of a branch algebra over a coefficient algebra
-/

namespace Uniruledness.AbelianCover

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- A ground-field constant acts through the coefficient algebra. -/
noncomputable def branchAlgebraGround (s : Fin 4 → A) : Algebra K (BranchAlgebra s) :=
  ((algebraMap A (BranchAlgebra s)).comp (algebraMap K A)).toAlgebra

attribute [local instance] branchAlgebraGround

theorem branchAlgebraGround_tower (s : Fin 4 → A) : IsScalarTower K A (BranchAlgebra s) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end Uniruledness.AbelianCover
