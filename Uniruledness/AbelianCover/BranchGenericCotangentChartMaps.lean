import Uniruledness.AbelianCover.BranchGenericCotangentEvaluation
import Uniruledness.AbelianCover.BranchRationalCotangentLocalization

/-!
# Compatible generic maps of a branch algebra and its localizations
-/

namespace Uniruledness.AbelianCover

universe u

noncomputable section

variable {K A B F L : Type u} [CommRing K] [CommRing A] [CommRing B] [Field F] [Field L]
variable [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A B]
variable [Algebra A F] [Algebra B F]
variable [IsScalarTower K A B] [IsScalarTower A B F]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two generic images agree after base change of the branch
coefficients, in the same character frame. -/
theorem branchGenericAlgHom_baseChange (s : Fin 4 → A)
    (χ : (CoverCharacter →₀ F) → L) (p : BranchAlgebra s →ₐ[K] L)
    (q : BranchAlgebra (algebraMap A B ∘ s) →ₐ[K] L)
    (hp : ∀ x, p x = χ (branchAlgebraCoordinates _
      (branchAlgebraMap (algebraMap A F) s x)))
    (hq : ∀ y, q y = χ (branchAlgebraCoordinates _
      (branchAlgebraMap (algebraMap B F) (algebraMap A B ∘ s) y))) :
    q.comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) s) = p := by
  let g := algebraMap A B
  let h := algebraMap B F
  have hh : h.comp g = algebraMap A F := (IsScalarTower.algebraMap_eq A B F).symm
  apply AlgHom.ext
  intro x
  change q (branchAlgebraMap g s x) = p x
  have hCoords : branchAlgebraCoordinates _
      (branchAlgebraMap h (g ∘ s) (branchAlgebraMap g s x)) =
      branchAlgebraCoordinates _ (branchAlgebraMap (algebraMap A F) s x) := by
    ext a
    simp only [branchAlgebraMap_coordinate]
    exact RingHom.congr_fun hh (branchAlgebraCoordinates s x a)
  exact (hq _).trans ((congrArg χ hCoords).trans (hp x).symm)

end

end Uniruledness.AbelianCover
