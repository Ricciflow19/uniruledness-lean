import Uniruledness.AbelianCover.BranchGenericCotangentEvaluation
import Uniruledness.AbelianCover.NormalizationCharacterSections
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
    (χ : CharacterModule F → L) (p : BranchAlgebra s →ₐ[K] L)
    (q : BranchAlgebra (algebraMap A B ∘ s) →ₐ[K] L)
    (hp : ∀ x, p x = χ (branchAlgebraMap (algebraMap A F) s x))
    (hq : ∀ y, q y = χ (branchAlgebraMap (algebraMap B F) (algebraMap A B ∘ s) y)) :
    q.comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) s) = p := by
  let g := algebraMap A B
  let h := algebraMap B F
  have hh : h.comp g = algebraMap A F := (IsScalarTower.algebraMap_eq A B F).symm
  apply AlgHom.ext
  intro x
  change q (branchAlgebraMap g s x) = p x
  calc
    _ = χ (branchAlgebraMap h (g ∘ s) (branchAlgebraMap g s x)) := hq _
    _ = χ (branchAlgebraMap (h.comp g) s x) :=
      congrArg χ (branchAlgebraMap_comp_apply g h s x)
    _ = χ (branchAlgebraMap (algebraMap A F) s x) :=
      congrArg (fun m : A →+* F => χ (branchAlgebraMap m s x)) hh
    _ = p x := (hp x).symm

end

end Uniruledness.AbelianCover
