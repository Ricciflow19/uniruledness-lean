import Uniruledness.AbelianCover.BranchAlgebraCharacterAction
import Uniruledness.AbelianCover.BranchGenericCotangentEvaluation

/-!
# The action on branch coordinates agrees with its action in the generic field
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

universe u

noncomputable section

variable {K A F L : Type u} [Field K] [CommRing A] [Field F] [Field L]
variable [Algebra K A] [Algebra K F] [Algebra K L] [Algebra A F] [Algebra F L]
variable [IsScalarTower K A F] [IsScalarTower K F L]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ground algebra maps agreeing on the character coordinates agree everywhere. -/
theorem branchAlgebraAlgHom_ext_basis {T : Type u} [CommRing T] [Algebra K T] (s : Fin 4 → A)
    {p q : BranchAlgebra s →ₐ[K] T}
    (h : ∀ a r, p (branchBasis s a r) = q (branchBasis s a r)) : p = q := by
  apply AlgHom.ext
  intro x
  let b := branchAlgebraCoordinates s
  have hb (z : CoverCharacter →₀ A) : p (b.symm z) = q (b.symm z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | single a r => exact h a r
  exact (b.symm_apply_apply x) ▸ hb (b x)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem branchBasis_coeff_mul (s : Fin 4 → F) (a : CoverCharacter) (c r : F) :
    branchBasis s a (c * r) = c • branchBasis s a r := by
  apply (branchAlgebraCoordinates s).injective
  rw [map_smul]
  change Finsupp.single a (c * r) = c • (Finsupp.single a r : CoverCharacter →₀ F)
  rw [Finsupp.smul_single, smul_eq_mul]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- A generic field operator acting by the prescribed weights on the
generic basis intertwines the deck action of every affine branch model. -/
theorem branchGenericAlgHom_intertwines (s : Fin 4 → A)
    (e : BranchAlgebra (algebraMap A F ∘ s) ≃ₐ[F] L)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (g : CoverCharacter) (σ : L ≃ₐ[F] L)
    (hσ : ∀ a r, σ (e (branchBasis (algebraMap A F ∘ s) a r)) =
      algebraMap F L (algebraMap K F (ξ ^ (∑ i : Fin 3, a i * g i).val)) *
        e (branchBasis (algebraMap A F ∘ s) a r)) :
    let p := branchGenericAlgHom (K := K) s e
    p.comp ((branchAlgebraCharacterAction s hξ g).restrictScalars K) =
      (σ.restrictScalars K).toAlgHom.comp p := by
  let p := branchGenericAlgHom (K := K) s e
  apply branchAlgebraAlgHom_ext_basis s
  intro a r
  let c := ξ ^ (∑ i : Fin 3, a i * g i).val
  let cF := algebraMap K F c
  let t := algebraMap A F ∘ s
  let w : BranchAlgebra t := branchBasis t a (algebraMap A F r)
  change p (branchAlgebraCharacterAction s hξ g (branchBasis s a r)) = σ (p (branchBasis s a r))
  have hCoeff : algebraMap A F (algebraMap K A c * r) = cF * algebraMap A F r := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply K A F] <;> rfl
  calc
    _ = p (branchBasis s a (algebraMap K A c * r)) :=
      congrArg p (branchAlgebraCharacterAction_basis s hξ g a r)
    _ = e (branchBasis t a (algebraMap A F (algebraMap K A c * r))) :=
      branchGenericAlgHom_basis (K := K) s e a _
    _ = e (branchBasis t a (cF * algebraMap A F r)) := congrArg (e ∘ branchBasis t a) hCoeff
    _ = e (cF • w) := congrArg e (branchBasis_coeff_mul t a cF (algebraMap A F r))
    _ = algebraMap F L cF * e w := by
      change e (algebraMap F (BranchAlgebra (algebraMap A F ∘ s)) cF * w) = _
      exact (e.map_mul _ _).trans (congrArg (fun z : L => z * e w) (e.commutes cF))
    _ = σ (e w) := (hσ a (algebraMap A F r)).symm
    _ = _ := congrArg σ (branchGenericAlgHom_basis (K := K) s e a r).symm

end

end Uniruledness.AbelianCover
