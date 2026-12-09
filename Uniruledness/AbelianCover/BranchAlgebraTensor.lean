import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.TensorProduct.Basic
import Uniruledness.AbelianCover.BranchAlgebraBaseChange

/-!
# Base change of the finite character algebra
-/

namespace Uniruledness.AbelianCover

open TensorProduct

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring the character algebra along a map of base rings is equivalent to applying
that map to each of the four branch sections. -/
def branchAlgebraTensorEquiv (f : R →+* S) (s : Fin 4 → R) :
    letI := f.toAlgebra
    S ⊗[R] BranchAlgebra s ≃ₐ[S] BranchAlgebra (f ∘ s) := by
  let A := BranchAlgebra s
  let B := BranchAlgebra (f ∘ s)
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra R B := ((algebraMap S B).comp f).toAlgebra
  let _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  let m : A →ₐ[R] B :=
    { branchAlgebraMap f s with commutes' := branchAlgebraMap_algebraMap f s }
  let t : S ⊗[R] A →ₐ[S] B := (AlgHom.liftEquiv R S A B) m
  let l : S ⊗[R] A ≃ₗ[S] B :=
    (AlgebraTensorModule.congr (LinearEquiv.refl S S) (branchAlgebraCoordinates s)).trans
      ((TensorProduct.finsuppScalarRight R S S CoverCharacter).trans
        (branchAlgebraCoordinates (f ∘ s)).symm)
  have h (x : S ⊗[R] A) : t x = l x := by
    induction x with
    | tmul c a =>
      apply (branchAlgebraCoordinates (f ∘ s)).injective
      apply Finsupp.ext
      intro i
      have ht : branchAlgebraCoordinates (f ∘ s) (t (c ⊗ₜ[R] a)) i =
          c * f (branchAlgebraCoordinates s a i) := by
        change branchAlgebraCoordinates (f ∘ s) ((AlgHom.liftEquiv R S A B) m (c ⊗ₜ[R] a)) i = _
        rw [AlgHom.liftEquiv_tmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
        rw [show m a = branchAlgebraMap f s a from rfl, branchAlgebraMap_coordinate]
      rw [ht]
      change c * f (branchAlgebraCoordinates s a i) =
        TensorProduct.finsuppScalarRight R S S CoverCharacter
          (c ⊗ₜ[R] branchAlgebraCoordinates s a) i
      rw [TensorProduct.finsuppScalarRight_apply_tmul_apply]
      exact mul_comm c (f (branchAlgebraCoordinates s a i))
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  exact AlgEquiv.ofBijective t (by
    rw [show (t : S ⊗[R] A → B) = l from funext h]
    exact l.bijective)

end

end Uniruledness.AbelianCover
