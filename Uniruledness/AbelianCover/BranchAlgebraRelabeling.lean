import Uniruledness.AbelianCover.BranchCubicQuotient
import Uniruledness.AbelianCover.BranchRelabeling

/-!
# Local presentations with a different branch in the denominator
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R : Type*} [CommRing R]

private theorem branchFactor_relabel (s : Fin 4 → R) (π : Equiv.Perm (Fin 4))
    (a b : CoverCharacter) :
    branchFactor (s ∘ π) (branchCharacterRelabel π a) (branchCharacterRelabel π b) =
      branchFactor s a b := by
  unfold branchFactor
  exact Fintype.prod_equiv π _ _ (fun i => by simp [branchCarry_relabel])

/-- Permuting the four sections reindexes the character summands and preserves multiplication. -/
noncomputable def branchAlgebraRelabelEquiv (s : Fin 4 → R) (π : Equiv.Perm (Fin 4)) :
    BranchAlgebra s ≃ₐ[R] BranchAlgebra (s ∘ π) := by
  let ρ := branchCharacterRelabel π
  let e : BranchAlgebra s ≃ₗ[R] BranchAlgebra (s ∘ π) :=
    (branchAlgebraCoordinates s).trans
      ((Finsupp.domLCongr ρ.toEquiv).trans (branchAlgebraCoordinates (s ∘ π)).symm)
  have hBasis (a : CoverCharacter) (r : R) :
      e (branchBasis s a r) = branchBasis (s ∘ π) (ρ a) r := by
    change (Finsupp.domLCongr ρ.toEquiv : (CoverCharacter →₀ R) ≃ₗ[R]
      (CoverCharacter →₀ R)) (Finsupp.single a r) = Finsupp.single (ρ a) r
    exact Finsupp.domLCongr_single ρ.toEquiv a r
  exact
    { e.toAddEquiv with
      map_mul' := branchAlgebra_map_mul_of_basis s (s ∘ π) e.toAddEquiv.toAddMonoidHom (by
        intro a b r t
        change e (branchBasis s a r * branchBasis s b t) =
          e (branchBasis s a r) * e (branchBasis s b t)
        simp only [branchBasis_mul, hBasis, map_add, ρ, branchFactor_relabel])
      commutes' := fun r => by
        change e (branchBasis s 0 r) = branchBasis (s ∘ π) 0 r
        rw [hBasis, map_zero] }

/-- The local equations may use any section as denominator once that section is a unit. -/
noncomputable def branchCubicQuotientRelabelEquiv (s : Fin 4 → R) (π : Equiv.Perm (Fin 4))
    (u : Rˣ) (hu : s (π 3) = (u : R)) :
    BranchCubicQuotient (s ∘ π) ≃ₐ[R] BranchAlgebra s :=
  (branchCubicQuotientEquiv (s ∘ π) u hu).trans (branchAlgebraRelabelEquiv s π).symm

/-- Swapping a specified branch with the fourth index makes it the denominator. -/
noncomputable def branchCubicQuotientAtEquiv (s : Fin 4 → R) (j : Fin 4)
    (u : Rˣ) (hu : s j = (u : R)) :
    BranchCubicQuotient (s ∘ Equiv.swap 3 j) ≃ₐ[R] BranchAlgebra s :=
  branchCubicQuotientRelabelEquiv s (Equiv.swap 3 j) u (by simpa using hu)

end Uniruledness.AbelianCover
