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
      e (branchBasis s a r) = branchBasis (s ∘ π) (ρ a) r :=
    Finsupp.domLCongr_single ρ.toEquiv a r
  let element (x : CoverCharacter →₀ R) : BranchAlgebra s := x
  have hMul (x y : CoverCharacter →₀ R) :
      e (element x * element y) = e (element x) * e (element y) := by
    induction x using Finsupp.induction_linear generalizing y with
    | zero =>
      change e (0 * element y) = e 0 * e (element y)
      rw [zero_mul (element y), e.map_zero, zero_mul]
    | add x₁ x₂ h₁ h₂ =>
      change e ((element x₁ + element x₂) * element y) = e (element x₁ + element x₂) * e (element y)
      rw [add_mul (element x₁) (element x₂) (element y), e.map_add, h₁ y, h₂ y, e.map_add, add_mul]
    | single a r =>
      induction y using Finsupp.induction_linear with
      | zero =>
        change e (element (Finsupp.single a r) * 0) = e (element (Finsupp.single a r)) * e 0
        rw [mul_zero (element (Finsupp.single a r)), e.map_zero, mul_zero]
      | add y₁ y₂ h₁ h₂ =>
        change e (element (Finsupp.single a r) * (element y₁ + element y₂)) =
          e (element (Finsupp.single a r)) * e (element y₁ + element y₂)
        rw [mul_add (element (Finsupp.single a r)) (element y₁) (element y₂),
          e.map_add, h₁, h₂, e.map_add, mul_add]
      | single b t =>
        change e (branchBasis s a r * branchBasis s b t) =
          e (branchBasis s a r) * e (branchBasis s b t)
        simp only [branchBasis_mul, hBasis, map_add, ρ, branchFactor_relabel]
  exact
    { e.toAddEquiv with
      map_mul' := hMul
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
