import Uniruledness.AbelianCover.BranchAlgebra

/-!
# Coefficient maps for the local character algebra
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A map of coefficient rings acts on the local character algebra componentwise. -/
noncomputable def branchAlgebraMap (f : R →+* S) (s : Fin 4 → R) :
    BranchAlgebra s →+* BranchAlgebra (f ∘ s) := by
  let m : BranchAlgebra s →+ BranchAlgebra (f ∘ s) := Finsupp.mapRange.addMonoidHom f.toAddMonoidHom
  have hBasis (a : CoverCharacter) (r : R) :
      m (branchBasis s a r) = branchBasis (f ∘ s) a (f r) :=
    Finsupp.mapRange_single f f.map_zero a r
  have hFactor (a b : CoverCharacter) : f (branchFactor s a b) = branchFactor (f ∘ s) a b := by
    simp [branchFactor]
  have hMul (x y : CoverCharacter →₀ R) :
      m ((show BranchAlgebra s from x) * y) = m x * m y := by
    induction x using Finsupp.induction_linear generalizing y with
    | zero => exact by simp
    | add x₁ x₂ h₁ h₂ =>
      change m (((x₁ : BranchAlgebra s) + x₂) * y) = m (x₁ + x₂) * m y
      simp only [add_mul, map_add, h₁, h₂]
    | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => exact by simp
      | add y₁ y₂ h₁ h₂ =>
        change m (branchBasis s a r * ((y₁ : BranchAlgebra s) + y₂)) =
          m (branchBasis s a r) * m (y₁ + y₂)
        simp only [mul_add, map_add, h₁, h₂]
      | single b t =>
        change m (branchBasis s a r * branchBasis s b t) =
          m (branchBasis s a r) * m (branchBasis s b t)
        simp [hBasis, hFactor]
  exact
    { m with
      map_one' := by
        change m (branchBasis s 0 1) = branchBasis (f ∘ s) 0 1
        rw [hBasis, map_one]
      map_mul' := hMul }

@[simp]
theorem branchAlgebraMap_basis (f : R →+* S) (s : Fin 4 → R) (a : CoverCharacter) (r : R) :
    branchAlgebraMap f s (branchBasis s a r) = branchBasis (f ∘ s) a (f r) :=
  Finsupp.mapRange_single f f.map_zero a r

@[simp]
theorem branchAlgebraMap_algebraMap (f : R →+* S) (s : Fin 4 → R) (r : R) :
    branchAlgebraMap f s (algebraMap R (BranchAlgebra s) r) =
      algebraMap S (BranchAlgebra (f ∘ s)) (f r) :=
  branchAlgebraMap_basis f s 0 r

theorem branchAlgebraMap_coordinate (f : R →+* S) (s : Fin 4 → R) (x : BranchAlgebra s)
    (a : CoverCharacter) :
    branchAlgebraCoordinates (f ∘ s) (branchAlgebraMap f s x) a = f (branchAlgebraCoordinates s x a) :=
  Finsupp.mapRange_apply

/-- An embedding of coefficient rings induces an embedding of the character algebras. -/
theorem branchAlgebraMap_injective (f : R →+* S) (s : Fin 4 → R) (hf : Function.Injective f) :
    Function.Injective (branchAlgebraMap f s) :=
  Finsupp.mapRange_injective f f.map_zero hf

end Uniruledness.AbelianCover
