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
      m (branchBasis s a r) = branchBasis (f ∘ s) a (f r) := by
    change Finsupp.mapRange f f.map_zero (Finsupp.single a r) = Finsupp.single a (f r)
    exact Finsupp.mapRange_single
  have hFactor (a b : CoverCharacter) : f (branchFactor s a b) = branchFactor (f ∘ s) a b := by
    simp [branchFactor]
  let element (x : CoverCharacter →₀ R) : BranchAlgebra s := x
  have hMul (x y : CoverCharacter →₀ R) :
      m (element x * element y) = m (element x) * m (element y) := by
    induction x using Finsupp.induction_linear generalizing y with
    | zero =>
      change m (0 * element y) = m 0 * m (element y)
      rw [zero_mul (element y), m.map_zero, zero_mul]
    | add x₁ x₂ h₁ h₂ =>
      change m ((element x₁ + element x₂) * element y) = m (element x₁ + element x₂) * m (element y)
      rw [add_mul (element x₁) (element x₂) (element y), m.map_add, h₁ y, h₂ y, m.map_add, add_mul]
    | single a r =>
      induction y using Finsupp.induction_linear with
      | zero =>
        change m (element (Finsupp.single a r) * 0) = m (element (Finsupp.single a r)) * m 0
        rw [mul_zero (element (Finsupp.single a r)), m.map_zero, mul_zero]
      | add y₁ y₂ h₁ h₂ =>
        change m (element (Finsupp.single a r) * (element y₁ + element y₂)) =
          m (element (Finsupp.single a r)) * m (element y₁ + element y₂)
        rw [mul_add (element (Finsupp.single a r)) (element y₁) (element y₂),
          m.map_add, h₁, h₂, m.map_add, mul_add]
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
    branchAlgebraMap f s (branchBasis s a r) = branchBasis (f ∘ s) a (f r) := by
  change Finsupp.mapRange f f.map_zero (Finsupp.single a r) = Finsupp.single a (f r)
  exact Finsupp.mapRange_single

@[simp]
theorem branchAlgebraMap_algebraMap (f : R →+* S) (s : Fin 4 → R) (r : R) :
    branchAlgebraMap f s (algebraMap R (BranchAlgebra s) r) =
      algebraMap S (BranchAlgebra (f ∘ s)) (f r) :=
  branchAlgebraMap_basis f s 0 r

theorem branchAlgebraMap_coordinate (f : R →+* S) (s : Fin 4 → R) (x : BranchAlgebra s)
    (a : CoverCharacter) :
    branchAlgebraCoordinates (f ∘ s) (branchAlgebraMap f s x) a = f (branchAlgebraCoordinates s x a) := by
  change Finsupp.mapRange f f.map_zero x a = f ((show CoverCharacter →₀ R from x) a)
  exact Finsupp.mapRange_apply

/-- An embedding of coefficient rings induces an embedding of the character algebras. -/
theorem branchAlgebraMap_injective (f : R →+* S) (s : Fin 4 → R) (hf : Function.Injective f) :
    Function.Injective (branchAlgebraMap f s) := by
  change Function.Injective (Finsupp.mapRange (α := CoverCharacter) f f.map_zero)
  exact Finsupp.mapRange_injective f f.map_zero hf

end Uniruledness.AbelianCover
