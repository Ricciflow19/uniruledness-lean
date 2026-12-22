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
  exact
    { m with
      map_one' := by
        change m (branchBasis s 0 1) = branchBasis (f ∘ s) 0 1
        rw [hBasis, map_one]
      map_mul' := branchAlgebra_map_mul_of_basis s (f ∘ s) m (by
        intro a b r t
        simp [hBasis, hFactor]) }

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
