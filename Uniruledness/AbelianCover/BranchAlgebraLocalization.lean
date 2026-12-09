import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integer
import Uniruledness.AbelianCover.BranchAlgebraBaseChange

/-!
# Localizing the character algebra over its coefficient ring
-/

namespace Uniruledness.AbelianCover

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem branchAlgebraMap_isScalarTower (s : Fin 4 → R) :
    letI := (branchAlgebraMap (algebraMap R S) s).toAlgebra
    IsScalarTower R (BranchAlgebra s) (BranchAlgebra (algebraMap R S ∘ s)) := by
  letI := (branchAlgebraMap (algebraMap R S) s).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro r
  exact (branchAlgebraMap_algebraMap (algebraMap R S) s r).symm

/-- Inverting coefficient denominators in the branch algebra is the same as
forming the branch algebra of the restricted sections over the localized ring. -/
theorem branchAlgebraMap_isLocalization (M : Submonoid R) [IsLocalization M S]
    (hinj : Function.Injective (algebraMap R S)) (s : Fin 4 → R) :
    letI := (branchAlgebraMap (algebraMap R S) s).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (BranchAlgebra s) M)
      (BranchAlgebra (algebraMap R S ∘ s)) := by
  classical
  letI := (branchAlgebraMap (algebraMap R S) s).toAlgebra
  let m := branchAlgebraMap (algebraMap R S) s
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, d, hd, rfl⟩
    change IsUnit (m (algebraMap R (BranchAlgebra s) d))
    rw [branchAlgebraMap_algebraMap]
    exact (IsLocalization.map_units S (⟨d, hd⟩ : M)).map (algebraMap S _)
  · intro c
    let v := branchAlgebraCoordinates (algebraMap R S ∘ s) c
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples M (S := S)
      (Finset.univ : Finset CoverCharacter) (fun a => v a)
    choose a ha using fun i : CoverCharacter => hd i (Finset.mem_univ i)
    let x : BranchAlgebra s := Finsupp.equivFunOnFinite.symm a
    refine ⟨⟨x, ⟨algebraMap R (BranchAlgebra s) (d : R), d, d.property, rfl⟩⟩, ?_⟩
    change c * m (algebraMap R (BranchAlgebra s) (d : R)) = m x
    rw [branchAlgebraMap_algebraMap, mul_comm, ← Algebra.smul_def]
    symm
    apply (branchAlgebraCoordinates (algebraMap R S ∘ s)).injective
    rw [map_smul]
    ext i
    rw [branchAlgebraMap_coordinate]
    change algebraMap R S (a i) = _
    rw [Finsupp.smul_apply, smul_eq_mul]
    simpa only [Algebra.smul_def] using ha i
  · intro x y h
    exact ⟨1, by rw [branchAlgebraMap_injective _ s hinj h]⟩

/-- A principal affine restriction in the base localizes the character algebra
at the same element of the coefficient ring. -/
theorem branchAlgebraMap_isLocalizationAway (f : R) [IsLocalization.Away f S]
    (hinj : Function.Injective (algebraMap R S)) (s : Fin 4 → R) :
    letI := (branchAlgebraMap (algebraMap R S) s).toAlgebra
    IsLocalization.Away (algebraMap R (BranchAlgebra s) f) (BranchAlgebra (algebraMap R S ∘ s)) := by
  letI := (branchAlgebraMap (algebraMap R S) s).toAlgebra
  have h := branchAlgebraMap_isLocalization (Submonoid.powers f) hinj s
  change IsLocalization (Submonoid.powers (algebraMap R (BranchAlgebra s) f)) _
  simpa only [Algebra.algebraMapSubmonoid, MonoidHom.map_powers] using h

end Uniruledness.AbelianCover
