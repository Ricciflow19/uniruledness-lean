import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Uniruledness.AbelianCover.BranchAlgebraBaseChange

/-!
# The fraction field of the affine character algebra
-/

namespace Uniruledness.AbelianCover

variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Field L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L]

/-- The ring map from the affine character algebra to its given generic fiber field. -/
noncomputable def branchAlgebraToField (s : Fin 4 → R)
    (e : BranchAlgebra (algebraMap R K ∘ s) ≃ₐ[K] L) : BranchAlgebra s →+* L :=
  e.toRingHom.comp (branchAlgebraMap (algebraMap R K) s)

theorem branchAlgebraToField_injective (s : Fin 4 → R)
    (e : BranchAlgebra (algebraMap R K ∘ s) ≃ₐ[K] L) :
    Function.Injective (branchAlgebraToField s e) :=
  e.injective.comp (branchAlgebraMap_injective _ _ (IsFractionRing.injective R K))

theorem branchAlgebra_isDomain (s : Fin 4 → R)
    (e : BranchAlgebra (algebraMap R K ∘ s) ≃ₐ[K] L) : IsDomain (BranchAlgebra s) :=
  Function.Injective.isDomain _ (branchAlgebraToField_injective s e)

/-- The affine character algebra is finite over the base from its finite character basis. -/
theorem branchAlgebra_moduleFinite (s : Fin 4 → R) : Module.Finite R (BranchAlgebra s) :=
  Module.Finite.of_surjective (branchAlgebraCoordinates s).symm.toLinearMap
    (branchAlgebraCoordinates s).symm.surjective

theorem branchAlgebraToField_isScalarTower [Algebra R L] [IsScalarTower R K L]
    (s : Fin 4 → R) (e : BranchAlgebra (algebraMap R K ∘ s) ≃ₐ[K] L) :
    letI := (branchAlgebraToField s e).toAlgebra
    IsScalarTower R (BranchAlgebra s) L := by
  let _ : Algebra (BranchAlgebra s) L := (branchAlgebraToField s e).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap R L r = e (branchAlgebraMap (algebraMap R K) s (algebraMap R _ r))
  rw [branchAlgebraMap_algebraMap, e.commutes, IsScalarTower.algebraMap_apply R K L]

/-- Every element of the generic fiber field has a denominator from the base ring. -/
theorem branchAlgebra_clearDenominators (s : Fin 4 → R)
    (e : BranchAlgebra (algebraMap R K ∘ s) ≃ₐ[K] L) (z : L) :
    ∃ (x : BranchAlgebra s) (d : nonZeroDivisors R),
      z * branchAlgebraToField s e (algebraMap R (BranchAlgebra s) (d : R)) =
        branchAlgebraToField s e x := by
  classical
  let c := e.symm z
  let v := branchAlgebraCoordinates (algebraMap R K ∘ s) c
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) (S := K)
    (Finset.univ : Finset CoverCharacter) (fun a => v a)
  choose a ha using fun i : CoverCharacter => hd i (Finset.mem_univ i)
  let x : BranchAlgebra s := Finsupp.equivFunOnFinite.symm a
  let m := branchAlgebraMap (algebraMap R K) s
  have hsc : m x = (algebraMap R K (d : R)) • c := by
    apply (branchAlgebraCoordinates (algebraMap R K ∘ s)).injective
    rw [map_smul]
    ext i
    rw [branchAlgebraMap_coordinate]
    change algebraMap R K (a i) = _
    rw [Finsupp.smul_apply, smul_eq_mul]
    simpa only [Algebra.smul_def] using ha i
  refine ⟨x, d, ?_⟩
  change z * e (m (algebraMap R (BranchAlgebra s) (d : R))) = e (m x)
  rw [hsc, branchAlgebraMap_algebraMap, Algebra.smul_def, map_mul,
    e.commutes, e.apply_symm_apply, mul_comm]

/-- The generically field-valued character algebra has the given generic field as its fraction field. -/
theorem branchAlgebra_isFractionRing (s : Fin 4 → R)
    (e : BranchAlgebra (algebraMap R K ∘ s) ≃ₐ[K] L) :
    letI := (branchAlgebraToField s e).toAlgebra
    IsFractionRing (BranchAlgebra s) L := by
  let _ : Algebra (BranchAlgebra s) L := (branchAlgebraToField s e).toAlgebra
  let _ : IsDomain (BranchAlgebra s) := branchAlgebra_isDomain s e
  have hInj := branchAlgebraToField_injective s e
  refine ⟨?_, ?_, ?_⟩
  · intro d
    exact IsFractionRing.isUnit_map_of_injective hInj d
  · intro z
    obtain ⟨x, d, hz⟩ := branchAlgebra_clearDenominators s e z
    have hd : algebraMap R (BranchAlgebra s) (d : R) ≠ 0 := by
      intro he
      have h : Finsupp.single (0 : CoverCharacter) (d : R) 0 =
          (0 : CoverCharacter →₀ R) 0 :=
        congrArg (fun y : CoverCharacter →₀ R => y 0) he
      exact nonZeroDivisors.ne_zero d.property (by simpa using h)
    exact ⟨⟨x, ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩⟩, hz⟩
  · intro x y h
    exact ⟨1, by rw [hInj h]⟩

end Uniruledness.AbelianCover
