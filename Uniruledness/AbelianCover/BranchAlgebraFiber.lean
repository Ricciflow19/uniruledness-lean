import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Uniruledness.AbelianCover.BranchAlgebra

/-!
# The character algebra over the generic point
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem evaluateBranchRadicals_single (s : Fin 4 → R) (t : Fin 3 → S)
    (ht : ∀ i, t i ^ 3 * algebraMap R S (s 3) = algebraMap R S (s i.castSucc))
    (a : CoverCharacter) (r : R) :
    evaluateBranchRadicals s t ht (Finsupp.single a r : BranchAlgebra s) =
      algebraMap R S r * branchEvaluationMonomial s t a := by
  simp [evaluateBranchRadicals, Algebra.smul_def]

private theorem coordinateCharacter_degree (i : Fin 3) :
    characterDegree (Pi.single i (1 : ZMod 3)) = 1 := by
  fin_cases i <;> decide

private theorem branchEvaluationMonomial_coordinate (s : Fin 4 → R) (t : Fin 3 → S) (i : Fin 3) :
    branchEvaluationMonomial s t (Pi.single i 1) = algebraMap R S (s 3) * t i := by
  rw [branchEvaluationMonomial, coordinateCharacter_degree, pow_one]
  congr 1
  rw [Finset.prod_eq_single i]
  · have hv : (1 : ZMod 3).val = 1 := by decide
    simp [hv]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

section Field

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- At a field-valued chart where the denominator is nonzero and the cube roots generate
the degree-27 extension, the character algebra identifies with that extension. -/
noncomputable def branchAlgebraGenericFiberEquiv (s : Fin 4 → K) (hs : s 3 ≠ 0) (t : Fin 3 → L)
    (ht : ∀ i, t i ^ 3 * algebraMap K L (s 3) = algebraMap K L (s i.castSucc))
    (hgen : Algebra.adjoin K (Set.range t) = ⊤) (hDim : Module.finrank K L = 27) :
    BranchAlgebra s ≃ₐ[K] L := by
  let e := evaluateBranchRadicals s t ht
  have hmem (i : Fin 3) : t i ∈ e.range := by
    refine ⟨Finsupp.single (Pi.single i 1) (s 3)⁻¹, ?_⟩
    change evaluateBranchRadicals s t ht _ = _
    rw [evaluateBranchRadicals_single, branchEvaluationMonomial_coordinate, map_inv₀,
      ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero (algebraMap K L)).mpr hs), one_mul]
  have hTop : e.range = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact Algebra.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
  have hSurj : Function.Surjective e := by
    intro x
    have hx : x ∈ e.range := hTop.symm ▸ Subalgebra.mem_top
    exact hx
  let _ : FiniteDimensional K (BranchAlgebra s) := FiniteDimensional.of_injective
    (branchAlgebraCoordinates s).toLinearMap (branchAlgebraCoordinates s).injective
  have hEq : Module.finrank K (BranchAlgebra s) = Module.finrank K L :=
    (branchAlgebra_finrank s).trans hDim.symm
  have hInj : Function.Injective e.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEq).mpr hSurj
  exact AlgEquiv.ofBijective e ⟨hInj, hSurj⟩

end Field

end Uniruledness.AbelianCover
