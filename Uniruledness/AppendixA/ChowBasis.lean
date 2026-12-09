import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Matrix.Basic
import Uniruledness.AppendixA.ChowReduction

/-!
# An integral basis for the fan presentation

The three multiplication matrices commute and satisfy the defining relations.
The first column of the matrix of a standard monomial is its coordinate vector.
This gives an independent certificate of the uniqueness of monomial reduction.
-/

namespace Uniruledness.AppendixA

open scoped BigOperators

private abbrev ChowMatrix := Matrix (Fin 8) (Fin 8) ℤ

set_option maxRecDepth 8192 in
private theorem chowMultiplication_comm (i j : Fin 3) :
    chowMultiplication i * chowMultiplication j = chowMultiplication j * chowMultiplication i := by
  fin_cases i <;> fin_cases j <;> apply Matrix.ext <;> decide

private abbrev ChowCentralizer := Subring.centralizer (Set.range chowMultiplication)

private abbrev ChowCommutativeMatrices := Subring.center (↥ChowCentralizer)

private def chowMatrixGenerator (i : Fin 3) : ↥ChowCommutativeMatrices :=
  let x : ↥ChowCentralizer := ⟨chowMultiplication i, Subring.mem_centralizer_iff.mpr (by
    rintro _ ⟨j, rfl⟩
    exact chowMultiplication_comm j i)⟩
  ⟨x, Subring.mem_center_iff.mpr (fun g =>
    Subtype.ext ((Subring.mem_centralizer_iff.mp g.property _ ⟨i, rfl⟩).symm))⟩

set_option maxRecDepth 8192 in
private theorem chowMatrixGenerator_relations :
    FanChowRelations (chowMatrixGenerator 0) (chowMatrixGenerator 1) (chowMatrixGenerator 2) := by
  apply ReducedChowRelations.fan
  constructor <;> apply Subtype.ext <;> apply Subtype.ext <;> apply Matrix.ext
  all_goals
    first
    | decide
    | intro i j
      change (chowMultiplication 0 * chowMultiplication 0 * chowMultiplication 0) i j = (0 : ℤ)
      fin_cases i <;> fin_cases j <;> decide

private def chowMatrixInclusion : ↥ChowCommutativeMatrices →+* ChowMatrix :=
  ChowCentralizer.subtype.comp ChowCommutativeMatrices.subtype

/-- The regular representation on the ordered eight monomials. -/
noncomputable def chowMatrix : FanChowRing →+* ChowMatrix :=
  chowMatrixInclusion.comp (fanChowLift (chowMatrixGenerator 0) (chowMatrixGenerator 1)
    (chowMatrixGenerator 2) chowMatrixGenerator_relations)

@[simp] theorem chowMatrix_generator (i : Fin 3) :
    chowMatrix (chowGenerator i) = chowMultiplication i := by
  fin_cases i <;> simp [chowMatrix, chowMatrixInclusion, chowMatrixGenerator]

set_option maxRecDepth 8192 in
theorem chowMatrix_basis_firstColumn (i j : Fin 8) :
    chowMatrix (chowBasisElement j) i 0 = coordinateVector j 1 i := by
  fin_cases j <;> simp [chowBasisElement, chowMonomial] <;> fin_cases i <;> decide

theorem chowMatrix_combination_firstColumn (c : Fin 8 → ℤ) (i : Fin 8) :
    chowMatrix (chowCombination c) i 0 = c i := by
  classical
  change chowMatrix (∑ j, c j • chowBasisElement j) i 0 = _
  simp only [map_sum, map_zsmul, Matrix.sum_apply, Matrix.smul_apply]
  simp [chowMatrix_basis_firstColumn, coordinateVector, mul_ite]

theorem chowCombination_injective : Function.Injective chowCombination := by
  intro c d h
  funext i
  have he := congrArg (fun z => chowMatrix z i 0) h
  simpa only [chowMatrix_combination_firstColumn] using he

/-- The additive normal form has the ordered basis `1, P, Q, H, P², PH, H², P²H`. -/
noncomputable def chowCoordinates : FanChowRing ≃+ (Fin 8 → ℤ) :=
  (AddEquiv.ofBijective chowCombination ⟨chowCombination_injective, chowCombination_surjective⟩).symm

@[simp] theorem chowCoordinates_combination (c : Fin 8 → ℤ) :
    chowCoordinates (chowCombination c) = c :=
  chowCoordinates.apply_symm_apply c

theorem chowCoordinates_basisElement (j : Fin 8) :
    chowCoordinates (chowBasisElement j) = coordinateVector j 1 := by
  have he := chowCombination_coordinateVector j 1
  rw [one_zsmul] at he
  rw [← he, chowCoordinates_combination]

/-- The degree reads off the coefficient of the maximal-cone normalization. -/
noncomputable def chowDegree : FanChowRing →+ ℤ where
  toFun x := chowCoordinates x 7
  map_zero' := by simp
  map_add' x y := by simp

@[simp] theorem chowDegree_top : chowDegree (chowBasisElement 7) = 1 := by
  simp [chowDegree, chowCoordinates_basisElement, coordinateVector]

theorem chowDegree_basisElement (j : Fin 8) :
    chowDegree (chowBasisElement j) = if j = 7 then 1 else 0 := by
  simp [chowDegree, chowCoordinates_basisElement, coordinateVector, eq_comm]

end Uniruledness.AppendixA
