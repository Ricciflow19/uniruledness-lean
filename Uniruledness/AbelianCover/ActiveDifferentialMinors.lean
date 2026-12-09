import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Check independence of at most three differential rows
-/

namespace Uniruledness.AbelianCover

open Matrix

variable {K : Type*} [Field K]

theorem activeDifferentials_linearIndependent (B : Finset (Fin 4)) (v : Fin 4 → Fin 3 → K)
    (hCard : B.card ≤ 3)
    (hOne : ∀ i ∈ B, v i ≠ 0)
    (hTwo : ∀ i ∈ B, ∀ j ∈ B, i < j →
      ∃ a b, v i a * v j b - v i b * v j a ≠ 0)
    (hThree : ∀ i ∈ B, ∀ j ∈ B, ∀ l ∈ B, i < j → j < l →
      (fun a b => v (![i, j, l] a) b : Matrix (Fin 3) (Fin 3) K).det ≠ 0) :
    LinearIndependent K (fun i : (B : Set (Fin 4)) => v i.val) := by
  have hc : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
  rcases hc with hc | hc | hc | hc
  · let e := Finset.orderIsoOfFin B hc
    apply (linearIndependent_equiv e.toEquiv).mp
    exact linearIndependent_empty_type
  · let e := Finset.orderIsoOfFin B hc
    apply (linearIndependent_equiv e.toEquiv).mp
    apply linearIndependent_unique_iff.mpr
    exact hOne (e 0).val (e 0).property
  · let e := Finset.orderIsoOfFin B hc
    apply (linearIndependent_equiv e.toEquiv).mp
    obtain ⟨a, b, hMinor⟩ := hTwo (e 0).val (e 0).property (e 1).val (e 1).property
      (e.strictMono (by decide : (0 : Fin 2) < 1))
    let P : (Fin 3 → K) →ₗ[K] (Fin 2 → K) := LinearMap.pi (fun j => LinearMap.proj (![a, b] j))
    let M : Matrix (Fin 2) (Fin 2) K := fun i j => v (e i).val (![a, b] j)
    have hDet : M.det ≠ 0 := by simpa [M, Matrix.det_fin_two] using hMinor
    exact LinearIndependent.of_comp P (Matrix.linearIndependent_rows_of_det_ne_zero hDet)
  · let e := Finset.orderIsoOfFin B hc
    apply (linearIndependent_equiv e.toEquiv).mp
    let M : Matrix (Fin 3) (Fin 3) K := fun i j => v (e i).val j
    have hMatrix : M = fun i j => v (![(e 0).val, (e 1).val, (e 2).val] i) j := by
      ext i j
      fin_cases i <;> rfl
    have hDet : M.det ≠ 0 := by
      rw [hMatrix]
      exact hThree (e 0).val (e 0).property (e 1).val (e 1).property (e 2).val (e 2).property
        (e.strictMono (by decide : (0 : Fin 3) < 1)) (e.strictMono (by decide : (1 : Fin 3) < 2))
    exact Matrix.linearIndependent_rows_of_det_ne_zero hDet

/-- An invertible change of tangent coordinates preserves independence. -/
theorem activeDifferentials_vecMul {ι : Type*} (v : ι → Fin 3 → K)
    (T : Matrix (Fin 3) (Fin 3) K) (hT : T.det ≠ 0) (hv : LinearIndependent K v) :
    LinearIndependent K (fun i => v i ᵥ* T) := by
  have hUnit : IsUnit T.det := isUnit_iff_ne_zero.mpr hT
  have hInjective : Function.Injective T.vecMulLinear := by
    intro x y h
    have h' := congrArg (fun z : Fin 3 → K => z ᵥ* T⁻¹) h
    simpa only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hUnit,
      Matrix.vecMul_one] using h'
  exact hv.map' T.vecMulLinear (LinearMap.ker_eq_bot_of_injective hInjective)

end Uniruledness.AbelianCover
