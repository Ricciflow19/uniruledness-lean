import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Noetherian.Orzech
import Uniruledness.AbelianCover.BranchCubicQuotient

/-!
# The cover where each cubic splits into three separated roots
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- If all three cubics split with pairwise unit differences between the roots,
the character algebra is the product of one copy of the base for each triple of roots. -/
noncomputable def splitBranchAlgebraEquiv (s : Fin 4 → R) (u : Rˣ) (hu : s 3 = (u : R))
    (root : Fin 3 → ZMod 3 → R)
    (hRoot : ∀ i j, root i j ^ 3 * s 3 = s i.castSucc)
    (hUnit : ∀ i j j', j ≠ j' → IsUnit (root i j - root i j')) :
    BranchAlgebra s ≃ₐ[R] (CoverCharacter → R) := by
  classical
  have hEquation (b : CoverCharacter) (i : Fin 3) :
      root i (b i) ^ 3 * algebraMap R R (s 3) = algebraMap R R (s i.castSucc) := by
    simpa using hRoot i (b i)
  let eval (b : CoverCharacter) := evaluateBranchRadicals s (fun i => root i (b i)) (hEquation b)
  let e : BranchAlgebra s →ₐ[R] (CoverCharacter → R) := AlgHom.pi eval
  let inverseDiff (i : Fin 3) (p q : ZMod 3) : R :=
    if h : p = q then 0 else ↑((hUnit i p q h).unit⁻¹)
  have hInverse (i : Fin 3) (p q : ZMod 3) (hne : p ≠ q) :
      inverseDiff i p q * (root i p - root i q) = 1 := by
    dsimp only [inverseDiff]
    rw [dif_neg hne]
    let v : Rˣ := (hUnit i p q hne).unit
    change (↑(v⁻¹) : R) * (root i p - root i q) = 1
    calc
      _ = (↑(v⁻¹) : R) * ↑v := congrArg (fun x : R => (↑(v⁻¹) : R) * x) (hUnit i p q hne).unit_spec.symm
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let factor (a : CoverCharacter) (i : Fin 3) (j : ZMod 3) : BranchAlgebra s :=
    algebraMap R (BranchAlgebra s) (inverseDiff i (a i) j) *
      (branchRadical s u i - algebraMap R (BranchAlgebra s) (root i j))
  let selector (a : CoverCharacter) : BranchAlgebra s :=
    ∏ i : Fin 3, ∏ j ∈ Finset.univ.erase (a i), factor a i j
  have hFactor (a b : CoverCharacter) (i : Fin 3) (j : ZMod 3) :
      eval b (factor a i j) = inverseDiff i (a i) j * (root i (b i) - root i j) := by
    dsimp only [factor]
    rw [map_mul, map_sub, (eval b).commutes, (eval b).commutes]
    change inverseDiff i (a i) j *
        (evaluateBranchRadicals s (fun i => root i (b i)) (hEquation b) (branchRadical s u i) - root i j) = _
    rw [evaluateBranchRadicals_radical s u hu]
  have hSelector (a b : CoverCharacter) : e (selector a) b = if b = a then 1 else 0 := by
    change eval b (∏ i : Fin 3, ∏ j ∈ Finset.univ.erase (a i), factor a i j) = _
    rw [map_prod]
    by_cases h : b = a
    · subst b
      rw [ite_eq_left rfl]
      apply Finset.prod_eq_one
      intro i _
      rw [map_prod]
      exact Finset.prod_eq_one fun j hj => (hFactor a a i j).trans
        (hInverse i (a i) j (Finset.ne_of_mem_erase hj).symm)
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, b i ≠ a i := by
        by_contra! hc
        exact h (funext hc)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) ?_
      rw [hFactor, sub_self, mul_zero]
  have hSurj : Function.Surjective e := by
    intro v
    use ∑ a : CoverCharacter, algebraMap R (BranchAlgebra s) (v a) * selector a
    funext b
    change eval b _ = v b
    simp only [map_sum, map_mul, (eval b).commutes]
    rw [Finset.sum_eq_single b]
    · change v b * e (selector b) b = v b
      rw [hSelector, ite_eq_left rfl, mul_one]
    · intro a _ ha
      change v a * e (selector a) b = 0
      rw [hSelector, ite_eq_right ha.symm, mul_zero]
    · simp
  let coords : BranchAlgebra s ≃ₗ[R] (CoverCharacter → R) :=
    (branchAlgebraCoordinates s).trans (Finsupp.linearEquivFunOnFinite R R CoverCharacter)
  have hInj : Function.Injective e.toLinearMap :=
    IsNoetherian.injective_of_surjective_of_injective coords.toLinearMap e.toLinearMap
      coords.injective hSurj
  exact AlgEquiv.ofBijective e ⟨hInj, hSurj⟩

end Uniruledness.AbelianCover
