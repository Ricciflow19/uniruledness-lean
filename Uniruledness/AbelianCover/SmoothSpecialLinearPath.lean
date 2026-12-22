import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth paths from the identity to real determinant-one
matrices are stationary at both ends. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ContDiff MatrixGroups Matrix.Norms.Elementwise

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 3700000 in
private theorem diag2n_factor_into_transvections {i j : ι} (hij : i ≠ j) {a : ℝ} (ha : a ≠ 0) :
    SpecialLinearGroup.diag2n hij a ha =
      SpecialLinearGroup.transvection hij (a - 1) *
        SpecialLinearGroup.transvection hij.symm 1 *
        SpecialLinearGroup.transvection hij (a⁻¹ - 1) *
        SpecialLinearGroup.transvection hij.symm (-a) := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.diag2n_coe, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.transvection_coe, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    add_zero]
  ext k l
  by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;> by_cases hlj : l = j <;>
    simp_all [Matrix.diagonal_apply, Matrix.single_apply, Matrix.one_apply, Matrix.add_apply, eq_comm] <;>
    field_simp <;> ring

/-- A smooth stationary matrix path from the identity with
unit determinant at every parameter. -/
def HasSmoothSpecialLinearPath (A : Matrix ι ι ℝ) : Prop :=
  ∃ P : ℝ → Matrix ι ι ℝ, ContDiff ℝ ∞ P ∧
    (∀ t, (P t).det = 1) ∧ (∀ t ≤ 0, P t = 1) ∧ ∀ t ≥ 1, P t = A

omit [DecidableEq ι] in
theorem contDiff_morse_matrix_product {A B : ℝ → Matrix ι ι ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun t => A t * B t) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (s := Finset.univ) fun k _ =>
    ((contDiff_pi.mp ((contDiff_pi.mp hA) i)) k).mul ((contDiff_pi.mp ((contDiff_pi.mp hB) k)) j)

private theorem HasSmoothSpecialLinearPath.mul {A B : Matrix ι ι ℝ}
    (hA : HasSmoothSpecialLinearPath A) (hB : HasSmoothSpecialLinearPath B) :
    HasSmoothSpecialLinearPath (A * B) := by
  obtain ⟨P, hP, hPdet, hP₀, hP₁⟩ := hA
  obtain ⟨Q, hQ, hQdet, hQ₀, hQ₁⟩ := hB
  refine ⟨fun t => P t * Q t, contDiff_morse_matrix_product hP hQ, ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.det_mul, hPdet t, hQdet t, one_mul]
  · intro t ht
    simp [hP₀ t ht, hQ₀ t ht]
  · intro t ht
    change P t * Q t = A * B
    rw [hP₁ t ht, hQ₁ t ht]

private theorem hasSmoothSpecialLinearPath_transvection {i j : ι} (hij : i ≠ j) (a : ℝ) :
    HasSmoothSpecialLinearPath (transvection i j a) := by
  let P (t : ℝ) := transvection i j (Real.smoothTransition t * a)
  refine ⟨P, ?_, fun t => det_transvection_of_ne i j hij _, ?_, ?_⟩
  · have hCoeff : ContDiff ℝ ∞ (fun t => Real.smoothTransition t * a) :=
      Real.smoothTransition.contDiff.mul contDiff_const
    apply contDiff_pi.mpr
    intro k
    apply contDiff_pi.mpr
    intro l
    by_cases hk : i = k <;> by_cases hl : j = l <;>
      simp [P, transvection, Matrix.single_apply, hk, hl, contDiff_const]
    exact contDiff_const.add hCoeff
  · intro t ht
    simp [P, Real.smoothTransition.zero_of_nonpos ht]
  · intro t ht
    simp [P, Real.smoothTransition.one_of_one_le ht]

/-- Every real determinant-one matrix of size at least two
can be joined to the identity through a smooth stationary
path of determinant-one matrices. -/
theorem hasSmoothSpecialLinearPath_of_det_eq_one [Nontrivial ι]
    (A : Matrix ι ι ℝ) (hA : A.det = 1) :
    HasSmoothSpecialLinearPath A := by
  let P (B : Matrix.SpecialLinearGroup ι ℝ) := HasSmoothSpecialLinearPath (B : Matrix ι ι ℝ)
  have hTrans : ∀ (i j : ι) (h : i ≠ j) c, P (SpecialLinearGroup.transvection h c) :=
    fun _ _ h c => hasSmoothSpecialLinearPath_transvection h c
  have hMul : ∀ A B, P A → P B → P (A * B) := fun _ _ h₁ h₂ => h₁.mul h₂
  apply SpecialLinearGroup.diagonal_transvection_induction' P ⟨A, hA⟩ ?_ hTrans hMul
  intro i j hij a ha
  rw [diag2n_factor_into_transvections hij ha]
  exact hMul _ _ (hMul _ _ (hMul _ _ (hTrans _ _ hij _) (hTrans _ _ hij.symm _))
    (hTrans _ _ hij _)) (hTrans _ _ hij.symm _)

end

end Uniruledness.AbelianCover
