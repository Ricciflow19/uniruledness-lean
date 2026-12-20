import Uniruledness.AbelianCover.SmoothSpecialLinearPath
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A positive-determinant linear transition can be
realized by a smooth stationary change of frame. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def diagonalScaleAt (i : ι) (r : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun j => if j = i then r else 1)

private theorem diagonalScaleAt_det (i : ι) (r : ℝ) :
    (diagonalScaleAt i r).det = r := by
  rw [diagonalScaleAt, Matrix.det_diagonal, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [Fintype ι] in
private theorem diagonalScaleAt_one (i : ι) : diagonalScaleAt i 1 = 1 := by
  simp only [diagonalScaleAt, ite_self, Matrix.diagonal_one]

private theorem diagonalScaleAt_mul (i : ι) (r s : ℝ) :
    diagonalScaleAt i r * diagonalScaleAt i s = diagonalScaleAt i (r * s) := by
  simp only [diagonalScaleAt, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

private theorem contDiff_diagonalScaleAt (i : ι) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t => diagonalScaleAt i (g t)) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro k
  by_cases h : j = k
  · subst k
    by_cases hi : j = i
    · simpa [diagonalScaleAt, hi] using hg
    · simp [diagonalScaleAt, hi, contDiff_const]
  · simp [diagonalScaleAt, h, contDiff_const]

/-- A real matrix of size at least two and positive
determinant can be joined to the identity by a smooth path
through positive-determinant matrices, constant before
zero and after one. -/
theorem exists_smooth_positive_determinant_path [Nontrivial ι]
    (A : Matrix ι ι ℝ) (hA : 0 < A.det) :
    ∃ P : ℝ → Matrix ι ι ℝ, ContDiff ℝ ∞ P ∧
      (∀ t, 0 < (P t).det) ∧ (∀ t ≤ 0, P t = 1) ∧ ∀ t ≥ 1, P t = A := by
  let i : ι := Classical.choice (inferInstance : Nonempty ι)
  let B := diagonalScaleAt i A.det⁻¹ * A
  have hB : B.det = 1 := by
    simp [B, Matrix.det_mul, diagonalScaleAt_det, inv_mul_cancel₀ hA.ne']
  obtain ⟨Q, hQ, hQdet, hQ₀, hQ₁⟩ := hasSmoothSpecialLinearPath_of_det_eq_one B hB
  let s (t : ℝ) := Real.exp (Real.smoothTransition t * Real.log A.det)
  have hs : ContDiff ℝ ∞ s :=
    Real.contDiff_exp.comp (Real.smoothTransition.contDiff.mul contDiff_const)
  let P (t : ℝ) := diagonalScaleAt i (s t) * Q t
  refine ⟨P, contDiff_morse_matrix_product (contDiff_diagonalScaleAt i hs) hQ, ?_, ?_, ?_⟩
  · intro t
    simpa [P, Matrix.det_mul, diagonalScaleAt_det, hQdet t, s] using
      Real.exp_pos (Real.smoothTransition t * Real.log A.det)
  · intro t ht
    simp [P, s, hQ₀ t ht, diagonalScaleAt_one, Real.smoothTransition.zero_of_nonpos ht]
  · intro t ht
    have hs₁ : s t = A.det := by
      simp [s, Real.smoothTransition.one_of_one_le ht, Real.exp_log hA]
    rw [show P t = diagonalScaleAt i (s t) * Q t from rfl, hQ₁ t ht, hs₁]
    simp [B, ← Matrix.mul_assoc, diagonalScaleAt_mul, mul_inv_cancel₀ hA.ne', diagonalScaleAt_one]

/-- The positive-determinant path also exists in dimensions zero and one. -/
theorem exists_smooth_positive_determinant_path_any_dimension
    (A : Matrix ι ι ℝ) (hA : 0 < A.det) :
    ∃ P : ℝ → Matrix ι ι ℝ, ContDiff ℝ ∞ P ∧
      (∀ t, 0 < (P t).det) ∧ (∀ t ≤ 0, P t = 1) ∧ ∀ t ≥ 1, P t = A := by
  by_cases h : Nontrivial ι
  · let := h
    exact exists_smooth_positive_determinant_path A hA
  let := not_nontrivial_iff_subsingleton.mp h
  let σ := Real.smoothTransition
  let P (t : ℝ) := (1 - σ t) • (1 : Matrix ι ι ℝ) + σ t • A
  have hP : ContDiff ℝ ∞ P := ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
    (Real.smoothTransition.contDiff.smul contDiff_const)
  refine ⟨P, hP, ?_, ?_, ?_⟩
  · intro t
    cases isEmpty_or_nonempty ι with
    | inl hEmpty =>
      let := hEmpty
      simp
    | inr hNonempty =>
      let i := Classical.choice hNonempty
      rw [Matrix.det_eq_elem_of_subsingleton _ i]
      have hA' : 0 < A i i := Matrix.det_eq_elem_of_subsingleton A i ▸ hA
      have hLower : min 1 (A i i) ≤ (1 - σ t) * 1 + σ t * A i i := by
        have hσ₀ := Real.smoothTransition.nonneg t
        have hσ₁ := Real.smoothTransition.le_one t
        linarith [mul_le_mul_of_nonneg_left (min_le_left 1 (A i i)) (sub_nonneg.mpr hσ₁),
          mul_le_mul_of_nonneg_left (min_le_right 1 (A i i)) hσ₀]
      have hPos := (lt_min zero_lt_one hA').trans_le hLower
      simpa [P, Matrix.add_apply, Matrix.smul_apply] using hPos
  · intro t ht
    simp [P, σ, Real.smoothTransition.zero_of_nonpos ht]
  · intro t ht
    simp [P, σ, Real.smoothTransition.one_of_one_le ht]


end

end Uniruledness.AbelianCover
