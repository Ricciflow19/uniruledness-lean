import Uniruledness.AbelianCover.MorseIndexUnderCoordinateChange

/-! Reversing a Morse height interchanges its positive and negative directions. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ContDiff Manifold

noncomputable section

variable {ι M : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace M] [ChartedSpace (ι → ℝ) M]

/-- The coordinate Hessian changes sign under negation. -/
theorem morseHessianMatrix_neg (g : (ι → ℝ) → ℝ) (z : ι → ℝ) :
    morseHessianMatrix (-g) z = -morseHessianMatrix g z := by
  have h : fderiv ℝ (-g) = -(fderiv ℝ g) := funext fun x => fderiv_neg
  unfold morseHessianMatrix
  rw [h, fderiv_neg]
  rfl

/-- At a nondegenerate critical point, opposite heights have complementary indices. -/
theorem morseCriticalIndex_neg
    [IsManifold 𝓘(ℝ, ι → ℝ) ∞ M]
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) ∞ f) (p : M)
    (hp : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ℝ) f p = 0)
    (hDet : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := ι) f p) 0).det) :
    morseCriticalIndex (I := ι) (-f) p + morseCriticalIndex (I := ι) f p = Fintype.card ι ∧
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := ι) (-f) p) 0).det := by
  classical
  obtain ⟨hSymm, _, _, _, _, _, _⟩ :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p hf hp hDet
  let g := centeredMorseCoordinateFunction (I := ι) f p
  let A := morseHessianMatrix g 0
  let Q := morseTaylorMatrix g 0
  have he : centeredMorseCoordinateFunction (I := ι) (-f) p = -g := rfl
  have hQ : morseTaylorMatrix (centeredMorseCoordinateFunction (I := ι) (-f) p) 0 = -Q := by
    rw [he, morseTaylorMatrix_zero, morseHessianMatrix_neg, smul_neg, ← morseTaylorMatrix_zero]
  have hDetQ : IsUnit Q.det := by
    change IsUnit (morseTaylorMatrix g 0).det
    rw [morseTaylorMatrix_zero, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).pow _).mul hDet
  have hNegDet (B : Matrix ι ι ℝ) (hB : IsUnit B.det) : IsUnit (-B).det := by
    rw [← neg_one_smul ℝ B, Matrix.det_smul]
    exact ((isUnit_one.neg : IsUnit (-1 : ℝ)).pow _).mul hB
  have hQSymm : Q.IsSymm := hSymm
  have hNegSymm : (-Q).IsSymm := by
    rw [← neg_one_smul ℝ Q]
    exact hQSymm.smul _
  obtain ⟨L, hL⟩ := exists_morseSpectralCoordinates_with_signature Q hQSymm hDetQ
  let neg := morseNegativeEigenvalue Q hQSymm
  let w (i : ι) : ℝ := if neg i then 1 else -1
  have hWeight (z : ι → ℝ) : z ⬝ᵥ ((-Q) *ᵥ z) = ∑ i, w i * (L z i)^2 := by
    rw [neg_mulVec, dotProduct_neg, hL, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : neg i <;> simp [w, hi, neg]
  have hCount := morse_negative_eigenvalue_card_of_diagonal_coordinates (-Q) hNegSymm
    (hNegDet Q hDetQ) w L.toLinearEquiv hWeight
  have hW : {i | w i < 0} = {i | ¬ neg i} := by
    ext i
    change w i < 0 ↔ ¬ neg i
    by_cases hi : neg i <;> simp [w, hi]
  have hNegIndex : morseCriticalIndex (I := ι) (-f) p = Fintype.card {i : ι // ¬ neg i} := by
    unfold morseCriticalIndex
    rw [hQ, dite_eq_left hNegSymm, hCount, hW]
    exact Nat.card_eq_fintype_card
  have hPosIndex : morseCriticalIndex (I := ι) f p = Fintype.card {i : ι // neg i} := by
    unfold morseCriticalIndex
    rw [dite_eq_left hSymm, Nat.card_eq_fintype_card]
  refine ⟨?_, ?_⟩
  · rw [hNegIndex, hPosIndex, add_comm, ← Fintype.card_sum,
      Fintype.card_congr (Equiv.sumCompl neg)]
  · rw [he, morseHessianMatrix_neg]
    exact hNegDet A hDet

end

end Uniruledness.AbelianCover
