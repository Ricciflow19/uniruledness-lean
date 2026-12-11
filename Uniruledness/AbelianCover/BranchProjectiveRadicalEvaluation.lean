import Uniruledness.AbelianCover.BranchMixedChartRootCoordinates
import Uniruledness.AbelianCover.BranchAlgebraFiber

/-!
# Generic character values are independent of the projective denominator
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

private theorem branchResidue_castSucc_eq (c : CoverCharacter) (i : Fin 3) :
    branchResidue c i.castSucc = (c i).val := by
  unfold branchResidue branchValue
  rw [inertiaLabel_table]
  fin_cases i <;> simp [Fin.sum_univ_three, Fin.castSucc, Fin.castLE]

private theorem normalizedBranchMonomial (s : Fin 4 → R) (w : Fin 4 → F)
    (a : F) (hw : w 3 ≠ 0) (hs : ∀ i, algebraMap R F (s i) = a * w i ^ 3) (c : CoverCharacter) :
    branchEvaluationMonomial s (fun i => w i.castSucc / w 3) c =
      a ^ characterDegree c * ∏ i, w i ^ branchResidue c i := by
  have hn : (∑ i, branchResidue c i) = 3 * characterDegree c :=
    (Nat.mul_div_cancel' (branchResidue_sum_dvd c)).symm
  have hP : (∏ i : Fin 4, (w i / w 3) ^ branchResidue c i) =
      ∏ i : Fin 3, (w i.castSucc / w 3) ^ (c i).val := by
    rw [Fin.prod_univ_castSucc]
    simp only [branchResidue_castSucc_eq, show Fin.last 3 = (3 : Fin 4) from rfl,
      div_self hw, one_pow, mul_one]
  rw [branchEvaluationMonomial, hs, ← hP]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hn, mul_pow, pow_mul]
  have hUnit : ((w 3) ^ 3) ^ characterDegree c ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hw)
  rw [mul_assoc, ← mul_div_assoc, mul_comm (((w 3) ^ 3) ^ characterDegree c), mul_div_cancel_right₀ _ hUnit]

/-- Normalizing the same homogeneous quadruple in either denominator
and reindexing the character gives the identical rational monomial. -/
theorem branchEvaluationMonomial_relabel_projective (s : Fin 4 → R) (π : Equiv.Perm (Fin 4))
    (w : Fin 4 → F) (a : F) (hw : ∀ i, w i ≠ 0)
    (hs : ∀ i, algebraMap R F (s i) = a * w i ^ 3) (c : CoverCharacter) :
    branchEvaluationMonomial (s ∘ π) (fun i => w (π i.castSucc) / w (π 3)) (branchCharacterRelabel π c) =
      branchEvaluationMonomial s (fun i => w i.castSucc / w 3) c := by
  have hπ : ∀ i, algebraMap R F ((s ∘ π) i) = a * (w ∘ π) i ^ 3 :=
    fun i => hs (π i)
  change branchEvaluationMonomial (s ∘ π) (fun i => (w ∘ π) i.castSucc / (w ∘ π) 3)
    (branchCharacterRelabel π c) = _
  rw [normalizedBranchMonomial (s ∘ π) (w ∘ π) a (hw (π 3)) hπ,
    normalizedBranchMonomial s w a (hw 3) hs, characterDegree_relabel]
  congr 1
  exact Fintype.prod_equiv π _ _ (fun i => by simp only [Function.comp_apply, branchResidue, branchValue_relabel])

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a relabeled character basis section with homogeneous
radical ratios agrees with its value in the original labeling. -/
theorem evaluateBranchRadicals_relabel_projective_basis (s : Fin 4 → R) (π : Equiv.Perm (Fin 4))
    (w : Fin 4 → F) (a : F) (hw : ∀ i, w i ≠ 0)
    (hs : ∀ i, algebraMap R F (s i) = a * w i ^ 3)
    (h : ∀ i : Fin 3, (w i.castSucc / w 3) ^ 3 * algebraMap R F (s 3) = algebraMap R F (s i.castSucc))
    (hπ : ∀ i : Fin 3,
      (w (π i.castSucc) / w (π 3)) ^ 3 * algebraMap R F ((s ∘ π) 3) = algebraMap R F ((s ∘ π) i.castSucc))
    (c : CoverCharacter) (r : R) :
    evaluateBranchRadicals (s ∘ π) (fun i => w (π i.castSucc) / w (π 3)) hπ
        (branchAlgebraRelabelEquiv s π (branchBasis s c r)) =
      evaluateBranchRadicals s (fun i => w i.castSucc / w 3) h (branchBasis s c r) := by
  rw [branchAlgebraRelabelEquiv_basis]
  change evaluateBranchRadicals (s ∘ π) _ hπ (Finsupp.single (branchCharacterRelabel π c) r) =
    evaluateBranchRadicals s _ h (Finsupp.single c r)
  rw [evaluateBranchRadicals_single, evaluateBranchRadicals_single,
    branchEvaluationMonomial_relabel_projective s π w a hw hs]

end

end Uniruledness.AbelianCover
