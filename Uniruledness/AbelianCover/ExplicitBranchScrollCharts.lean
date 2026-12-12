import Mathlib.Tactic.FieldSimp
import Uniruledness.AbelianCover.ExplicitBranchChartValues
import Uniruledness.AbelianCover.BranchScrollFiberModel

/-!
# The branch sections in homogeneous fibre coordinates

The first six maximal charts have direct forward or reverse parameter
coordinates. On the last two, the parameter is a ratio of the two chart
coordinates from rays 3 and 4. When both vanish, all sections equal one.
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

section Ring

variable {K : Type*} [CommRing K]

set_option maxHeartbeats 2000000 in
theorem hBranchChartValue_standardCharts (b : Fin 4) (p : Fin 3 → K) :
    hBranchChartValue 0 b p = branchScrollValue (branchScrollForward (p 1)) (p 2) 1 (p 0) b ∧
    hBranchChartValue 1 b p = branchScrollValue (branchScrollReverse (p 1)) (p 2) 1 (p 0) b ∧
    hBranchChartValue 2 b p = branchScrollValue (branchScrollForward (p 1)) (p 2) (p 0) 1 b ∧
    hBranchChartValue 3 b p = branchScrollValue (branchScrollReverse (p 1)) (p 2) (p 0) 1 b ∧
    hBranchChartValue 4 b p = branchScrollValue (branchScrollForward (p 2)) 1 (p 0)
      (p 0 * p 1) b ∧
    hBranchChartValue 5 b p = branchScrollValue (branchScrollReverse (p 2)) 1 (p 0)
      (p 0 * p 1) b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fin_cases b <;>
    norm_num [hBranchChartValue, hBranchCoefficient, hBranchExponentTable, Fin.sum_univ_succ,
      Fin.prod_univ_three, branchScrollValue, branchScrollForward, branchScrollReverse] <;> ring

end Ring

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 2000000 in
theorem hBranchChartValue_exceptional_forward (b : Fin 4) (p : Fin 3 → K) (h : p 2 ≠ 0) :
    hBranchChartValue 6 b p = branchScrollValue (branchScrollForward (p 1 / p 2)) 1
      (p 0 * p 2 ^ 2) (p 0 * p 2) b ∧
    hBranchChartValue 7 b p = branchScrollValue (branchScrollForward (p 1 / p 2)) 1
      (p 0 * p 2 ^ 2) (p 2) b := by
  constructor <;> fin_cases b <;>
    norm_num [hBranchChartValue, hBranchCoefficient, hBranchExponentTable, Fin.sum_univ_succ,
      Fin.prod_univ_three, branchScrollValue, branchScrollForward] <;> field_simp <;> ring

set_option maxHeartbeats 2000000 in
theorem hBranchChartValue_exceptional_reverse (b : Fin 4) (p : Fin 3 → K) (h : p 1 ≠ 0) :
    hBranchChartValue 6 b p = branchScrollValue (branchScrollReverse (p 2 / p 1)) 1
      (p 0 * p 1 ^ 2) (p 0 * p 1) b ∧
    hBranchChartValue 7 b p = branchScrollValue (branchScrollReverse (p 2 / p 1)) 1
      (p 0 * p 1 ^ 2) (p 1) b := by
  constructor <;> fin_cases b <;>
    norm_num [hBranchChartValue, hBranchCoefficient, hBranchExponentTable, Fin.sum_univ_succ,
      Fin.prod_univ_three, branchScrollValue, branchScrollReverse] <;> field_simp <;> ring

theorem hBranchChartValue_exceptional_zero (b : Fin 4) (p : Fin 3 → K)
    (h₁ : p 1 = 0) (h₂ : p 2 = 0) :
    hBranchChartValue 6 b p = 1 ∧ hBranchChartValue 7 b p = 1 := by
  fin_cases b <;>
    norm_num [hBranchChartValue, hBranchCoefficient, hBranchExponentTable,
      Fin.sum_univ_succ, Fin.prod_univ_three, h₁, h₂]

/-- No point of any of the eight maximal charts belongs to all four branches. -/
theorem hBranchChartValue_no_commonZero (i : MaximalChart) (p : Fin 3 → K) :
    ¬ ∀ b, hBranchChartValue i b p = 0 := by
  intro h
  have e (b : Fin 4) := hBranchChartValue_standardCharts b p
  fin_cases i
  · exact branchScrollForward_no_commonZero _ _ _ _ (Or.inr (Or.inl one_ne_zero))
      (fun b => (e b).1.symm.trans (h b))
  · exact branchScrollReverse_no_commonZero _ _ _ _ (Or.inr (Or.inl one_ne_zero))
      (fun b => (e b).2.1.symm.trans (h b))
  · exact branchScrollForward_no_commonZero _ _ _ _ (Or.inr (Or.inr one_ne_zero))
      (fun b => (e b).2.2.1.symm.trans (h b))
  · exact branchScrollReverse_no_commonZero _ _ _ _ (Or.inr (Or.inr one_ne_zero))
      (fun b => (e b).2.2.2.1.symm.trans (h b))
  · exact branchScrollForward_no_commonZero _ _ _ _ (Or.inl one_ne_zero)
      (fun b => (e b).2.2.2.2.1.symm.trans (h b))
  · exact branchScrollReverse_no_commonZero _ _ _ _ (Or.inl one_ne_zero)
      (fun b => (e b).2.2.2.2.2.symm.trans (h b))
  · by_cases h₂ : p 2 = 0
    · by_cases h₁ : p 1 = 0
      · exact one_ne_zero ((hBranchChartValue_exceptional_zero 0 p h₁ h₂).1.symm.trans (h 0))
      · exact branchScrollReverse_no_commonZero _ _ _ _ (Or.inl one_ne_zero)
          (fun b => (hBranchChartValue_exceptional_reverse b p h₁).1.symm.trans (h b))
    · exact branchScrollForward_no_commonZero _ _ _ _ (Or.inl one_ne_zero)
        (fun b => (hBranchChartValue_exceptional_forward b p h₂).1.symm.trans (h b))
  · by_cases h₂ : p 2 = 0
    · by_cases h₁ : p 1 = 0
      · exact one_ne_zero ((hBranchChartValue_exceptional_zero 0 p h₁ h₂).2.symm.trans (h 0))
      · exact branchScrollReverse_no_commonZero _ _ _ _ (Or.inl one_ne_zero)
          (fun b => (hBranchChartValue_exceptional_reverse b p h₁).2.symm.trans (h b))
    · exact branchScrollForward_no_commonZero _ _ _ _ (Or.inl one_ne_zero)
        (fun b => (hBranchChartValue_exceptional_forward b p h₂).2.symm.trans (h b))

/-- The four local sections generate the unit ideal in every maximal
chart ring. -/
theorem hBranchSection_span_eq_top (i : MaximalChart) :
    Ideal.span (Set.range (fun b => (hBranchSection K b).onChart i)) = ⊤ := by
  classical
  let A := ChartRing K (chartFacets i)
  let E := maximalChartRingEquiv K i
  let s (b : Fin 4) : A := (hBranchSection K b).onChart i
  let I : Ideal A := Ideal.span (Set.range s)
  by_contra hn
  change I ≠ ⊤ at hn
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hn
  let F := A ⧸ M
  let _ : M.IsMaximal := hM
  let _ : Field F := Ideal.Quotient.field M
  let g : MvPolynomial (Fin 3) K →+* F := (Ideal.Quotient.mk M).comp E.symm.toRingHom
  let k' : K →+* F := g.comp MvPolynomial.C
  let _ : CharZero F := ⟨fun a b h =>
    Nat.cast_injective (R := K) (k'.injective (by simpa only [map_natCast] using h))⟩
  apply hBranchChartValue_no_commonZero i (fun j => g (MvPolynomial.X j))
  intro b
  rw [← hBranchSection_map_chartValue g i b]
  change Ideal.Quotient.mk M (E.symm (E (s b))) = 0
  rw [AlgEquiv.symm_apply_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (Set.mem_range_self b)))

end Uniruledness.AbelianCover
