import Uniruledness.AbelianCover.ExplicitBranchScrollCharts
import Uniruledness.AbelianCover.ExplicitBranchCoordinateChanges
import Uniruledness.AbelianCover.BranchScrollPairs

/-!
# Transversality of the four explicit branch sections on the toric atlas
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA Matrix

variable {K : Type*} [Field K] [CharZero K]

private theorem branchGradient_of_fibre {B : Finset (Fin 4)} {u v : Fin 4 → Fin 3 → K}
    {T : Matrix (Fin 3) (Fin 3) K} (hEq : ∀ b ∈ B, u b = v b ᵥ* T) (hT : T.det ≠ 0)
    (hInd : LinearIndependent K (fun b : (B : Set (Fin 4)) => v b.val)) :
    LinearIndependent K (fun b : (B : Set (Fin 4)) => u b.val) := by
  have h : (fun b : (B : Set (Fin 4)) => u b.val) =
      fun b : (B : Set (Fin 4)) => v b.val ᵥ* T := funext (fun b => hEq b.val b.property)
  rw [h]
  exact activeDifferentials_vecMul _ T hT hInd

set_option maxHeartbeats 3500000 in
/-- Any collection of the branches vanishing at a field-valued point has
independent differential rows in the original toric coordinates. -/
theorem hBranchChartGradient_linearIndependent (i : MaximalChart) (p : Fin 3 → K)
    (B : Finset (Fin 4)) (hZero : ∀ b ∈ B, hBranchChartValue i b p = 0) :
    LinearIndependent K (fun b : (B : Set (Fin 4)) => hBranchChartGradient i b.val p) := by
  classical
  have hNe : B ≠ Finset.univ := by
    intro h
    exact hBranchChartValue_no_commonZero i p (fun b => hZero b (by rw [h]; exact Finset.mem_univ b))
  have hlt : B.card < 4 := by
    simpa using Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B, hNe⟩)
  have hCard : B.card ≤ 3 := by omega
  by_cases hEmpty : B = ∅
  · subst B
    let _ : IsEmpty (↥((∅ : Finset (Fin 4)) : Set (Fin 4))) :=
      ⟨fun i => by simpa using i.property⟩
    exact linearIndependent_empty_type
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have e (b : Fin 4) := hBranchChartValue_standardCharts b p
  have d (b : Fin 4) := hBranchChartGradient_standardCharts b p
  obtain ⟨hT₂, hT₃, hT₁⟩ := branchChartChange_standard_det p
  fin_cases i
  · apply branchGradient_of_fibre (fun b _ => (d b).1) (by rw [hT₂]; exact neg_ne_zero.mpr one_ne_zero)
    exact branchScrollActive_second (p 2) (p 0) hCard
      (fun b hb => (e b).1.symm.trans (hZero b hb))
      (branchScrollForward_injective _) (branchScrollForward_ordinaryTriple _)
  · apply branchGradient_of_fibre (fun b _ => (d b).2.1) (by rw [hT₂]; exact neg_ne_zero.mpr one_ne_zero)
    exact branchScrollActive_second (p 2) (p 0) hCard
      (fun b hb => (e b).2.1.symm.trans (hZero b hb))
      (branchScrollReverse_injective _) (branchScrollReverse_ordinaryTriple _)
  · apply branchGradient_of_fibre (fun b _ => (d b).2.2.1) (by rw [hT₃]; exact one_ne_zero)
    exact branchScrollActive_third (p 2) (p 0) hCard
      (fun b hb => (e b).2.2.1.symm.trans (hZero b hb))
      (branchScrollForward_injective _) (branchScrollForward_ordinaryTriple _)
  · apply branchGradient_of_fibre (fun b _ => (d b).2.2.2.1) (by rw [hT₃]; exact one_ne_zero)
    exact branchScrollActive_third (p 2) (p 0) hCard
      (fun b hb => (e b).2.2.2.1.symm.trans (hZero b hb))
      (branchScrollReverse_injective _) (branchScrollReverse_ordinaryTriple _)
  · have h (b) (hb : b ∈ B) := (e b).2.2.2.2.1.symm.trans (hZero b hb)
    have hx : p 0 ≠ 0 := fun hz =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa [branchScrollValue, hz] using h b₀ hb₀)
    apply branchGradient_of_fibre (fun b _ => (d b).2.2.2.2.1) (by rwa [hT₁])
    exact branchScrollActive_first (p 0) (p 0 * p 1) hCard h
      (branchScrollForward_injective _) (branchScrollForward_ordinaryTriple _)
  · have h (b) (hb : b ∈ B) := (e b).2.2.2.2.2.symm.trans (hZero b hb)
    have hx : p 0 ≠ 0 := fun hz =>
      (one_ne_zero : (1 : K) ≠ 0) (by simpa [branchScrollValue, hz] using h b₀ hb₀)
    apply branchGradient_of_fibre (fun b _ => (d b).2.2.2.2.2) (by rwa [hT₁])
    exact branchScrollActive_first (p 0) (p 0 * p 1) hCard h
      (branchScrollReverse_injective _) (branchScrollReverse_ordinaryTriple _)
  · by_cases h₂ : p 2 = 0
    · by_cases h₁ : p 1 = 0
      · exact (one_ne_zero ((hBranchChartValue_exceptional_zero b₀ p h₁ h₂).1.symm.trans
          (hZero b₀ hb₀))).elim
      · have h (b) (hb : b ∈ B) :=
          (hBranchChartValue_exceptional_reverse b p h₁).1.symm.trans (hZero b hb)
        have hx : p 0 ≠ 0 := fun hz =>
          (one_ne_zero : (1 : K) ≠ 0) (by simpa [branchScrollValue, hz] using h b₀ hb₀)
        apply branchGradient_of_fibre (fun b _ => (hBranchChartGradient_exceptional_reverse b p h₁).1)
          (by simpa [branchChartChangeReverse_det p true h₁] using neg_ne_zero.mpr (mul_ne_zero hx h₁))
        exact branchScrollActive_first (p 0 * p 1 ^ 2) (p 0 * p 1) hCard h
          (branchScrollReverse_injective _) (branchScrollReverse_ordinaryTriple _)
    · have h (b) (hb : b ∈ B) :=
        (hBranchChartValue_exceptional_forward b p h₂).1.symm.trans (hZero b hb)
      have hx : p 0 ≠ 0 := fun hz =>
        (one_ne_zero : (1 : K) ≠ 0) (by simpa [branchScrollValue, hz] using h b₀ hb₀)
      apply branchGradient_of_fibre (fun b _ => (hBranchChartGradient_exceptional_forward b p h₂).1)
        (by simpa [branchChartChangeForward_det p true h₂] using mul_ne_zero hx h₂)
      exact branchScrollActive_first (p 0 * p 2 ^ 2) (p 0 * p 2) hCard h
        (branchScrollForward_injective _) (branchScrollForward_ordinaryTriple _)
  · by_cases h₂ : p 2 = 0
    · by_cases h₁ : p 1 = 0
      · exact (one_ne_zero ((hBranchChartValue_exceptional_zero b₀ p h₁ h₂).2.symm.trans
          (hZero b₀ hb₀))).elim
      · apply branchGradient_of_fibre (fun b _ => (hBranchChartGradient_exceptional_reverse b p h₁).2)
          (by simpa [branchChartChangeReverse_det p false h₁] using h₁)
        exact branchScrollActive_first (p 0 * p 1 ^ 2) (p 1) hCard
          (fun b hb => (hBranchChartValue_exceptional_reverse b p h₁).2.symm.trans (hZero b hb))
          (branchScrollReverse_injective _) (branchScrollReverse_ordinaryTriple _)
    · apply branchGradient_of_fibre (fun b _ => (hBranchChartGradient_exceptional_forward b p h₂).2)
        (by simpa [branchChartChangeForward_det p false h₂] using neg_ne_zero.mpr h₂)
      exact branchScrollActive_first (p 0 * p 2 ^ 2) (p 2) hCard
        (fun b hb => (hBranchChartValue_exceptional_forward b p h₂).2.symm.trans (hZero b hb))
        (branchScrollForward_injective _) (branchScrollForward_ordinaryTriple _)

omit [CharZero K] in
/-- The Kähler differentials of the active sections are independent at any
field-valued point of any maximal chart. -/
theorem hBranchSection_point_differentials_independent {L : Type*} [Field L] [CharZero L]
    (f : MvPolynomial (Fin 3) K →+* L) (i : MaximalChart) (B : Finset (Fin 4))
    (hZero : ∀ b ∈ B, f (maximalChartRingEquiv K i ((hBranchSection K b).onChart i)) = 0) :
    LinearIndependent L (fun b : (B : Set (Fin 4)) => fun j : Fin 3 =>
      f ((KaehlerDifferential.mvPolynomialBasis K (Fin 3)).repr
        (KaehlerDifferential.D K (MvPolynomial (Fin 3) K)
          (maximalChartRingEquiv K i ((hBranchSection K b.val).onChart i))) j)) := by
  simp only [hBranchSection_map_chartValue] at hZero
  simp only [hBranchSection_map_differential]
  exact hBranchChartGradient_linearIndependent i (fun j => f (MvPolynomial.X j)) B hZero

end Uniruledness.AbelianCover
