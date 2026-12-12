import Uniruledness.AbelianCover.ClosedCoordinateTwoFormPowers

/-!
# A two-form wedge on three ordered complex planes
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 3300000 in
/-- A sum of three coordinate area forms pairs a four-form with each
of the three oriented complementary four-frames. -/
theorem coordinateWedgeTwo_apply_three_planes
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (β : E [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 6 → E)
    (hω : ∀ (i j : Fin 5), i ≤ j →
      ω ![v i.castSucc, v j.succ] = if i = j ∧ (i = 0 ∨ i = 2 ∨ i = 4) then 1 else 0) :
    coordinateWedgeTwo ω β v =
      β ![v 2, v 3, v 4, v 5] + β ![v 0, v 1, v 4, v 5] + β ![v 0, v 1, v 2, v 3] := by
  let tail (i j : Fin 5) := j.removeNth (i.castSucc.removeNth v)
  let term (i j : Fin 5) : ℝ := (-1 : ℤ) ^ (i.val + j.val) •
    (ω ![v i.castSucc, v j.succ] * β (tail i j) -
      ω ![v j.succ, v i.castSucc] * β (tail i j))
  have hTerm (i j : Fin 5) (hij : i ≤ j) : term i j =
      if i = j ∧ (i = 0 ∨ i = 2 ∨ i = 4) then 2 * β (tail i j) else 0 := by
    unfold term
    rw [coordinateTwoForm_apply_flip ω (v i.castSucc) (v j.succ), hω i j hij]
    split_ifs with h
    · obtain ⟨rfl, hi⟩ := h
      rcases hi with rfl | rfl | rfl <;> norm_num <;> ring
    · simp
  have hSum (i : Fin 5) : (∑ j ∈ Finset.Ici i, term i j) =
      if i = 0 ∨ i = 2 ∨ i = 4 then 2 * β (tail i i) else 0 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_Ici.mpr le_rfl)]
    · simp only [hTerm i i le_rfl, true_and]
    · intro j hj hji
      rw [hTerm i j (Finset.mem_Ici.mp hj), ite_eq_right fun h => hji h.1.symm]
  rw [coordinateWedgeTwo_apply_eq_sum]
  change (2 : ℝ)⁻¹ * (∑ i : Fin 5, ∑ j ∈ Finset.Ici i, term i j) = _
  simp only [hSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
  have h0 : tail 0 0 = ![v 2, v 3, v 4, v 5] := by funext j; fin_cases j <;> rfl
  have h2 : tail 2 2 = ![v 0, v 1, v 4, v 5] := by funext j; fin_cases j <;> rfl
  have h4 : tail 4 4 = ![v 0, v 1, v 2, v 3] := by funext j; fin_cases j <;> rfl
  change (2 : ℝ)⁻¹ * ((if (0 : Fin 5) = 0 ∨ (0 : Fin 5) = 2 ∨ (0 : Fin 5) = 4 then 2 * β (tail 0 0) else 0) +
      ((if (1 : Fin 5) = 0 ∨ (1 : Fin 5) = 2 ∨ (1 : Fin 5) = 4 then 2 * β (tail 1 1) else 0) +
      ((if (2 : Fin 5) = 0 ∨ (2 : Fin 5) = 2 ∨ (2 : Fin 5) = 4 then 2 * β (tail 2 2) else 0) +
      ((if (3 : Fin 5) = 0 ∨ (3 : Fin 5) = 2 ∨ (3 : Fin 5) = 4 then 2 * β (tail 3 3) else 0) +
      ((if (4 : Fin 5) = 0 ∨ (4 : Fin 5) = 2 ∨ (4 : Fin 5) = 4 then 2 * β (tail 4 4) else 0) + 0))))) = _
  norm_num [h0, h2, h4]
  ring

end

end Uniruledness.AbelianCover
