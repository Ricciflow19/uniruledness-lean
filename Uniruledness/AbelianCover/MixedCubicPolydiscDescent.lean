import Uniruledness.AbelianCover.CoordinateCubicCauchyDescent
import Uniruledness.AbelianCover.AnalyticMixedCubicCoordinates

/-!
# Joint weighted holomorphic descent at intersections of cubic branches
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev R := Fin 3 → ℝ

/-- Use one radius family in the selected coordinates and another
family in the complementary coordinates. -/
def mixedCubicPolydiscRadii (B : Finset (Fin 3)) (s r : R) : R :=
  fun j => if j ∈ B then s j else r j

set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic function with a specified cubic character in each
of the ramified directions descends jointly through their cubic
powers, with one monomial factor carrying the character. -/
theorem mixedCubicPolydisc_weightedDescent {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (c : V) (s r : R)
    (hC : ∀ j ∈ B, c j = 0) (hs : ∀ j ∈ B, 0 < s j ∧ s j < r j)
    (f : V → ℂ) (hf : DifferentiableOn ℂ f (complexCoordinatePolydisc c r))
    (hWeight : ∀ j ∈ B, ∀ k : Fin 3, ∀ x ∈ complexCoordinatePolydisc c r,
      f (Function.update x j (ξ ^ (k : ℕ) * x j)) = ξ ^ ((k : ℕ) * (a j : ℕ)) * f x) :
    ∃ g : V → ℂ,
      DifferentiableOn ℂ g (complexCoordinatePolydisc c (mixedCubicPolydiscRadii B (fun j => s j ^ 3) r)) ∧
        ∀ x ∈ complexCoordinatePolydisc c (mixedCubicPolydiscRadii B s r),
          (∏ j ∈ B, x j ^ (a j : ℕ)) * g (mixedCubicBaseCoordinates B x) = f x := by
  classical
  induction B using Finset.induction_on generalizing r f with
  | empty =>
      have hRadii : mixedCubicPolydiscRadii ∅ (fun j => s j ^ 3) r = r := by
        funext i
        simp [mixedCubicPolydiscRadii]
      refine ⟨f, hRadii.symm ▸ hf, fun x _ => ?_⟩
      have hX : mixedCubicBaseCoordinates (∅ : Finset (Fin 3)) x = x := by
        funext i
        simp [mixedCubicBaseCoordinates]
      rw [hX, Finset.prod_empty, one_mul]
  | @insert j B hj ih =>
      have hjI : j ∈ insert j B := Finset.mem_insert_self _ _
      let r' := Function.update r j (s j ^ 3)
      let f' := coordinateCubicCauchyDescent j (a j) f (s j)
      have hF : DifferentiableOn ℂ f' (complexCoordinatePolydisc c r') :=
        coordinateCubicCauchyDescent_differentiableOn j (a j) (hC j hjI)
          (hs j hjI).1 (hs j hjI).2 hf
      have hjNe {i : Fin 3} (hi : i ∈ B) : i ≠ j := fun h => hj (h ▸ hi)
      have hs' (i : Fin 3) (hi : i ∈ B) : 0 < s i ∧ s i < r' i := by
        rw [show r' i = r i from Function.update_of_ne (hjNe hi) _ _]
        exact hs i (Finset.mem_insert_of_mem hi)
      have hW (i : Fin 3) (hi : i ∈ B) (k : Fin 3) (x : V)
          (hx : x ∈ complexCoordinatePolydisc c r') :
          f' (Function.update x i (ξ ^ (k : ℕ) * x i)) = ξ ^ ((k : ℕ) * (a i : ℕ)) * f' x :=
        coordinateCubicCauchyDescent_other_weight j i (a j) (Ne.symm (hjNe hi))
          (hC j hjI) (hs j hjI).1 (hs j hjI).2 _ _ (hWeight i (Finset.mem_insert_of_mem hi) k) hx
      obtain ⟨g, hg, hFactor⟩ := ih r' (fun i hi => hC i (Finset.mem_insert_of_mem hi)) hs' f' hF hW
      have hRadii : mixedCubicPolydiscRadii B (fun i => s i ^ 3) r' =
          mixedCubicPolydiscRadii (insert j B) (fun i => s i ^ 3) r := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [mixedCubicPolydiscRadii, hj, r']
        · simp [mixedCubicPolydiscRadii, hi, r']
      refine ⟨g, hRadii ▸ hg, fun x hx => ?_⟩
      let y := Function.update x j (x j ^ 3)
      have hX : x ∈ complexCoordinatePolydisc c (Function.update r j (s j)) := by
        intro i
        have h := hx i
        by_cases hi : i = j
        · subst i
          simpa [mixedCubicPolydiscRadii] using h
        · by_cases hiB : i ∈ B
          · have hS : x i ∈ ball (c i) (s i) := by simpa [mixedCubicPolydiscRadii, hiB] using h
            rw [Function.update_of_ne hi]
            exact ball_subset_ball (hs i (Finset.mem_insert_of_mem hiB)).2.le hS
          · simpa [mixedCubicPolydiscRadii, hi, hiB] using h
      have hX' : x ∈ complexCoordinatePolydisc c r := by
        intro i
        have h := hX i
        by_cases hi : i = j
        · subst i
          rw [Function.update_self] at h
          exact ball_subset_ball (hs j hjI).2.le h
        · rwa [Function.update_of_ne hi] at h
      have hY : y ∈ complexCoordinatePolydisc c (mixedCubicPolydiscRadii B s r') := by
        intro i
        by_cases hi : i = j
        · subst i
          have h : ‖x j‖ < s j := by
            have h := hX j
            simpa [Function.update_self, hC j hjI, mem_ball_zero_iff] using h
          simp only [y, Function.update_self, mixedCubicPolydiscRadii, hj, ite_false, r',
            hC j hjI, mem_ball_zero_iff, norm_pow]
          exact pow_lt_pow_left₀ h (norm_nonneg _) (by decide)
        · have h := hx i
          simpa [y, r', mixedCubicPolydiscRadii, hi] using h
      have hF₀ : x j ^ (a j : ℕ) * f' y = f x :=
        coordinateCubicCauchyDescent_factor hξ j (a j) (hC j hjI) (hs j hjI).2 hf hX
          (fun k => hWeight j hjI k x hX')
      have hCoord : mixedCubicBaseCoordinates B y = mixedCubicBaseCoordinates (insert j B) x := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [mixedCubicBaseCoordinates, y, hj]
        · simp [mixedCubicBaseCoordinates, y, hi]
      have hProd : ∏ i ∈ B, y i ^ (a i : ℕ) = ∏ i ∈ B, x i ^ (a i : ℕ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [show y i = x i from Function.update_of_ne (hjNe hi) _ _]
      rw [Finset.prod_insert hj, mul_assoc, ← hCoord, ← hProd, hFactor y hY]
      exact hF₀

end

end Uniruledness.AbelianCover
