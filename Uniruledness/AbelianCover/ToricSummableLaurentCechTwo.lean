import Uniruledness.AbelianCover.ToricBoundedCechTwo
import Uniruledness.AbelianCover.ToricSummableLaurentCechOne

/-!
# Normally convergent degree-two Čech primitives
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private theorem triangleNorm_le_sum (b : MaximalChart → MaximalChart → MaximalChart → ℂ) :
    ‖b‖ ≤ ∑ i, ∑ j, ∑ l, ‖b i j l‖ := by
  have hN : 0 ≤ ∑ i, ∑ j, ∑ l, ‖b i j l‖ :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  refine (pi_norm_le_iff_of_nonneg hN).mpr (fun i =>
    (pi_norm_le_iff_of_nonneg hN).mpr (fun j =>
      (pi_norm_le_iff_of_nonneg hN).mpr (fun l => ?_)))
  calc
    ‖b i j l‖ ≤ ∑ x, ‖b i j x‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    _ ≤ ∑ y, ∑ x, ‖b i y x‖ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ j)
    _ ≤ ∑ w, ∑ y, ∑ x, ‖b w y x‖ :=
      Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
        (Finset.mem_univ i)

set_option backward.isDefEq.respectTransparency false in
/-- Relative degree-two Laurent cocycles of `-kH` with absolute
summability on every polytorus admit normally summable edge primitives. -/
theorem negativeH_toricSummableLaurentCechTwo_exact_reindex
    (e : Ray ≃ Ray) (k : ℤ) (hk : 0 < k)
    (b : MaximalChart → MaximalChart → MaximalChart → Ray → ℂ)
    (hSum : ∀ i j l, ToricLaurentNormallySummable (b i j l ∘ e))
    (hCocycle : ∀ i j l v m, b j l v m - b i l v m + b i j v m - b i j l m = 0)
    (hZero : ∀ i j l m, {i, j, l} ∈ excludedCechFaces (negativeHBadRays k m) → b i j l m = 0) :
    ∃ a : MaximalChart → MaximalChart → Ray → ℂ,
      (∀ i j, ToricLaurentNormallySummable (a i j ∘ e)) ∧
      (∀ i j m, {i, j} ∈ excludedCechFaces (negativeHBadRays k m) → a i j m = 0) ∧
      (∀ i j l m, b i j l m = a j l m - a i l m + a i j m) := by
  classical
  obtain ⟨C, hC, hLift⟩ := negativeHRelativeCechTwo_exact_bounded k hk
  have hAll (m : Ray) := hLift m (fun i j l => b i j l m)
    (fun i j l v => hCocycle i j l v m) (fun i j l => hZero i j l m)
  choose c hCZ hCD hCN using hAll
  refine ⟨fun i j m => c m i j, ?_, fun i j m => hCZ m i j, fun i j l m => hCD m i j l⟩
  intro i j r hr
  let ρ := toricLaurentRadiusWeight r
  have hNonneg := toricLaurentRadiusWeight_nonneg hr
  have hS : Summable (fun m => ∑ x, ∑ y, ∑ z, ‖b x y z (e m)‖ * ρ m) :=
    summable_sum (fun x _ => summable_sum (fun y _ => summable_sum (fun z _ => hSum x y z r hr)))
  refine (hS.mul_left C).of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (hNonneg m)) (fun m => ?_)
  change ‖c (e m) i j‖ * ρ m ≤ C * ∑ x, ∑ y, ∑ z, ‖b x y z (e m)‖ * ρ m
  simp only [← Finset.sum_mul]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hNonneg m)
  calc
    ‖c (e m) i j‖ ≤ ‖c (e m)‖ :=
      (norm_le_pi_norm (c (e m) i) j).trans (norm_le_pi_norm (c (e m)) i)
    _ ≤ C * ‖fun x y z => b x y z (e m)‖ := hCN (e m)
    _ ≤ _ := mul_le_mul_of_nonneg_left (triangleNorm_le_sum _) hC

end

end Uniruledness.AbelianCover
