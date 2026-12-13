import Mathlib.Analysis.Normed.Group.InfiniteSum
import Uniruledness.AbelianCover.ToricTrivialCech

/-!
# Convergent weight primitives for the toric Čech complex
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- The norm of the torus monomial with the indicated weight on each
positive coordinate radius. -/
def toricLaurentRadiusWeight (r : Fin 3 → ℝ) (m : Ray) : ℝ :=
  r 0 ^ m.x * r 1 ^ m.y * r 2 ^ m.z

/-- Absolute summability of the Laurent expansion on every torus of
positive coordinate radii. -/
def ToricLaurentNormallySummable (a : Ray → E) : Prop :=
  ∀ r : Fin 3 → ℝ, (∀ j, 0 < r j) →
    Summable (fun m => ‖a m‖ * toricLaurentRadiusWeight r m)

/-- Laurent radius weights are nonnegative for positive radii. -/
theorem toricLaurentRadiusWeight_nonneg {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j) (m : Ray) :
    0 ≤ toricLaurentRadiusWeight r m :=
  mul_nonneg (mul_nonneg (zpow_nonneg (hr 0).le _) (zpow_nonneg (hr 1).le _)) (zpow_nonneg (hr 2).le _)

set_option maxHeartbeats 6500000 in
/-- For nonpositive multiples of H, the degree-one weight primitives
can be chosen with absolute summability at every radius. At each weight
the primitive is taken from one of the input edge coefficients, so
its norm is controlled by a finite sum of the input norms. -/
theorem nonpositiveH_toricSummableLaurentCechOne_exact_reindex
    (e : Ray ≃ Ray) (k : ℤ) (hk : 0 ≤ k) (b : MaximalChart → MaximalChart → Ray → E)
    (hSum : ∀ i j, ToricLaurentNormallySummable (b i j ∘ e))
    (hCocycle : ∀ i j l m, b i l m = b i j m + b j l m)
    (hZero : ∀ i j m, {i, j} ∈ excludedCechFaces (negativeHBadRays k m) → b i j m = 0) :
    ∃ a : MaximalChart → Ray → E,
      (∀ i, ToricLaurentNormallySummable (a i ∘ e)) ∧
      (∀ i m, {i} ∈ excludedCechFaces (negativeHBadRays k m) → a i m = 0) ∧
      (∀ i j m, b i j m = a j m - a i m) := by
  classical
  let excluded (m : Ray) (i : MaximalChart) := ({i} : Finset MaximalChart) ∈
    excludedCechFaces (negativeHBadRays k m)
  let anchor (m : Ray) : MaximalChart :=
    if h : ∃ i, excluded m i then h.choose else 0
  let a (i : MaximalChart) (m : Ray) := b (anchor m) i m
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i r hr
    have hF : Summable (fun m => ∑ j : MaximalChart, ‖b j i (e m)‖ * toricLaurentRadiusWeight r m) :=
      summable_sum (fun j _ => hSum j i r hr)
    apply hF.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (toricLaurentRadiusWeight_nonneg hr m))
    intro m
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (norm_nonneg _) (toricLaurentRadiusWeight_nonneg hr m))
      (Finset.mem_univ (anchor (e m)))
  · intro i m hi
    have hP : ∃ a₀ : MaximalChart → E, (∀ j, excluded m j → a₀ j = 0) ∧
        ∀ j l, b j l m = a₀ l - a₀ j := by
      rcases eq_or_lt_of_le hk with h | h
      · subst k
        exact toricTrivialRelativeCechOne_exact m (fun i j => b i j m)
          (fun i j l => hCocycle i j l m) (fun i j => hZero i j m)
      · exact negativeHRelativeCechOne_exact k h m (fun i j => b i j m)
          (fun i j l => hCocycle i j l m) (fun i j => hZero i j m)
    obtain ⟨a₀, hA₀, hPrimitive⟩ := hP
    have hNonempty : ∃ j, excluded m j := ⟨i, hi⟩
    have hA : excluded m (anchor m) := by
      simp only [anchor, dif_pos hNonempty]
      exact hNonempty.choose_spec
    change b (anchor m) i m = 0
    rw [hPrimitive, hA₀ _ hi, hA₀ _ hA, sub_self]
  · intro i j m
    change b i j m = b (anchor m) j m - b (anchor m) i m
    rw [hCocycle (anchor m) i j m, add_sub_cancel_left]

/-- Negative twists retain the original strict-inequality interface. -/
theorem negativeH_toricSummableLaurentCechOne_exact_reindex
    (e : Ray ≃ Ray) (k : ℤ) (hk : 0 < k) (b : MaximalChart → MaximalChart → Ray → E)
    (hSum : ∀ i j, ToricLaurentNormallySummable (b i j ∘ e))
    (hCocycle : ∀ i j l m, b i l m = b i j m + b j l m)
    (hZero : ∀ i j m, {i, j} ∈ excludedCechFaces (negativeHBadRays k m) → b i j m = 0) :
    ∃ a : MaximalChart → Ray → E,
      (∀ i, ToricLaurentNormallySummable (a i ∘ e)) ∧
      (∀ i m, {i} ∈ excludedCechFaces (negativeHBadRays k m) → a i m = 0) ∧
      (∀ i j m, b i j m = a j m - a i m) :=
  nonpositiveH_toricSummableLaurentCechOne_exact_reindex e k hk.le b hSum hCocycle hZero

/-- Degree-one weight primitives preserve absolute summability in the
original global coordinate basis. -/
theorem negativeH_toricSummableLaurentCechOne_exact
    (k : ℤ) (hk : 0 < k) (b : MaximalChart → MaximalChart → Ray → E)
    (hSum : ∀ i j, ToricLaurentNormallySummable (b i j))
    (hCocycle : ∀ i j l m, b i l m = b i j m + b j l m)
    (hZero : ∀ i j m, {i, j} ∈ excludedCechFaces (negativeHBadRays k m) → b i j m = 0) :
    ∃ a : MaximalChart → Ray → E,
      (∀ i, ToricLaurentNormallySummable (a i)) ∧
      (∀ i m, {i} ∈ excludedCechFaces (negativeHBadRays k m) → a i m = 0) ∧
      (∀ i j m, b i j m = a j m - a i m) :=
  negativeH_toricSummableLaurentCechOne_exact_reindex (Equiv.refl Ray) k hk b hSum hCocycle hZero

end

end Uniruledness.AbelianCover
