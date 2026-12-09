import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.NegativeHLaurentCech

/-!
# The weightwise first Čech vanishing for the trivial line bundle
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

set_option maxHeartbeats 3000000 in
private theorem zeroHRayMask_at_x_zero (y z : ℤ) :
    negativeHBadRays 0 ⟨0, y, z⟩ ∈ zeroHRayMasksAtXZero := by
  let P (i : Fin 6) : Prop := (ray i).dot ⟨0, y, z⟩ - (if i = 5 then (0 : ℤ) else 0) < 0
  let _ : DecidablePred P := fun i => inferInstanceAs
    (Decidable ((ray i).dot ⟨0, y, z⟩ - (if i = 5 then (0 : ℤ) else 0) < 0))
  change Finset.univ.filter P ∈ zeroHRayMasksAtXZero
  have p₀ : ¬ P 0 := by norm_num [P, ray, Ray.dot, v0]
  have p₁ : P 1 ↔ -y < 0 := by norm_num [P, ray, Ray.dot, v1]
  have p₂ : P 2 ↔ y < 0 := by norm_num [P, ray, Ray.dot, v2]
  have p₃ : P 3 ↔ z < 0 := by norm_num [P, ray, Ray.dot, v3]
  have p₄ : P 4 ↔ -y + -z < 0 := by norm_num [P, ray, Ray.dot, v4]
  have p₅ : ¬ P 5 := by norm_num [P, ray, Ray.dot, v5]
  rw [show (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} by decide]
  by_cases h₁ : -y < 0 <;> by_cases h₂ : y < 0 <;> by_cases h₃ : z < 0 <;>
    by_cases h₄ : -y + -z < 0
  all_goals
    first
    | omega
    | simp only [Finset.filter_insert, Finset.filter_singleton, p₀, p₁, p₂, p₃, p₄, p₅,
        ↓reduceIte, h₁, h₂, h₃, h₄]
      decide

private theorem zeroHRayMask_scale (x y z : ℤ) (hx : x ≠ 0) :
    negativeHBadRays 0 ⟨x, y, z⟩ = negativeHBadRays 1 ⟨2 * x, 2 * y, 2 * z⟩ := by
  ext i
  simp only [negativeHBadRays, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> norm_num [ray, Ray.dot, v0, v1, v2, v3, v4, v5] <;> omega

/-- Every relative degree-one cocycle at a weight of the trivial line
bundle has a primitive zero on its omitted charts. -/
theorem toricTrivialRelativeCechOne_exact {M : Type*} [AddCommGroup M]
    (m : Ray) (b : MaximalChart → MaximalChart → M)
    (hb : ∀ x y z, b x z = b x y + b y z)
    (hZero : ∀ x y, {x, y} ∈ excludedCechFaces (negativeHBadRays 0 m) → b x y = 0) :
    ∃ f : MaximalChart → M,
      (∀ x, {x} ∈ excludedCechFaces (negativeHBadRays 0 m) → f x = 0) ∧
      (∀ x y, b x y = f y - f x) := by
  rcases m with ⟨x, y, z⟩
  by_cases hx : x = 0
  · subst x
    by_cases hm : negativeHBadRays 0 ⟨0, y, z⟩ = ∅
    · rw [hm]
      refine ⟨fun x => b 0 x, ?_, ?_⟩
      · simp [excludedCechFaces]
      · intro x y
        change b x y = b 0 y - b 0 x
        rw [hb 0 x y]
        abel
    · obtain ⟨a, ha⟩ := zeroHRayMaskAtXZero_collapse _
        (zeroHRayMask_at_x_zero y z) hm
      exact relativeCechOne_exact_of_dominatedCollapses ha b hb hZero
  · rw [zeroHRayMask_scale x y z hx] at hZero ⊢
    exact negativeHRelativeCechOne_exact 1 (by decide) ⟨2 * x, 2 * y, 2 * z⟩ b hb hZero


/-- A regular Laurent edge cocycle for the trivial line bundle has a
regular primitive on the maximal charts of the toric cover. -/
theorem toricTrivialLaurentCechOne_exact (K : Type*) [Field K]
    (b : MaximalChart → MaximalChart → TorusRing K) (hb : ∀ x y z, b x z = b x y + b y z)
    (hReg : ∀ x y, b x y ∈ Set.range
      (sectionOnTorus K (liftCoordinates ⟨0, 0, 0⟩) x (cechCommonRays {x, y}))) :
    ∃ a : MaximalChart → TorusRing K,
      (∀ x, a x ∈ Set.range
        (sectionOnTorus K (liftCoordinates ⟨0, 0, 0⟩) x (cechCommonRays {x}))) ∧
      (∀ x y, b x y = a y - a x) := by
  simpa only [neg_zero] using
    toricLaurentCechOne_exact_of_weightPrimitives K 0
      (fun m c hc hZero => toricTrivialRelativeCechOne_exact m c hc hZero) b hb
      (by simpa only [neg_zero] using hReg)

end Uniruledness.AbelianCover
