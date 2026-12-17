import Uniruledness.AbelianCover.PuncturedLaurentCircle
import Mathlib.Analysis.Calculus.DSlope

/-!
# Finite Laurent representatives for negative transition degrees
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiplication by a monomial translates the Laurent coefficients. -/
theorem annularLaurentCoefficient_smul_pow (f : ℂ → E) (d : ℕ) {r : ℝ}
    (hr : 0 < r) (n : ℤ) :
    annularLaurentCoefficient (fun z => z ^ d • f z) r n =
      annularLaurentCoefficient f r (n - (d : ℤ)) := by
  unfold annularLaurentCoefficient
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have hz₀ : z ≠ 0 := by
    rintro rfl
    have he : (0 : ℝ) = r := by simpa using hz
    exact hr.ne' he.symm
  change z ^ (-n - 1) • (z ^ d • f z) = z ^ (-(n - (d : ℤ)) - 1) • f z
  rw [smul_smul, ← zpow_natCast z d, ← zpow_add₀ hz₀]
  rw [show -n - 1 + (d : ℤ) = -(n - (d : ℤ)) - 1 by omega]

variable [CompleteSpace E]

private theorem puncturedLaurentNegative_summable {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) (v : ℂ) :
    Summable (fun n : ℕ => v ^ (n + 1) • annularLaurentCoefficient f 1 (-((n : ℤ) + 1))) := by
  by_cases hv : v = 0
  · simp [hv]
  have ht := norm_pos_iff.mpr (inv_ne_zero hv)
  let r := ‖v⁻¹‖ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < ‖v⁻¹‖ := by dsimp [r]; linarith
  have hInt : CircleIntegrable f 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    have hz₀ : z ≠ 0 := by
      rintro rfl
      have hz' : (0 : ℝ) = r := by simpa using hz
      exact hr.ne' hz'.symm
    exact (hf z hz₀).continuousAt.continuousWithinAt
  have h := (annularLaurent_negative_hasSum hr hInt hr').summable
  simpa only [inv_inv, puncturedLaurentCoefficient_eq hf hr zero_lt_one] using h

/-- Divide the shifted negative projection by the inverse coordinate
and extend holomorphically at zero. -/
def puncturedLaurentNegativeTail (f : ℂ → E) (d : ℕ) (v : ℂ) : E :=
  dslope (puncturedLaurentNegative (fun z => z ^ d • f z)) 0 v

/-- The negative Laurent tail is entire in the inverse coordinate. -/
theorem puncturedLaurentNegativeTail_analyticAt {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) (d : ℕ) (v : ℂ) :
    AnalyticAt ℂ (puncturedLaurentNegativeTail f d) v :=
  (puncturedLaurentNegative_analyticAt
    (fun z hz => (differentiableAt_id.pow d).smul (hf z hz)) v).dslope 0

set_option maxHeartbeats 4700000 in
/-- On a punctured chart with transition degree `-(d+1)`, the
negative Laurent powers `-1,…,-d` give a finite Laurent representative
modulo the two entire chart contributions. -/
theorem twistedPuncturedLaurentSplitting {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) (d : ℕ) {w : ℂ} (hw : w ≠ 0) :
    f w = puncturedLaurentPositive f w +
      (∑ n ∈ Finset.range d, w⁻¹ ^ (n + 1) • annularLaurentCoefficient f 1 (-((n : ℤ) + 1))) +
      w⁻¹ ^ (d + 1) • puncturedLaurentNegativeTail f d w⁻¹ := by
  let v := w⁻¹
  let g (z : ℂ) := z ^ d • f z
  let F (n : ℕ) := v ^ (n + 1) • annularLaurentCoefficient f 1 (-((n : ℤ) + 1))
  have hg (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ g z :=
    (differentiableAt_id.pow d).smul (hf z hz)
  have hSum : (∑ n ∈ Finset.range d, F n) + (∑' n : ℕ, F (n + d)) = puncturedLaurentNegative f v :=
    (puncturedLaurentNegative_summable hf v).sum_add_tsum_nat_add d
  have hCoeff (n : ℕ) :
      annularLaurentCoefficient g 1 (-((n : ℤ) + 1)) =
        annularLaurentCoefficient f 1 (-(((n + d : ℕ) : ℤ) + 1)) := by
    rw [annularLaurentCoefficient_smul_pow f d zero_lt_one]
    congr 1
    omega
  have hTerm (n : ℕ) : F (n + d) =
      v ^ d • (v ^ (n + 1) • annularLaurentCoefficient g 1 (-((n : ℤ) + 1))) := by
    change v ^ (n + d + 1) • annularLaurentCoefficient f 1 (-(((n + d : ℕ) : ℤ) + 1)) = _
    rw [hCoeff, smul_smul, ← pow_add, show d + (n + 1) = n + d + 1 by omega]
  have hTail : (∑' n : ℕ, F (n + d)) = v ^ d • puncturedLaurentNegative g v := by
    simp_rw [hTerm]
    exact (puncturedLaurentNegative_summable hg v).tsum_const_smul (v ^ d)
  have hZero : puncturedLaurentNegative g 0 = 0 := by simp [puncturedLaurentNegative]
  have hSlope : v • puncturedLaurentNegativeTail f d v = puncturedLaurentNegative g v := by
    change v • dslope (puncturedLaurentNegative g) 0 v = _
    simpa only [sub_zero] using sub_smul_dslope_of_zero hZero v
  have hRest : (∑' n : ℕ, F (n + d)) = v ^ (d + 1) • puncturedLaurentNegativeTail f d v := by
    rw [hTail, ← hSlope, smul_smul, ← pow_succ]
  have hw' := (puncturedLaurentSplitting hf hw).symm
  change f w = puncturedLaurentPositive f w + puncturedLaurentNegative f v at hw'
  change f w = puncturedLaurentPositive f w + (∑ n ∈ Finset.range d, F n) +
    v ^ (d + 1) • puncturedLaurentNegativeTail f d v
  rw [hw', ← hSum, hRest, add_assoc]

end

end Uniruledness.AbelianCover
