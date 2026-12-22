import Uniruledness.AbelianCover.QuadraticMorseHeightField
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The explicit integral curves of the height lift on a Morse collar. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff

noncomputable section

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Vary the Morse height while fixing squared radius and both unit directions. -/
def quadraticMorseCollarPath (R : ℝ) (p : sphere (0 : F) 1) (q : sphere (0 : H) 1)
    (h : ℝ) : F × H :=
  (Real.sqrt ((R - h) / 2) • (p : F), Real.sqrt ((R + h) / 2) • (q : H))

/-- At the lower level the collar parameter uses the positive disk radius. -/
theorem quadraticMorseCollarPath_negative {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (p : sphere (0 : F) 1) (q : sphere (0 : H) 1) :
    quadraticMorseCollarPath (t + 2 * r ^ 2) p q (-t) =
      (negativeQuadraticMorseLevel t ht (p, r • (q : H))).1 := by
  exact quadraticMorseRegularBand_at_negativeLevel ht hr p q

/-- At the upper level the same parameter uses the negative disk radius. -/
theorem quadraticMorseCollarPath_positive {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (p : sphere (0 : F) 1) (q : sphere (0 : H) 1) :
    quadraticMorseCollarPath (t + 2 * r ^ 2) p q t =
      (positiveQuadraticMorseLevel t ht (r • (p : F), q)).1 := by
  exact quadraticMorseRegularBand_at_positiveLevel ht hr p q

private theorem collarPath_norms (R : ℝ) (p : sphere (0 : F) 1) (q : sphere (0 : H) 1) (h : ℝ) :
    ‖(quadraticMorseCollarPath R p q h).1‖ = Real.sqrt ((R - h) / 2) ∧
    ‖(quadraticMorseCollarPath R p q h).2‖ = Real.sqrt ((R + h) / 2) := by
  simp [quadraticMorseCollarPath, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mem_sphere_zero_iff_norm.mp p.property, mem_sphere_zero_iff_norm.mp q.property]

/-- Both radial factors of a regular collar are positive, with prescribed
height and total squared radius. -/
theorem quadraticMorseCollarPath_height_radius (R : ℝ) (p : sphere (0 : F) 1)
    (q : sphere (0 : H) 1) {h : ℝ} (hh : |h| < R) :
    quadraticMorseCollarPath R p q h ∈ quadraticMorseNonzeroDirections F H ∧
    quadraticMorseFunction (quadraticMorseCollarPath R p q h) = h ∧
    quadraticMorseSquaredRadius (quadraticMorseCollarPath R p q h) = R := by
  obtain ⟨hD, hA⟩ := collarPath_norms R p q h
  have hd : 0 < (R - h) / 2 := half_pos (sub_pos.mpr (abs_lt.mp hh).2)
  have ha : 0 < (R + h) / 2 := half_pos (by linarith [(abs_lt.mp hh).1])
  refine ⟨⟨norm_pos_iff.mp (hD.symm ▸ Real.sqrt_pos.2 hd),
    norm_pos_iff.mp (hA.symm ▸ Real.sqrt_pos.2 ha)⟩, ?_, ?_⟩
  · unfold quadraticMorseFunction
    rw [hD, hA, Real.sq_sqrt hd.le, Real.sq_sqrt ha.le]
    ring
  · unfold quadraticMorseSquaredRadius
    rw [hD, hA, Real.sq_sqrt hd.le, Real.sq_sqrt ha.le]
    ring

/-- The explicit path with fixed radius and angles integrates the
canonical unit-height vector field. -/
theorem quadraticMorseCollarPath_hasDerivAt (R : ℝ) (p : sphere (0 : F) 1)
    (q : sphere (0 : H) 1) {h : ℝ} (hh : |h| < R) :
    HasDerivAt (quadraticMorseCollarPath R p q)
      (quadraticMorseHeightField (quadraticMorseCollarPath R p q h)) h := by
  obtain ⟨hD, hA⟩ := collarPath_norms R p q h
  have hd : 0 < (R - h) / 2 := half_pos (sub_pos.mpr (abs_lt.mp hh).2)
  have ha : 0 < (R + h) / 2 := half_pos (by linarith [(abs_lt.mp hh).1])
  have hsd := Real.sqrt_pos.2 hd
  have hsa := Real.sqrt_pos.2 ha
  have hfd : HasDerivAt (fun t : ℝ => (R - t) / 2) (-1 / 2) h :=
    ((hasDerivAt_id h).const_sub R).div_const 2
  have hfa : HasDerivAt (fun t : ℝ => (R + t) / 2) (1 / 2) h :=
    ((hasDerivAt_id h).const_add R).div_const 2
  have hWith := (((Real.hasDerivAt_sqrt hd.ne').comp h hfd).smul_const (p : F)).prodMk
    (((Real.hasDerivAt_sqrt ha.ne').comp h hfa).smul_const (q : H))
  apply hWith.congr_deriv
  apply Prod.ext
  · change (1 / (2 * Real.sqrt ((R - h) / 2)) * (-1 / 2)) • (p : F) =
      -(4 * ‖(quadraticMorseCollarPath R p q h).1‖ ^ 2)⁻¹ •
        (Real.sqrt ((R - h) / 2) • (p : F))
    rw [hD, smul_smul]
    congr 1
    field_simp [hsd.ne']
    <;> ring
  · change (1 / (2 * Real.sqrt ((R + h) / 2)) * (1 / 2)) • (q : H) =
      (4 * ‖(quadraticMorseCollarPath R p q h).2‖ ^ 2)⁻¹ •
        (Real.sqrt ((R + h) / 2) • (q : H))
    rw [hA, smul_smul]
    congr 1
    field_simp [hsa.ne']
    <;> norm_num

end

end Uniruledness.AbelianCover
