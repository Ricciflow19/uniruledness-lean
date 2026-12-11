import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Uniruledness.AbelianCover.FermatDifferentialTransitions

/-!
# The Fermat differential in a common field of projective coordinates
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

noncomputable section

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [Field L] [Algebra K L]

private abbrev next (i : Fin 3) : Fin 3 := i + 1
private abbrev prev (i : Fin 3) : Fin 3 := i + 2

/-- The cyclic Fermat differential after normalizing the homogeneous
coordinates by their `i`th entry. -/
def fermatCyclicFieldDifferential (w : Fin 3 → L) (i : Fin 3) : Ω[L⁄K] :=
  fermatDifferential (D K L) (w (next i) / w i) (w (prev i) / w i)

private theorem fermatNormalizedEquation (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) :
    (w (next i) / w i) ^ 3 + (w (prev i) / w i) ^ 3 = -1 := by
  have hRot := (Equiv.sum_comp (Equiv.addLeft i) (fun j => w j ^ 3)).trans h
  rw [Fin.sum_univ_three] at hRot
  change w (i + 0) ^ 3 + w (i + 1) ^ 3 + w (i + 2) ^ 3 = 0 at hRot
  rw [add_zero] at hRot
  have hs : w (next i) ^ 3 + w (prev i) ^ 3 = -(w i ^ 3) := by
    calc
      _ = (w i ^ 3 + w (next i) ^ 3 + w (prev i) ^ 3) - w i ^ 3 := by ring
      _ = _ := by rw [show w i ^ 3 + w (next i) ^ 3 + w (prev i) ^ 3 = 0 from hRot, zero_sub]
  rw [div_pow, div_pow, ← add_div, hs, neg_div, div_self (pow_ne_zero 3 hi)]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem fermatCyclicFieldDifferential_next (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i : Fin 3) (hi : w i ≠ 0) (hj : w (next i) ≠ 0) :
    fermatCyclicFieldDifferential (K := K) w (next i) = fermatCyclicFieldDifferential w i := by
  let x := Units.mk0 (w (next i) / w i) (div_ne_zero hj hi)
  let y := w (prev i) / w i
  have hThree : IsUnit (3 : L) := by
    have hMap : algebraMap K L (3 : K) = 3 := map_natCast _ 3
    rw [← hMap]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (3 : K) ≠ 0)).map (algebraMap K L)
  have hx : (↑x⁻¹ : L) = w i / w (next i) := by
    rw [Units.val_inv_eq_inv_val]
    change (w (next i) / w i)⁻¹ = _
    field_simp [hi, hj]
  have hy : y * (↑x⁻¹ : L) = w (prev i) / w (next i) := by
    rw [hx]
    change (w (prev i) / w i) * (w i / w (next i)) = _
    field_simp [hi, hj]
  have hNext : next (next i) = prev i := by fin_cases i <;> decide
  have hPrev : prev (next i) = i := by fin_cases i <;> decide
  unfold fermatCyclicFieldDifferential
  rw [hNext, hPrev, ← hy, ← hx]
  exact fermatDifferential_change_first (D K L) hThree x y (fermatNormalizedEquation w h i hi)

/-- All standard charts containing a field-valued Fermat point yield
the same relative differential in the extension field. -/
theorem fermatCyclicFieldDifferential_independent (w : Fin 3 → L) (h : (∑ j, w j ^ 3) = 0)
    (i j : Fin 3) (hi : w i ≠ 0) (hj : w j ≠ 0) :
    fermatCyclicFieldDifferential (K := K) w i = fermatCyclicFieldDifferential w j := by
  have hCases : ∀ i j : Fin 3, j = i ∨ j = next i ∨ j = prev i := by decide
  rcases hCases i j with he | he | he
  · subst j
    rfl
  · subst j
    exact (fermatCyclicFieldDifferential_next w h i hi hj).symm
  · subst j
    have hCycle : next (prev i) = i := by fin_cases i <;> decide
    have hn : w (next (prev i)) ≠ 0 := (congrArg (fun j => w j ≠ 0) hCycle).mpr hi
    exact (congrArg (fermatCyclicFieldDifferential (K := K) w) hCycle).symm.trans
      (fermatCyclicFieldDifferential_next w h (prev i) hj hn)

end

end Uniruledness.AbelianCover
