import Uniruledness.AbelianCover.FermatProjectiveComplexCharts
import Uniruledness.AppendixA.ComplexProjectiveAnalyticTransitions

/-!
# The affine representatives of a point in a Fermat chart overlap
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

private theorem fermatCyclicTransition_nonzero (i j : Fin 3) {p q : affineFermatComplexCurve}
    (h : fermatProjectiveCyclicChart i p = fermatProjectiveCyclicChart j q) :
    complexProjectiveChartVector i ((fermatCyclicAffinePairHomeomorph i).symm p.val) j ≠ 0 := by
  apply (complexProjectiveCoordinateMap_mem_range_iff i j _).mp
  refine ⟨(fermatCyclicAffinePairHomeomorph j).symm q.val, ?_⟩
  exact congrArg Subtype.val h.symm

private theorem fermatCyclicFirstCoordinate (i : Fin 3) (p : affineFermatComplexCurve) :
    complexProjectiveChartVector i ((fermatCyclicAffinePairHomeomorph i).symm p.val) (i + 1) =
      p.val.1 := by
  have hne : i + 1 ≠ i := by fin_cases i <;> decide
  rw [complexProjectiveChartVector, dif_neg hne]
  have h := congrArg Prod.fst ((fermatCyclicAffinePairHomeomorph i).apply_symm_apply p.val)
  exact h

private theorem fermatCyclicSecondCoordinate (i : Fin 3) (p : affineFermatComplexCurve) :
    complexProjectiveChartVector i ((fermatCyclicAffinePairHomeomorph i).symm p.val) (i + 2) =
      p.val.2 := by
  have hne : i + 2 ≠ i := by fin_cases i <;> decide
  rw [complexProjectiveChartVector, dif_neg hne]
  have h := congrArg Prod.snd ((fermatCyclicAffinePairHomeomorph i).apply_symm_apply p.val)
  exact h

private theorem fermatCyclic_division_curve {x y : ℂ}
    (h : x ^ 3 + y ^ 3 = -1) (hx : x ≠ 0) :
    (y / x) ^ 3 + x⁻¹ ^ 3 = -1 := by
  rw [div_pow, ← one_div, div_pow, one_pow, ← add_div]
  apply (div_eq_iff (pow_ne_zero 3 hx)).mpr
  linear_combination h

/-- When two affine representatives describe the same projective point,
the first cyclic change uses a nonzero denominator and determines both
coordinates in the second chart. -/
theorem fermatCyclicTransition_first (i : Fin 3) {p q : affineFermatComplexCurve}
    (h : fermatProjectiveCyclicChart i p = fermatProjectiveCyclicChart (i + 1) q) :
    p.val.1 ≠ 0 ∧ q.val = (p.val.2 / p.val.1, p.val.1⁻¹) := by
  have hx := fermatCyclicTransition_nonzero i (i + 1) h
  rw [fermatCyclicFirstCoordinate] at hx
  let r : affineFermatComplexCurve :=
    ⟨(p.val.2 / p.val.1, p.val.1⁻¹), fermatCyclic_division_curve p.property hx⟩
  have hr : fermatProjectiveCyclicChart (i + 1) r = fermatProjectiveCyclicChart i p :=
    Subtype.ext (fermatCyclicProjectiveMap_change_first i p.val hx)
  have hqr := (fermatProjectiveCyclicChart_isOpenEmbedding (i + 1)).injective (hr.trans h).symm
  exact ⟨hx, congrArg Subtype.val hqr⟩

/-- The other cyclic change has the same property with the second
affine coordinate as denominator. -/
theorem fermatCyclicTransition_second (i : Fin 3) {p q : affineFermatComplexCurve}
    (h : fermatProjectiveCyclicChart i p = fermatProjectiveCyclicChart (i + 2) q) :
    p.val.2 ≠ 0 ∧ q.val = (p.val.2⁻¹, p.val.1 / p.val.2) := by
  have hy := fermatCyclicTransition_nonzero i (i + 2) h
  rw [fermatCyclicSecondCoordinate] at hy
  have hCurve : p.val.2 ^ 3 + p.val.1 ^ 3 = -1 := (add_comm _ _).trans p.property
  let r : affineFermatComplexCurve :=
    ⟨(p.val.2⁻¹, p.val.1 / p.val.2), (add_comm _ _).trans (fermatCyclic_division_curve hCurve hy)⟩
  have hr : fermatProjectiveCyclicChart (i + 2) r = fermatProjectiveCyclicChart i p :=
    Subtype.ext (fermatCyclicProjectiveMap_change_second i p.val hy)
  have hqr := (fermatProjectiveCyclicChart_isOpenEmbedding (i + 2)).injective (hr.trans h).symm
  exact ⟨hy, congrArg Subtype.val hqr⟩

end Uniruledness.AbelianCover
