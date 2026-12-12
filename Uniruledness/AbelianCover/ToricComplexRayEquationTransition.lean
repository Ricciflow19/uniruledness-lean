import Uniruledness.AbelianCover.ToricComplexCartierCocycle

/-!
# The canonical section of a toric ray divisor in analytic coordinates
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

private theorem rayEquation_mul_transition (a : Fin 6) {i j : MaximalChart} {F : Finset (Fin 6)}
    (hi : F ⊆ chartFacets i) (hj : F ⊆ chartFacets j) :
    (↑(divisorTransition ℂ (boundaryDivisor a) hi hj) : ChartRing ℂ F) * rayEquation ℂ hj a =
      rayEquation ℂ hi a := by
  rw [divisorTransition, characterUnit_val, rayEquation, rayEquation,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  apply Subtype.ext
  change divisorLocalCharacter (boundaryDivisor a) i - divisorLocalCharacter (boundaryDivisor a) j +
    (rayExponent hj a : Character) = (rayExponent hi a : Character)
  rw [← divisorLocalCharacter_boundary hi a, ← divisorLocalCharacter_boundary hj a, sub_add_cancel]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The generators of a ray ideal transform by the evaluated inverse
Cartier cocycle, as coefficients of its canonical section. -/
theorem toricComplexRayEquation_frameChange (a : Fin 6) (i j : MaximalChart) (z w : V)
    (h : toricComplexVertexMap i z = toricComplexVertexMap j w) :
    toricComplexChartEvaluation j w (rayEquation ℂ Finset.Subset.rfl a) =
      toricComplexDivisorFrameChange (boundaryDivisor a) i j z *
        toricComplexChartEvaluation i z (rayEquation ℂ Finset.Subset.rfl a) := by
  obtain ⟨e, hi, hj⟩ := toricComplexVertexMap_exists_overlapEvaluation i j z w h
  let d := boundaryDivisor a
  let F := chartOverlap i j
  let u := (divisorUnitCocycle ℂ d).unit i j
  have hI := DFunLike.congr_fun hi (rayEquation ℂ Finset.Subset.rfl a)
  have hJ := DFunLike.congr_fun hj (rayEquation ℂ Finset.Subset.rfl a)
  change e (restrictChartRing ℂ Finset.inter_subset_left (rayEquation ℂ Finset.Subset.rfl a)) =
    toricComplexChartEvaluation i z (rayEquation ℂ Finset.Subset.rfl a) at hI
  change e (restrictChartRing ℂ Finset.inter_subset_right (rayEquation ℂ Finset.Subset.rfl a)) =
    toricComplexChartEvaluation j w (rayEquation ℂ Finset.Subset.rfl a) at hJ
  rw [restrictChartRing_rayEquation] at hI hJ
  have hEq : (u : ChartRing ℂ F) * rayEquation ℂ (i := j) Finset.inter_subset_right a =
      rayEquation ℂ (i := i) Finset.inter_subset_left a :=
    rayEquation_mul_transition a (i := i) (j := j) Finset.inter_subset_left Finset.inter_subset_right
  have he := congrArg e hEq
  rw [map_mul, hI, hJ] at he
  rw [(toricComplexDivisorFrameChange_eq_evaluation d i j z e hi).2, ← he, ← mul_assoc,
    inv_mul_cancel₀ (u.isUnit.map e).ne_zero, one_mul]

end

end Uniruledness.AbelianCover
