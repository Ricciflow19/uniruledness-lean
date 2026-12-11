import Uniruledness.AbelianCover.FermatAffineAnalyticCharts
import Uniruledness.AbelianCover.FermatProjectivePointClassification
import Uniruledness.AppendixA.ComplexProjectiveCoordinateTopology

/-!
# The affine Fermat equation in cyclic projective coordinates
-/

namespace Uniruledness.AbelianCover

open Complex Set Topology Uniruledness.AppendixA
open scoped BigOperators LinearAlgebra.Projectivization

noncomputable section

private abbrev J (i : Fin 3) := {j : Fin 3 // j ≠ i}

private theorem cyclicFirst_ne (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
private theorem cyclicSecond_ne (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
private theorem cyclicSecond_ne_first (i : Fin 3) : i + 2 ≠ i + 1 := by fin_cases i <;> decide

private theorem cyclic_other (i j : Fin 3) : j ≠ i → j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Put the two non-normalized projective coordinates in their
cyclic order. -/
def fermatCyclicAffinePair (i : Fin 3) (w : J i → ℂ) : ℂ × ℂ :=
  (w ⟨i + 1, cyclicFirst_ne i⟩, w ⟨i + 2, cyclicSecond_ne i⟩)

private def cyclicAffineCoordinates (i : Fin 3) (p : ℂ × ℂ) (j : J i) : ℂ :=
  if j.val = i + 1 then p.1 else p.2

/-- Cyclic ordering of the two normalized coordinates gives a
homeomorphism from the projective affine coordinates to `ℂ × ℂ`. -/
def fermatCyclicAffinePairHomeomorph (i : Fin 3) : (J i → ℂ) ≃ₜ ℂ × ℂ where
  toEquiv :=
    { toFun := fermatCyclicAffinePair i
      invFun := cyclicAffineCoordinates i
      left_inv := by
        intro w
        funext j
        rcases cyclic_other i j.val j.property with hj | hj
        · have h : j = ⟨i + 1, cyclicFirst_ne i⟩ := Subtype.ext hj
          simp [h, cyclicAffineCoordinates, fermatCyclicAffinePair]
        · have h : j = ⟨i + 2, cyclicSecond_ne i⟩ := Subtype.ext hj
          simp [h, cyclicAffineCoordinates, fermatCyclicAffinePair, cyclicSecond_ne_first]
      right_inv := by
        intro w
        simp [fermatCyclicAffinePair, cyclicAffineCoordinates, cyclicSecond_ne_first] }
  continuous_toFun := (continuous_apply _).prodMk (continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro j
    by_cases h : j.val = i + 1
    · simpa [cyclicAffineCoordinates, h] using (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
    · simpa [cyclicAffineCoordinates, h] using (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous Fermat equation in each normalized projective
chart is the affine Fermat equation in the cyclic pair. -/
theorem fermatProjectiveEquation_iff_cyclicAffine (i : Fin 3) (w : J i → ℂ) :
    (∑ j, (complexProjectiveCoordinateMap i w).rep j ^ 3) = 0 ↔
      (fermatCyclicAffinePair i w).1 ^ 3 + (fermatCyclicAffinePair i w).2 ^ 3 = -1 := by
  let v := complexProjectiveChartVector i w
  have hv : v ≠ 0 := by
    intro h
    have hAt := congrFun h i
    simpa [v, complexProjectiveChartVector] using hAt
  let q := complexProjectiveCoordinateMap i w
  have hq : Projectivization.mk ℂ q.rep q.rep_ne_zero = Projectivization.mk ℂ v hv :=
    Projectivization.mk_rep q
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ q.rep v q.rep_ne_zero hv).mp hq
  have ha' (j : Fin 3) : q.rep j = (a : ℂ) * v j := (congrFun ha j).symm
  have hSum : (∑ j, q.rep j ^ 3) = (a : ℂ) ^ 3 * ∑ j, v j ^ 3 := by
    simp only [ha', mul_pow, Finset.mul_sum]
  have hNorm : (∑ j, v j ^ 3) =
      1 + (fermatCyclicAffinePair i w).1 ^ 3 + (fermatCyclicAffinePair i w).2 ^ 3 := by
    fin_cases i <;>
      simp [v, complexProjectiveChartVector, fermatCyclicAffinePair, Fin.sum_univ_succ] <;> ring
  change (∑ j, q.rep j ^ 3) = 0 ↔ _
  rw [hSum, mul_eq_zero, or_iff_right (pow_ne_zero 3 a.ne_zero), hNorm]
  constructor <;> intro h <;> linear_combination h

end

end Uniruledness.AbelianCover
