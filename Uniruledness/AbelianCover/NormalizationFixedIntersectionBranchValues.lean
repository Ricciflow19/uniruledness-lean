import Uniruledness.AbelianCover.ExplicitBranchCharacterTransitions
import Uniruledness.AppendixA.FixedIntersections

/-!
# Branch values at the fixed intersection that normalizes the degree
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance fixedBranchValuesIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private theorem originCharacterExponent_zero (q : Fin 6) :
    chartNatCoordinates 0 (hBranchChartWeight 0 q) = (0 : Fin 3 → ℕ) ↔ q = 1 := by
  fin_cases q <;> decide

/-- At the normalization point the only term contributing to the
branch value is the character of the vertex of the chart. -/
theorem hBranchChartOriginValue (b : Fin 4) :
    maximalChartOriginEvaluation K 0 (hBranchChartSections K 0 b) = (hBranchCoefficient b 1 : K) := by
  classical
  let m (q : Fin 6) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (chartNatCoordinates 0 (hBranchChartWeight 0 q))
  have hm (q : Fin 6) : m q = 0 ↔ q = 1 := by
    let E : (Fin 3 →₀ ℕ) ≃ (Fin 3 → ℕ) := Finsupp.equivFunOnFinite
    have hZero : E 0 = 0 := by ext j; rfl
    rw [← E.injective.eq_iff, show E (m q) = _ from E.apply_symm_apply _, hZero]
    exact originCharacterExponent_zero q
  change MvPolynomial.aeval (fun _ : Fin 3 => (0 : K))
    (maximalChartRingEquiv K 0 ((hBranchSection K b).onChart 0)) = _
  rw [hBranchSection_polynomial, MvPolynomial.aeval_zero', Algebra.algebraMap_self_apply, map_sum]
  change (∑ q, MvPolynomial.constantCoeff
    (MvPolynomial.monomial (m q) (hBranchCoefficient b q : K))) = _
  simp only [MvPolynomial.constantCoeff_monomial, hm]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- The specialized branch algebra at that fixed intersection has a
nonzero nilpotent cube root of the first, vanishing branch equation. -/
theorem hBranchFixedIntersectionFiber_nonzero_cubeZero :
    let s := (maximalChartOriginEvaluation K 0).toRingHom ∘ hBranchChartSections K 0
    ∃ r : BranchAlgebra s, r ≠ 0 ∧ r ^ 3 = 0 := by
  let s := (maximalChartOriginEvaluation K 0).toRingHom ∘ hBranchChartSections K 0
  have h₀ : s 0 = 0 := (hBranchChartOriginValue K 0).trans (by norm_num [hBranchCoefficient])
  have h₃ : s 3 = 2 := (hBranchChartOriginValue K 3).trans (by norm_num [hBranchCoefficient])
  let u : Kˣ := Units.mk0 2 (by norm_num)
  let t := Units.map (algebraMap K (BranchAlgebra s)).toMonoidHom u
  let r := branchRadical s u 0
  have hr : r ≠ 0 := by
    intro h
    have h' := congrArg (fun z => branchAlgebraCoordinates s z (branchCoordinateCharacter 0)) h
    change Finsupp.single (branchCoordinateCharacter 0) (↑(u⁻¹) : K) (branchCoordinateCharacter 0) =
      (0 : CoverCharacter →₀ K) (branchCoordinateCharacter 0) at h'
    exact (u⁻¹).ne_zero (by simpa only [Finsupp.single_eq_same, Finsupp.zero_apply] using h')
  have h := branchRadical_cube_mul s u h₃ (0 : Fin 3)
  have hc : r ^ 3 * (t : BranchAlgebra s) = 0 := by
    change r ^ 3 * algebraMap K (BranchAlgebra s) 2 = 0
    simpa only [r, h₀, h₃, show (0 : Fin 3).castSucc = 0 by rfl, map_zero] using h
  refine ⟨r, hr, ?_⟩
  calc
    r ^ 3 = r ^ 3 * ((t : BranchAlgebra s) * (↑(t⁻¹) : BranchAlgebra s)) := by simp
    _ = 0 := by rw [← mul_assoc, hc, zero_mul]

end

end Uniruledness.AbelianCover
