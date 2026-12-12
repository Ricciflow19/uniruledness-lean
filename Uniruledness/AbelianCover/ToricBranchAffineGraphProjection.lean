import Mathlib.Topology.Algebra.Monoid
import Uniruledness.AbelianCover.ToricBranchTransverseLine

/-!
# The affine branch complement as a family of punctured complex lines
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev B := Fin 2 → ℂ
private abbrev P := MvPolynomial (Fin 2) ℂ

/-- The third-coordinate roots of the four branch equations on
vertex chart two, as polynomials in the other two coordinates. -/
def toricBranchGraphHeightPolynomial : Fin 4 → P :=
  let x := MvPolynomial.X 0
  let y := MvPolynomial.X 1
  ![0, -(x + x * y ^ 2 + y), -(x + 1 + y), -(2 * x + x * y ^ 2 + 3 + 2 * y)]

def toricBranchGraphHeight (v : B) (b : Fin 4) : ℂ :=
  MvPolynomial.aeval v (toricBranchGraphHeightPolynomial b)

theorem toricBranchGraphHeight_continuous : Continuous toricBranchGraphHeight := by
  apply continuous_pi
  intro b
  exact complexPolynomialEvaluation_continuous _

set_option maxHeartbeats 12000000 in
/-- On the affine chart each branch equation is monic linear in the
third coordinate, with its zero given by the height polynomial. -/
theorem toricBranchGraphHeight_affine_branch_value (b : Fin 4) (v : B) (w : ℂ) :
    MvPolynomial.aeval (![v 0, v 1, w] : Fin 3 → ℂ) (hBranchPolynomialSection ℂ 2 b) =
      w - toricBranchGraphHeight v b := by
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (![v 0, v 1, w] : Fin 3 → ℂ)).toRingHom
  change f (maximalChartRingEquiv ℂ 2 ((hBranchSection ℂ b).onChart 2)) = _
  rw [hBranchSection_map_chartValue f]
  have hf (j : Fin 3) : f (MvPolynomial.X j) = (![v 0, v 1, w] : Fin 3 → ℂ) j := MvPolynomial.aeval_X _ _
  simp only [hf]
  fin_cases b <;> simp [hBranchChartValue, hBranchExponentTable, hBranchCoefficient,
    toricBranchGraphHeight, toricBranchGraphHeightPolynomial, Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

theorem toricBranchGraphHeight_mem_complement_iff (v : B) (w : ℂ) :
    toricComplexVertexMap 2 ![v 0, v 1, w] ∈ toricComplexBranchComplement ↔
      ∀ b, w ≠ toricBranchGraphHeight v b := by
  rw [toricComplexBranchComplement_iff_avoids_divisors]
  apply forall_congr'
  intro b
  rw [toricComplexBranchDivisor_chart 2 _ (toricComplexVertexMap_schemePoint 2),
    toricBranchGraphHeight_affine_branch_value, sub_eq_zero]

theorem toricBranchGraphHeight_transverse (b : Fin 4) :
    toricBranchGraphHeight ![0, 1] b = -toricBranchLineOffsets b := by
  fin_cases b <;> norm_num [toricBranchGraphHeight, toricBranchGraphHeightPolynomial, toricBranchLineOffsets]

private def branchPairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 ≠ p.2

/-- The discriminant product that vanishes precisely when two
punctures of the affine fiber coincide. -/
def toricBranchGraphDiscriminant : P := ∏ p ∈ branchPairs,
  (toricBranchGraphHeightPolynomial p.1 - toricBranchGraphHeightPolynomial p.2)

theorem toricBranchGraphDiscriminant_nonzero_iff (v : B) :
    MvPolynomial.aeval v toricBranchGraphDiscriminant ≠ 0 ↔ Function.Injective (toricBranchGraphHeight v) := by
  rw [toricBranchGraphDiscriminant, map_prod, Finset.prod_ne_zero_iff]
  constructor
  · intro h i j hEq
    by_contra hij
    have hN := h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    change MvPolynomial.aeval v (toricBranchGraphHeightPolynomial i) =
      MvPolynomial.aeval v (toricBranchGraphHeightPolynomial j) at hEq
    exact (hN (by rw [map_sub, hEq, sub_self])).elim
  · intro h ij hMem
    rw [map_sub, sub_ne_zero]
    exact fun hEq => (Finset.mem_filter.mp hMem).2 (h hEq)

theorem toricBranchGraphDistinct_dense : Dense {v : B | Function.Injective (toricBranchGraphHeight v)} := by
  have hEq : {v : B | Function.Injective (toricBranchGraphHeight v)} =
      {v : B | MvPolynomial.aeval v toricBranchGraphDiscriminant ≠ 0} := by
    ext v
    exact (toricBranchGraphDiscriminant_nonzero_iff v).symm
  rw [hEq]
  apply complexPolynomial_nonvanishing_dense
  refine ⟨![0, 1], (toricBranchGraphDiscriminant_nonzero_iff _).mpr ?_⟩
  intro a b h
  rw [toricBranchGraphHeight_transverse, toricBranchGraphHeight_transverse] at h
  exact toricBranchLineOffsets_injective (neg_injective h)

/-- The affine family of punctured fibers has a continuous section
above the positive real radius containing every puncture of the fiber. -/
def toricBranchGraphSection : C(B, {p : B × ℂ // ∀ i, p.2 ≠ toricBranchGraphHeight p.1 i}) where
  toFun v := ⟨(v, ((∑ j, ‖toricBranchGraphHeight v j‖) + 1 : ℝ)), by
    intro i h
    have hle : ‖toricBranchGraphHeight v i‖ ≤ ∑ j, ‖toricBranchGraphHeight v j‖ :=
      Finset.single_le_sum (f := fun j => ‖toricBranchGraphHeight v j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hPos : 0 ≤ (∑ j, ‖toricBranchGraphHeight v j‖) + 1 := by linarith [norm_nonneg (toricBranchGraphHeight v i)]
    have hN := congrArg (fun z : ℂ => ‖z‖) h
    rw [Complex.norm_of_nonneg hPos] at hN
    linarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_id.prodMk
    apply Complex.continuous_ofReal.comp
    exact (continuous_finsetSum Finset.univ (fun j _ =>
      ((continuous_apply j).comp toricBranchGraphHeight_continuous).norm)).add continuous_const

end

end Uniruledness.AbelianCover
