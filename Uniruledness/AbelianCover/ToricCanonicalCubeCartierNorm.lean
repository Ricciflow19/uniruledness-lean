import Uniruledness.AbelianCover.ToricCanonicalCartierJacobian
import Uniruledness.AbelianCover.CanonicalCubeRationalFrames

/-!
# The Hermitian transition norm for the canonical cube correction
-/

namespace Uniruledness.AbelianCover

open Matrix Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The Cartier unit for the algebraic canonical cube correction on the common face. -/
def toricCanonicalCubeCartierOverlapUnit (i j : MaximalChart) : (ChartRing ℂ (chartOverlap i j))ˣ :=
  divisorTransition ℂ canonicalCubeBaseDivisor Finset.inter_subset_left Finset.inter_subset_right

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube correction has a third power of the canonical
unit and an eighth power of the branch unit. -/
theorem toricCanonicalCubeCartierOverlapUnit_eq (i j : MaximalChart) :
    toricCanonicalCubeCartierOverlapUnit i j =
      toricCanonicalCartierOverlapUnit i j ^ 3 * toricBranchCartierOverlapUnit i j ^ 8 := by
  unfold toricCanonicalCubeCartierOverlapUnit canonicalCubeBaseDivisor
    toricCanonicalCartierOverlapUnit toricBranchCartierOverlapUnit
  rw [divisorTransition_add, divisorTransition_nsmul, divisorTransition_nsmul]

/-- The analytic transition of the algebraic line representing
the canonical cube correction, in the Hermitian density convention. -/
def toricComplexCanonicalCubeCartierFrameChange (i j : MaximalChart) (z : V) : ℂ :=
  ((toricComplexVertexMap_exists_analytic_overlapFunction i j (toricCanonicalCubeCartierOverlapUnit i j)).choose z)⁻¹

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic Cartier frame change is nonzero and equals the
inverse of the algebraic change in the chosen Hermitian convention. -/
theorem toricComplexCanonicalCubeCartierFrameChange_eq_evaluation (i j : MaximalChart) (z : V)
    (e : ChartRing ℂ (chartOverlap i j) →+* ℂ)
    (he : e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z) :
    AnalyticAt ℂ (toricComplexCanonicalCubeCartierFrameChange i j) z ∧
      toricComplexCanonicalCubeCartierFrameChange i j z = (e (toricCanonicalCubeCartierOverlapUnit i j))⁻¹ := by
  obtain ⟨hA, hE⟩ := (toricComplexVertexMap_exists_analytic_overlapFunction i j
    (toricCanonicalCubeCartierOverlapUnit i j)).choose_spec z e he
  have h₀ : (e (toricCanonicalCubeCartierOverlapUnit i j)) ≠ 0 :=
    ((toricCanonicalCubeCartierOverlapUnit i j).isUnit.map e).ne_zero
  exact ⟨hA.inv (hE.symm ▸ h₀), congrArg Inv.inv hE⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The branch-corrected analytic determinant transition and the
algebraic canonical cube transition have the same Hermitian norm. -/
theorem toricComplexCanonicalCubeCartierFrameChange_normSq (i j : MaximalChart) (z : V)
    (hz : z ∈ ((toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)).source) :
    let T := (toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)
    Complex.normSq (((complexChartTransitionMatrix T z).det⁻¹) ^ 3 *
      ((toricComplexBranchFrameChange i j z)⁻¹) ^ 8) =
      Complex.normSq (toricComplexCanonicalCubeCartierFrameChange i j z) := by
  let T := (toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)
  let k : ℂ := (toricVertexChangeExponents i j).det
  obtain ⟨F, hF⟩ := toricComplexVertexChart_jacobian_eq_canonicalCartierUnit i j
  obtain ⟨_, _, hDet, e, he, _, hVal⟩ := hF z hz
  change (complexChartTransitionMatrix T z).det = k * F z at hDet
  have hm := (toricComplexBranchFrameChange_eq_evaluation i j z e he).2
  have hC := (toricComplexCanonicalCubeCartierFrameChange_eq_evaluation i j z e he).2
  have hProd : e (toricCanonicalCubeCartierOverlapUnit i j) =
      e (toricCanonicalCartierOverlapUnit i j) ^ 3 * e (toricBranchCartierOverlapUnit i j) ^ 8 := by
    rw [toricCanonicalCubeCartierOverlapUnit_eq, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, map_mul, map_pow, map_pow]
  have hk : Complex.normSq k = 1 := by
    rcases toricVertexChangeExponents_det_eq_one_or_neg_one i j with h | h <;> simp [k, h]
  have hEq : ((complexChartTransitionMatrix T z).det⁻¹) ^ 3 *
      ((toricComplexBranchFrameChange i j z)⁻¹) ^ 8 =
        (k⁻¹) ^ 3 * toricComplexCanonicalCubeCartierFrameChange i j z := by
    simp only [hDet, hVal, hm, hC, hProd, _root_.mul_inv_rev, mul_pow, ← inv_pow]
    ring
  change Complex.normSq (((complexChartTransitionMatrix T z).det⁻¹) ^ 3 *
    ((toricComplexBranchFrameChange i j z)⁻¹) ^ 8) = _
  rw [hEq, map_mul, map_pow, map_inv₀, hk, inv_one, one_pow, one_mul]

end

end Uniruledness.AbelianCover
