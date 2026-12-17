import Uniruledness.AbelianCover.ToricVertexMonomialJacobian
import Uniruledness.AbelianCover.ToricCanonicalChartDeterminant
import Uniruledness.AbelianCover.ComplexPolynomialComplement

/-!
# The analytic Jacobian realizes the canonical Cartier transition
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set Uniruledness.AppendixA
open scoped BigOperators Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev canonicalBoundary : InvariantDivisor := fun _ => -1

/-- The canonical Cartier unit on the common affine toric face. -/
def toricCanonicalCartierOverlapUnit (i j : MaximalChart) : (ChartRing ℂ (chartOverlap i j))ˣ :=
  divisorTransition ℂ canonicalBoundary Finset.inter_subset_left Finset.inter_subset_right

private theorem toricComplexChartEvaluation_canonicalMonomial (i : MaximalChart) (z : V) :
    toricComplexChartEvaluation i z (toricCanonicalChartMonomial ℂ i) = ∏ b, z b := by
  rw [toricCanonicalChartMonomial_eq_product, map_prod]
  apply Finset.prod_congr rfl
  intro b _
  change MvPolynomial.aeval z (maximalChartRingEquiv ℂ i (chartCoordinateMonomial ℂ i b)) = _
  rw [maximalChartRingEquiv_coordinateMonomial, MvPolynomial.aeval_X]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the algebraic canonical Cartier transition gives
the ratio of the products of ordinary vertex coordinates. -/
theorem toricCanonicalCartierOverlapUnit_mul_coordinateProduct (i j : MaximalChart) (z w : V)
    (e : ChartRing ℂ (chartOverlap i j) →+* ℂ)
    (h₁ : e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z)
    (h₂ : e.comp (restrictChartRing ℂ Finset.inter_subset_right).toRingHom = toricComplexChartEvaluation j w) :
    (∏ b, w b) = (e (toricCanonicalCartierOverlapUnit i j)) * ∏ b, z b := by
  have hA := DFunLike.congr_fun h₁ (toricCanonicalChartMonomial ℂ i)
  have hB := DFunLike.congr_fun h₂ (toricCanonicalChartMonomial ℂ j)
  change e (restrictChartRing ℂ Finset.inter_subset_left (toricCanonicalChartMonomial ℂ i)) =
    toricComplexChartEvaluation i z (toricCanonicalChartMonomial ℂ i) at hA
  change e (restrictChartRing ℂ Finset.inter_subset_right (toricCanonicalChartMonomial ℂ j)) =
    toricComplexChartEvaluation j w (toricCanonicalChartMonomial ℂ j) at hB
  rw [toricComplexChartEvaluation_canonicalMonomial] at hA hB
  have hC := congrArg e (toricCanonicalChartMonomial_transition ℂ
    (i := i) (j := j) Finset.inter_subset_left Finset.inter_subset_right)
  rw [map_mul, hA, hB] at hC
  exact hC

set_option maxRecDepth 3072 in
/-- Every integral transition matrix of the explicit toric atlas
has determinant (1) or (-1). -/
theorem toricVertexChangeExponents_det_eq_one_or_neg_one (i j : MaximalChart) :
    (toricVertexChangeExponents i j).det = 1 ∨ (toricVertexChangeExponents i j).det = -1 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem toricCoordinateTorus_dense : Dense {z : V | ∀ k, z k ≠ 0} := by
  let p : MvPolynomial (Fin 3) ℂ := ∏ k, MvPolynomial.X k
  have hNonempty : {z : V | MvPolynomial.aeval z p ≠ 0}.Nonempty := ⟨fun _ => 1, by simp [p, map_prod]⟩
  have hDense := complexPolynomial_nonvanishing_dense p hNonempty
  convert hDense using 1
  ext z
  simp only [Set.mem_setOf_eq, p, map_prod, MvPolynomial.aeval_X, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual analytic chart transition determinant is the canonical
Cartier unit times the determinant of the integral monomial matrix,
including on the toric boundary. -/
theorem toricComplexVertexChart_jacobian_eq_canonicalCartierUnit (i j : MaximalChart) :
    let T := (toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)
    ∃ F : V → ℂ, ∀ z ∈ T.source,
      AnalyticAt ℂ F z ∧ F z ≠ 0 ∧
      (complexChartTransitionMatrix T z).det = ((toricVertexChangeExponents i j).det : ℂ) * F z ∧
      ∃ e : ChartRing ℂ (chartOverlap i j) →+* ℂ,
        e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z ∧
        e.comp (restrictChartRing ℂ Finset.inter_subset_right).toRingHom = toricComplexChartEvaluation j (T z) ∧
        F z = e (toricCanonicalCartierOverlapUnit i j) := by
  let T := (toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)
  let k : ℂ := (toricVertexChangeExponents i j).det
  obtain ⟨F, hF⟩ := toricComplexVertexMap_exists_analytic_overlapFunction i j (toricCanonicalCartierOverlapUnit i j)
  have hEval (z : V) (hz : z ∈ T.source) :
      ∃ e : ChartRing ℂ (chartOverlap i j) →+* ℂ,
        e.comp (restrictChartRing ℂ Finset.inter_subset_left).toRingHom = toricComplexChartEvaluation i z ∧
        e.comp (restrictChartRing ℂ Finset.inter_subset_right).toRingHom = toricComplexChartEvaluation j (T z) := by
    apply toricComplexVertexMap_exists_overlapEvaluation i j z (T z)
    exact ((toricComplexVertexChart j).left_inv hz.2).symm
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨e, h₁, h₂⟩ := hEval z hz
  obtain ⟨hAna, hVal⟩ := hF z e h₁
  have hNonzero : F z ≠ 0 := by
    rw [hVal]
    exact ((toricCanonicalCartierOverlapUnit i j).isUnit.map e).ne_zero
  refine ⟨hAna, hNonzero, ?_, e, h₁, h₂, hVal⟩
  let U := {y : V | ∀ b, y b ≠ 0}
  haveI : NeBot (𝓝[U] z) := mem_closure_iff_nhdsWithin_neBot.mp (toricCoordinateTorus_dense z)
  have hT : AnalyticAt ℂ T z := toricComplexVertexChart_transition_analyticAt i j z hz
  let f (y : V) := (complexChartTransitionMatrix T y).det
  let g (y : V) := k * F y
  have hf : ContinuousAt f z := (complexChartTransitionMatrix_det_analyticAt hT).continuousAt
  have hg : ContinuousAt g z := continuousAt_const.mul hAna.continuousAt
  have hNear : f =ᶠ[𝓝[U] z] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (T.open_source.eventually_mem hz), self_mem_nhdsWithin] with y hy hU
    obtain ⟨ey, h₁y, h₂y⟩ := hEval y hy
    have hCoord := toricCanonicalCartierOverlapUnit_mul_coordinateProduct i j y (T y) ey h₁y h₂y
    have hJy := toricComplexVertexChart_transition_jacobian_det_of_torus i j y hU hy
    have hProd : (∏ b, y b) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun b _ => hU b)
    change (complexChartTransitionMatrix T y).det = k * F y
    rw [hJy, hCoord, (hF y ey h₁y).2]
    rw [← mul_assoc, mul_div_cancel_right₀ _ hProd]
  exact tendsto_nhds_unique_of_eventuallyEq hf.continuousWithinAt hg.continuousWithinAt hNear

end

end Uniruledness.AbelianCover
