import Uniruledness.AbelianCover.ToricAlgebraicCotangentComplexEvaluation
import Uniruledness.AbelianCover.ToricRegularCovectorCechComparison
import Uniruledness.AbelianCover.ToricVertexMonomialJacobian

/-!
# Equality of ordinary covectors from constant Laurent representatives
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricAnalyticCovectorLogVector_injective (i : MaximalChart) (x : V) (hx : ∀ t, x t ≠ 0) :
    Function.Injective (toricAnalyticCovectorLogVector i x) := by
  intro p q h
  apply ContinuousLinearMap.ext
  intro v
  have hEq (t : Fin 3) : p (Pi.single t 1) = q (Pi.single t 1) := by
    apply mul_left_cancel₀ (hx t)
    unfold toricAnalyticCovectorLogVector at h
    have hh := congrArg (toricAnalyticLogRay (chartFacet i t)) h
    rw [toricAnalyticLogRay_logCoordinates, toricAnalyticLogRay_logCoordinates] at hh
    exact hh
  conv_lhs => rw [pi_eq_sum_univ' v]
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, hEq]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identity of normalized Laurent coefficients on the torus
implies the equality of ordinary complex covectors there. -/
theorem toricRegularCovectorCech_compare_constant (d : InvariantDivisor)
    (i j : MaximalChart) (z : V) (hz : z ∈ torus)
    (v : V → Ω) (pᵢ pⱼ : V → Ω) (C : V)
    (h : toricAnalyticNormalizeFrame d i (fun x => toricAnalyticCovectorLogVector i x (v x)) z =
      C + (toricAnalyticNormalizeFrame d j (fun x => toricAnalyticCovectorLogVector j x (pⱼ x)) z -
        toricAnalyticNormalizeFrame d i (fun x => toricAnalyticCovectorLogVector i x (pᵢ x)) z))
    (ω : ToricCotangentCechSection ℂ {i, j})
    (hConst : ∀ t, sectionOnTorus ℂ d i (cechCommonRays {i, j})
      (toricStandardLogCotangent ℂ (cechCommonRays {i, j}) ω t) = AddMonoidAlgebra.single 0 (C t))
    (e : ChartRing ℂ (cechCommonRays {i, j}) →+* ℂ)
    (hi : cechCommonRays {i, j} ⊆ chartFacets i)
    (he : e.comp (restrictChartRing ℂ hi).toRingHom =
      toricComplexChartEvaluation i (toricMonomialMap (toricVertexChangeExponents 0 i) z)) :
    let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
    v x = toricFaceComplexCovector hi e ω +
      (toricAnalyticTransportCovector d i j pⱼ x - pᵢ x) := by
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  have hx (t : Fin 3) : x t ≠ 0 :=
    toricVertexMonomialChange_ne_zero 0 i (fun k => hz k (Finset.mem_univ k)) t
  let L := toricAnalyticCovectorLogVector i x
  let w := toricAnalyticTransportCovector d i j pⱼ
  let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i))
  let μ := toricLaurentMonomial x m
  have hμ : μ ≠ 0 := by
    unfold μ toricLaurentMonomial
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hx 0)) (zpow_ne_zero _ (hx 1))) (zpow_ne_zero _ (hx 2))
  have hCoords (t : Fin 3) : e (restrictChartRing ℂ hi (chartCoordinateMonomial ℂ i t)) = x t := by
    have hh := DFunLike.congr_fun he (chartCoordinateMonomial ℂ i t)
    change _ = MvPolynomial.aeval x (maximalChartRingEquiv ℂ i (chartCoordinateMonomial ℂ i t)) at hh
    rw [maximalChartRingEquiv_coordinateMonomial, MvPolynomial.aeval_X] at hh
    exact hh
  have hAlg : μ • L (toricFaceComplexCovector hi e ω) = C := by
    funext t
    change μ * L (toricFaceComplexCovector hi e ω) t = C t
    change μ * toricAnalyticCovectorLogVector i x (toricFaceComplexCovector hi e ω) t = C t
    rw [toricFaceComplexCovector_logVector i hi x e hCoords]
    exact toricComplexFaceEvaluation_constant_of_sectionOnTorus d i _ x hx e
      (toricComplexFaceEvaluation_single i hi x hx e he) _ _ (hConst t)
  have hTr := toricAnalyticCovectorLogVector_normalize_transport d i j pⱼ z hz
  rw [← hTr, ← hAlg] at h
  change μ • L (v x) = μ • L (toricFaceComplexCovector hi e ω) + (μ • L (w x) - μ • L (pᵢ x)) at h
  apply toricAnalyticCovectorLogVector_injective i x hx
  apply smul_right_injective V hμ
  change μ • L (v x) = μ • L (toricFaceComplexCovector hi e ω + (w x - pᵢ x))
  have hSub (r s : Ω) : L (r - s) = L r - L s := by
    have hAdd := toricAnalyticCovectorLogVector_add i x (r - s) s
    rw [sub_add_cancel] at hAdd
    exact eq_sub_of_add_eq hAdd.symm
  change μ • L (v x) = μ • toricAnalyticCovectorLogVector i x (toricFaceComplexCovector hi e ω + (w x - pᵢ x))
  rw [toricAnalyticCovectorLogVector_add]
  change μ • L (v x) = μ • (L (toricFaceComplexCovector hi e ω) + L (w x - pᵢ x))
  rw [hSub, smul_add, smul_sub]
  exact h

end

end Uniruledness.AbelianCover
