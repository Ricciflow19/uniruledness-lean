import Uniruledness.AbelianCover.MixedCubicEncodingFactor
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas

/-!
# The local units relating radical ratios and cubic coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxHeartbeats 9200000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- The active radical rescaling factor is a holomorphic unit at the
branch point. Its cube is the nonzero denominator branch equation. -/
theorem NormalizationComplexAnalyticChart.activeEncodingFactor_cubeAt
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V)
    (hScale : MixedCubicEncodeEquivariant B A.encode) {x : V} (hx : x ∈ A.chart.target)
    (hBranch : ∀ j ∈ B, ∀ y, e y j = MvPolynomial.aeval y
      (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)))
    (hProj : ∀ᶠ v in 𝓝 x, e (A.decode v).1 = mixedCubicBaseCoordinates B v)
    (hEq : ∀ v ∈ A.chart.target,
      cubicChartSolution
        (fun z => MvPolynomial.aeval z (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)))
        (fun j z => MvPolynomial.aeval z (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)))
        (A.decode v)) {j : Fin 3} (hj : j ∈ B) :
    let p := (A.decode x).1
    AnalyticAt ℂ (mixedCubicEncodingFactor A.encode j) p ∧
      mixedCubicEncodingFactor A.encode j p ^ 3 =
        MvPolynomial.aeval p (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)) ∧
      mixedCubicEncodingFactor A.encode j p ≠ 0 := by
  let P (v : V) := (A.decode v).1
  let D (v : V) := MvPolynomial.aeval (P v) (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3))
  let u := mixedCubicEncodingFactor A.encode j
  have hu : AnalyticAt ℂ u (P x) := mixedCubicEncodingFactor_analyticAt hScale hj (A.encode_analytic x hx)
  have hP : AnalyticAt ℂ P x := analyticAt_fst.comp (A.decode_analytic x hx)
  have hD : ContinuousAt D x :=
    ((complexPolynomial_analyticAt (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3))
      (P x)).comp hP).continuousAt
  have hTarget : ∀ᶠ v in 𝓝 x, v ∈ A.chart.target ∧
      e (A.decode v).1 = mixedCubicBaseCoordinates B v :=
    (A.chart.open_target.eventually_mem hx).and hProj
  obtain ⟨O, hO, hOpen, hxO⟩ := _root_.mem_nhds_iff.mp hTarget
  let T : Set V := {v | v j ≠ 0}
  have hT : Dense T := (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval j)
  have hClose : x ∈ closure (O ∩ T) := by
    rw [mem_closure_iff]
    intro N hN hxN
    obtain ⟨v, hv, hvT⟩ := hT.inter_open_nonempty _ (hN.inter hOpen) ⟨x, hxN, hxO⟩
    exact ⟨v, hv.1, ⟨hv.2, hvT⟩⟩
  have hF : ContinuousAt (fun v => u (P v) ^ 3 - D v) x :=
    ((hu.continuousAt.comp hP.continuousAt).pow 3).sub hD
  have hFZero (v : V) (hv : v ∈ O ∩ T) : u (P v) ^ 3 - D v = 0 := by
    obtain ⟨hvT, hproj⟩ := hO hv.1
    have hEncode : v j = (A.decode v).2 j * u (P v) := by
      calc
        v j = A.encode (A.decode v) j := congrFun (A.encode_decode v hvT).symm j
        _ = _ := mixedCubicEncodeEquivariant_active_eq hScale hj (A.decode v).1 (A.decode v).2
    have hr : (A.decode v).2 j ≠ 0 := by
      intro hr
      exact hv.2 (by rw [hEncode, hr, zero_mul])
    have he := congrFun hproj j
    rw [hBranch j hj] at he
    have hNumerator : MvPolynomial.aeval (P v) (hBranchPolynomialSection ℂ A.baseIndex
        (A.radicalOrder j.castSucc)) = v j ^ 3 := by
      simpa only [P, mixedCubicBaseCoordinates, hj, ite_true] using he
    have hCube : (A.decode v).2 j ^ 3 * D v = v j ^ 3 := by
      rw [← hNumerator]
      exact (eq_div_iff (hEq v hvT).1).mp ((hEq v hvT).2 j)
    apply sub_eq_zero.mpr
    apply mul_left_cancel₀ (pow_ne_zero 3 hr)
    rw [hCube, hEncode, mul_pow]
  have heq := hF.continuousWithinAt.eq_const_of_mem_closure hClose hFZero
  have hCube := sub_eq_zero.mp heq
  refine ⟨hu, hCube, ?_⟩
  intro hZero
  apply (show D x ≠ 0 from (hEq x hx).1)
  change u (P x) = 0 at hZero
  rw [← hCube, hZero, zero_pow (by decide : (3 : ℕ) ≠ 0)]

end

end Uniruledness.AbelianCover
