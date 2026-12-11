import Uniruledness.AbelianCover.ExplicitBranchComplexSolutionOpenCharts

/-!
# Holomorphic local coordinates on transverse cubic models
-/

namespace Uniruledness.AbelianCover

open Filter Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each actual transverse cubic solution is parametrized by holomorphic
maps in the ambient affine coordinates, with the base projection in mixed
cubic form. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_analyticLocalMaps
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (z : V)
      (decode : V → V × V) (encode : V × V → V),
      decode z = p.val ∧ encode p.val = z ∧ AnalyticAt ℂ decode z ∧ AnalyticAt ℂ encode p.val ∧
      (∀ᶠ v in 𝓝 z, ∃ q : C.complexPolynomialSolutions, q.val = decode v ∧ encode q.val = v) ∧
      (∀ᶠ q in 𝓝 p, decode (encode q.val) = q.val) ∧
      ∀ᶠ v in 𝓝 z, e (decode v).1 = mixedCubicBaseCoordinates B v := by
  let a := p.val.1
  let u := p.val.2
  let d (z : V) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))
  let s (j : Fin 3) (z : V) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm j.castSucc))
  obtain ⟨B, r, e, hB, hR, hSource, hE, hAna, hInv⟩ :=
    hBranchPolynomialSections_has_analyticCoordinates_with_inverse_for_permutation i a C.perm
  have he (j : Fin 3) (hj : j ∈ B) (v : V) : e v j = s j v := by
    rw [congrFun (congrFun hE v) j, hR j hj]
  have hSol : cubicChartSolution d s (a, u) := p.property.2
  have hOff (j : Fin 3) (hj : j ∉ B) : u j ≠ 0 := by
    intro hZ
    have hNum : s j a ≠ 0 := fun h => hj ((hB j).mpr h)
    have hPow : u j ^ 3 ≠ 0 := (hSol.2 j).symm ▸ div_ne_zero hNum hSol.1
    exact hPow (by simp [hZ])
  obtain ⟨z, decode, encode, hDec, hEnc, _, _, hRight, hLeft, hBase, hEA, hDA⟩ :=
    cubicChartSolution_has_analyticLocalCoordinateMaps d s B e a u hSource
      (complexPolynomial_analyticAt _ a) (fun j => complexPolynomial_analyticAt _ a) he hSol hOff
  have hDecAna : AnalyticAt ℂ decode z := hDA hInv
  have hEncAna : AnalyticAt ℂ encode p.val := hEA hAna
  have hDom : ∀ᶠ v in 𝓝 z, (decode v).1 ∈ C.complexBaseDomain := by
    have hA : (decode z).1 ∈ C.complexBaseDomain := by rw [hDec]; exact p.property.1
    exact (continuous_fst.continuousAt.comp hDecAna.continuousAt).eventually
      (C.isOpen_complexBaseDomain.eventually_mem hA)
  refine ⟨B, e, z, decode, encode, hDec, hEnc, hDecAna, hEncAna, ?_, ?_, hBase⟩
  · filter_upwards [hRight, hDom] with v hv hV
    exact ⟨⟨decode v, hV, hv.1⟩, rfl, hv.2⟩
  · have hP : Tendsto (Subtype.val : C.complexPolynomialSolutions → V × V) (𝓝 p) (𝓝 p.val) :=
      continuous_subtype_val.continuousAt
    exact (hP.eventually hLeft).mono (fun q h => h q.property.2)

end

end Uniruledness.AbelianCover
