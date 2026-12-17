import Uniruledness.AbelianCover.ExplicitBranchComplexSolutionOpenCharts

/-!
# Holomorphic local coordinates on transverse cubic models
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each actual transverse cubic solution is parametrized by holomorphic
maps in the ambient affine coordinates, with the base projection in mixed
cubic form. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_analyticLocalMaps_with_branchEquations_and_diagonalEncoding
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (z : V)
      (decode : V → V × V) (encode : V × V → V),
      decode z = p.val ∧ encode p.val = z ∧ AnalyticAt ℂ decode z ∧ AnalyticAt ℂ encode p.val ∧
      (∀ᶠ v in 𝓝 z, ∃ q : C.complexPolynomialSolutions, q.val = decode v ∧ encode q.val = v) ∧
      (∀ᶠ q in 𝓝 p, decode (encode q.val) = q.val) ∧
      (p.val.1 ∈ e.source ∧ AnalyticAt ℂ e p.val.1 ∧ AnalyticAt ℂ e.symm (e p.val.1)) ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p.val.1
        (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) = 0) ∧
      MvPolynomial.aeval p.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 ∧
      (∀ j ∈ B, ∀ x, e x j = MvPolynomial.aeval x (hBranchPolynomialSection ℂ i (C.perm j.castSucc))) ∧
      (∀ᶠ v in 𝓝 z, e (decode v).1 = mixedCubicBaseCoordinates B v) ∧
      MixedCubicEncodeEquivariant B encode := by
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
  obtain ⟨z, decode, encode, hDec, hEnc, _, _, hRight, hLeft, hBase, hEA, hDA, hScale⟩ :=
    cubicChartSolution_has_analyticLocalCoordinateMaps_with_diagonalEncoding d s B e a u hSource
      (complexPolynomial_analyticAt _ a) (fun j => complexPolynomial_analyticAt _ a) he hSol hOff
  have hDecAna : AnalyticAt ℂ decode z := hDA hInv
  have hEncAna : AnalyticAt ℂ encode p.val := hEA hAna
  have hDom : ∀ᶠ v in 𝓝 z, (decode v).1 ∈ C.complexBaseDomain := by
    have hA : (decode z).1 ∈ C.complexBaseDomain := by rw [hDec]; exact p.property.1
    exact (continuous_fst.continuousAt.comp hDecAna.continuousAt).eventually
      (C.isOpen_complexBaseDomain.eventually_mem hA)
  refine ⟨B, e, z, decode, encode, hDec, hEnc, hDecAna, hEncAna, ?_, ?_,
    ⟨hSource, hAna, hInv⟩, hB, hSol.1, he, hBase, hScale⟩
  · filter_upwards [hRight, hDom] with v hv hV
    exact ⟨⟨decode v, hV, hv.1⟩, rfl, hv.2⟩
  · have hP : Tendsto (Subtype.val : C.complexPolynomialSolutions → V × V) (𝓝 p) (𝓝 p.val) :=
      continuous_subtype_val.continuousAt
    exact (hP.eventually hLeft).mono (fun q h => h q.property.2)

/-- The analytic solution maps exhibit the equations of the ramified coordinates. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_analyticLocalMaps_with_branchEquations
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (z : V)
      (decode : V → V × V) (encode : V × V → V),
      decode z = p.val ∧ encode p.val = z ∧ AnalyticAt ℂ decode z ∧ AnalyticAt ℂ encode p.val ∧
      (∀ᶠ v in 𝓝 z, ∃ q : C.complexPolynomialSolutions, q.val = decode v ∧ encode q.val = v) ∧
      (∀ᶠ q in 𝓝 p, decode (encode q.val) = q.val) ∧
      (p.val.1 ∈ e.source ∧ AnalyticAt ℂ e p.val.1 ∧ AnalyticAt ℂ e.symm (e p.val.1)) ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p.val.1
        (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) = 0) ∧
      MvPolynomial.aeval p.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 ∧
      (∀ j ∈ B, ∀ x, e x j = MvPolynomial.aeval x (hBranchPolynomialSection ℂ i (C.perm j.castSucc))) ∧
      ∀ᶠ v in 𝓝 z, e (decode v).1 = mixedCubicBaseCoordinates B v := by
  obtain ⟨B, e, z, decode, encode, hDec, hEnc, hDA, hEA, hRight, hLeft,
    hE, hVanishing, hPivot, hBranch, hBase, _⟩ :=
    C.complexPolynomialSolutions_has_analyticLocalMaps_with_branchEquations_and_diagonalEncoding p
  exact ⟨B, e, z, decode, encode, hDec, hEnc, hDA, hEA, hRight, hLeft,
    hE, hVanishing, hPivot, hBranch, hBase⟩

/-- Each actual transverse cubic solution is parametrized by holomorphic
local maps with the base projection in mixed cubic form. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_analyticLocalMaps
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (z : V)
      (decode : V → V × V) (encode : V × V → V),
      decode z = p.val ∧ encode p.val = z ∧ AnalyticAt ℂ decode z ∧ AnalyticAt ℂ encode p.val ∧
      (∀ᶠ v in 𝓝 z, ∃ q : C.complexPolynomialSolutions, q.val = decode v ∧ encode q.val = v) ∧
      (∀ᶠ q in 𝓝 p, decode (encode q.val) = q.val) ∧
      ∀ᶠ v in 𝓝 z, e (decode v).1 = mixedCubicBaseCoordinates B v := by
  obtain ⟨B, e, z, decode, encode, hDec, hEnc, hDA, hEA, hRight, hLeft, _, _, _, _, hBase⟩ :=
    C.complexPolynomialSolutions_has_analyticLocalMaps_with_branchEquations p
  exact ⟨B, e, z, decode, encode, hDec, hEnc, hDA, hEA, hRight, hLeft, hBase⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic solution chart realizes the base projection in mixed
cubic coordinates on a neighborhood of the chart center. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_analyticOpenChart_with_baseProjection_and_diagonalEncoding
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V)
      (chart : OpenPartialHomeomorph C.complexPolynomialSolutions V) (encode : V × V → V),
      p ∈ chart.source ∧
      (∀ q ∈ chart.source, chart q = encode q.val ∧ AnalyticAt ℂ encode q.val) ∧
      (∀ v ∈ chart.target, AnalyticAt ℂ (fun w => (chart.symm w).val) v) ∧
      (p.val.1 ∈ e.source ∧ AnalyticAt ℂ e p.val.1 ∧ AnalyticAt ℂ e.symm (e p.val.1)) ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p.val.1
        (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) = 0) ∧
      MvPolynomial.aeval p.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 ∧
      (∀ j ∈ B, ∀ x, e x j = MvPolynomial.aeval x (hBranchPolynomialSection ℂ i (C.perm j.castSucc))) ∧
      (∀ᶠ v in 𝓝 (chart p), e (chart.symm v).val.1 = mixedCubicBaseCoordinates B v) ∧
      MixedCubicEncodeEquivariant B encode := by
  classical
  obtain ⟨B, e, z, decode, encode, hDec, hEnc, hDA, hEA, hRight, hLeft,
    hE, hVanishing, hPivot, hBranch, hBase, hScale⟩ :=
    C.complexPolynomialSolutions_has_analyticLocalMaps_with_branchEquations_and_diagonalEncoding p
  let f (q : C.complexPolynomialSolutions) := encode q.val
  let g (v : V) : C.complexPolynomialSolutions :=
    if h : ∃ q : C.complexPolynomialSolutions, q.val = decode v then h.choose else p
  have hVal (v : V) (h : ∃ q : C.complexPolynomialSolutions, q.val = decode v) :
      (g v).val = decode v := by
    change (if h' : ∃ q : C.complexPolynomialSolutions, q.val = decode v then h'.choose else p).val = decode v
    rw [dif_pos h]
    exact h.choose_spec
  have hG : g z = p := Subtype.ext ((hVal z ⟨p, hDec.symm⟩).trans hDec)
  have hSub : Tendsto (Subtype.val : C.complexPolynomialSolutions → V × V) (𝓝 p) (𝓝 p.val) :=
    continuous_subtype_val.continuousAt
  have hNearF : ∀ᶠ q in 𝓝 p, ContinuousAt f q ∧ g (f q) = q ∧ AnalyticAt ℂ encode q.val := by
    filter_upwards [hSub.eventually hEA.eventually_analyticAt, hLeft] with q hAna hInv
    refine ⟨hAna.continuousAt.comp continuous_subtype_val.continuousAt, Subtype.ext ?_, hAna⟩
    exact (hVal (f q) ⟨q, hInv.symm⟩).trans hInv
  obtain ⟨U, hU, hOpen, hZ⟩ := mem_nhds_iff.mp (hDA.eventually_analyticAt.and hRight)
  have hGVal (v : V) (hv : v ∈ U) : (g v).val = decode v := by
    obtain ⟨q, hq, _⟩ := (hU hv).2
    exact hVal v ⟨q, hq⟩
  have hNearG : ∀ᶠ v in 𝓝 z, ContinuousAt g v ∧ f (g v) = v ∧
      ((g v).val = decode v ∧ AnalyticAt ℂ decode v) := by
    filter_upwards [hOpen.eventually_mem hZ] with v hv
    have hAna := (hU hv).1
    have hEq : (fun w => (g w).val) =ᶠ[𝓝 v] decode :=
      (hOpen.eventually_mem hv).mono fun w hw => hGVal w hw
    have hCont : ContinuousAt (fun w => (g w).val) v := hAna.continuousAt.congr_of_eventuallyEq hEq
    obtain ⟨q, hq, hV⟩ := (hU hv).2
    refine ⟨(tendsto_subtype_rng (f := g)).mpr hCont, ?_, hGVal v hv, hAna⟩
    exact (congrArg encode ((hGVal v hv).trans hq.symm)).trans hV
  obtain ⟨chart, hp, _, hF, hInv, hSource, hTarget⟩ :=
    openChart_of_eventually_inverse_on (f := f) (g := g) (x := p) (y := z) hEnc hG hNearF hNearG
  refine ⟨B, e, chart, encode, hp, fun q hq => ⟨congrFun hF q, hSource q hq⟩, ?_,
    hE, hVanishing, hPivot, hBranch, ?_, hScale⟩
  · intro v hv
    have hEq : (fun w => (chart.symm w).val) =ᶠ[𝓝 v] decode := by
      filter_upwards [chart.open_target.eventually_mem hv] with w hw
      rw [congrFun hInv w, (hTarget w hw).1]
    exact (hTarget v hv).2.congr hEq.symm
  · have hpEq : chart p = z := (congrFun hF p).trans hEnc
    rw [hpEq]
    have hz : z ∈ chart.target := hpEq ▸ chart.map_source hp
    filter_upwards [chart.open_target.eventually_mem hz, hBase] with v hv hV
    rw [congrFun hInv v, (hTarget v hv).1]
    exact hV

/-- The analytic solution chart realizes the mixed cubic projection. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_analyticOpenChart_with_baseProjection
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V)
      (chart : OpenPartialHomeomorph C.complexPolynomialSolutions V) (encode : V × V → V),
      p ∈ chart.source ∧
      (∀ q ∈ chart.source, chart q = encode q.val ∧ AnalyticAt ℂ encode q.val) ∧
      (∀ v ∈ chart.target, AnalyticAt ℂ (fun w => (chart.symm w).val) v) ∧
      (p.val.1 ∈ e.source ∧ AnalyticAt ℂ e p.val.1 ∧ AnalyticAt ℂ e.symm (e p.val.1)) ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p.val.1
        (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) = 0) ∧
      MvPolynomial.aeval p.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 ∧
      (∀ j ∈ B, ∀ x, e x j = MvPolynomial.aeval x (hBranchPolynomialSection ℂ i (C.perm j.castSucc))) ∧
      ∀ᶠ v in 𝓝 (chart p), e (chart.symm v).val.1 = mixedCubicBaseCoordinates B v := by
  obtain ⟨B, e, chart, encode, hp, hEnc, hDec, hE, hVanishing, hPivot, hBranch, hBase, _⟩ :=
    C.complexPolynomialSolutions_has_analyticOpenChart_with_baseProjection_and_diagonalEncoding p
  exact ⟨B, e, chart, encode, hp, hEnc, hDec, hE, hVanishing, hPivot, hBranch, hBase⟩

/-- On an open solution chart, the forward map extends analytically to
the ambient product, and the inverse is analytic in ambient coordinates. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_analyticOpenChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (chart : OpenPartialHomeomorph C.complexPolynomialSolutions V) (encode : V × V → V),
      p ∈ chart.source ∧
      (∀ q ∈ chart.source, chart q = encode q.val ∧ AnalyticAt ℂ encode q.val) ∧
      (∀ v ∈ chart.target, AnalyticAt ℂ (fun w => (chart.symm w).val) v) := by
  obtain ⟨_, _, chart, encode, hp, hEncode, hDecode, _, _, _, _, _⟩ :=
    C.complexPolynomialSolutions_has_analyticOpenChart_with_baseProjection p
  exact ⟨chart, encode, hp, hEncode, hDecode⟩

end

end Uniruledness.AbelianCover
