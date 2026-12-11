import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Uniruledness.AbelianCover.AnalyticMixedCubicOpenChart
import Uniruledness.AbelianCover.ExplicitBranchComplexSolutionEquiv
import Uniruledness.AbelianCover.ExplicitBranchSolutionCoordinates

/-!
# Open charts on the actual cubic model over its complex base domain
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Filter Set Topology Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance solutionOpenBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance solutionOpenBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit polynomial solution space over a transverse chart
domain is covered by open charts with three complex coordinates. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_openChart_with_active_equations
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V)
      (chart : OpenPartialHomeomorph C.complexPolynomialSolutions V),
      p ∈ chart.source ∧ p.val.1 ∈ e.source ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p.val.1 (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) = 0) ∧
      (∀ j ∈ B, ∀ z, e z j = MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm j.castSucc))) ∧
      ∀ᶠ v in 𝓝 (chart p), e (chart.symm v).val.1 = mixedCubicBaseCoordinates B v := by
  let a := p.val.1
  let u := p.val.2
  let d (z : V) := MvPolynomial.aeval z (hBranchPolynomialSection ℂ i (C.perm 3))
  let s (j : Fin 3) (z : V) := MvPolynomial.aeval z
    (hBranchPolynomialSection ℂ i (C.perm j.castSucc))
  let S := complexCubicSolutionSpace d s
  let P : S := ⟨p.val, p.property.2⟩
  obtain ⟨B, r, e, hB, hR, hSource, hE⟩ :=
    hBranchPolynomialSections_has_analyticCoordinates_for_permutation i a C.perm
  have he (j : Fin 3) (hj : j ∈ B) (v : V) : e v j = s j v := by
    rw [congrFun (congrFun hE v) j, hR j hj]
  have hSol : cubicChartSolution d s (a, u) := p.property.2
  have hOff (j : Fin 3) (hj : j ∉ B) : u j ≠ 0 := by
    intro h
    apply hj
    apply (hB j).mpr
    have hp := (eq_div_iff hSol.1).mp (hSol.2 j)
    change u j ^ 3 * d a = s j a at hp
    rw [h] at hp
    change s j a = 0
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] using hp.symm
  obtain ⟨g, hg, hProj⟩ := complexCubicSolutionSpace_has_openChart_with_baseProjection d s B e P hSource
    (complexPolynomialEvaluation_analyticAt _ a) (fun j => complexPolynomialEvaluation_analyticAt _ a)
    he hOff
  let U : Set S := {w | w.val.1 ∈ C.complexBaseDomain}
  have hOpen : IsOpen U := C.isOpen_complexBaseDomain.preimage (continuous_fst.comp continuous_subtype_val)
  let H : C.complexPolynomialSolutions ≃ₜ U := {
    toEquiv :=
      { toFun := fun w => ⟨⟨w.val, w.property.2⟩, w.property.1⟩
        invFun := fun w => ⟨w.val.val, w.property, w.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let f : C.complexPolynomialSolutions → S := Subtype.val ∘ H
  have hf : IsOpenEmbedding f := hOpen.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  letI : Nonempty C.complexPolynomialSolutions := ⟨p⟩
  let j := hf.toOpenPartialHomeomorph f
  let h := j.trans g
  refine ⟨B, e, h, ?_, hSource, hB, he, ?_⟩
  · change p ∈ (j.trans g).source
    rw [OpenPartialHomeomorph.trans_source, hf.toOpenPartialHomeomorph_source]
    exact ⟨mem_univ _, hg⟩
  · change ∀ᶠ v in 𝓝 (g P), e (j.symm (g.symm v)).val.1 = mixedCubicBaseCoordinates B v
    have hTarget : g.symm (g P) ∈ j.target := by
      rw [g.left_inv hg, hf.toOpenPartialHomeomorph_target]
      exact ⟨p, rfl⟩
    have hNear : ∀ᶠ v in 𝓝 (g P), g.symm v ∈ j.target :=
      (g.symm.continuousAt (g.map_source hg)).eventually (j.open_target.eventually_mem hTarget)
    filter_upwards [hProj, hNear] with v hv hV
    have hEq : f (j.symm (g.symm v)) = g.symm v := j.right_inv hV
    have hCoord := congrArg (fun q : S => q.val.1) hEq
    change (j.symm (g.symm v)).val.1 = (g.symm v).val.1 at hCoord
    rwa [hCoord]

theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_openChart_with_baseProjection
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V)
      (chart : OpenPartialHomeomorph C.complexPolynomialSolutions V),
      p ∈ chart.source ∧ p.val.1 ∈ e.source ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p.val.1 (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) = 0) ∧
      ∀ᶠ v in 𝓝 (chart p), e (chart.symm v).val.1 = mixedCubicBaseCoordinates B v := by
  obtain ⟨B, e, chart, hp, he, hB, _, hProj⟩ := C.complexPolynomialSolutions_has_openChart_with_active_equations p
  exact ⟨B, e, chart, hp, he, hB, hProj⟩

/-- The polynomial solution space over the actual affine domain has an open complex chart. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_openChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ chart : OpenPartialHomeomorph C.complexPolynomialSolutions V, p ∈ chart.source := by
  obtain ⟨_, _, chart, hP, _, _, _⟩ := C.complexPolynomialSolutions_has_openChart_with_baseProjection p
  exact ⟨chart, hP⟩

end

end Uniruledness.AbelianCover
