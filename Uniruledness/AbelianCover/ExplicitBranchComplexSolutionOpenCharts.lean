import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Uniruledness.AbelianCover.AnalyticMixedCubicOpenChart
import Uniruledness.AbelianCover.ExplicitBranchComplexSolutionEquiv
import Uniruledness.AbelianCover.ExplicitBranchSolutionCoordinates

/-!
# Open charts on the actual cubic model over its complex base domain
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Topology Uniruledness.AppendixA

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
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_openChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i) (p : C.complexPolynomialSolutions) :
    ∃ chart : OpenPartialHomeomorph C.complexPolynomialSolutions V, p ∈ chart.source := by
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
  obtain ⟨g, hg⟩ := complexCubicSolutionSpace_has_openChart d s B e P hSource
    (complexPolynomialEvaluation_analyticAt _ a) (fun j => complexPolynomialEvaluation_analyticAt _ a)
    he hOff
  let U : Set S := {w | w.val.1 ∈ C.complexBaseDomain}
  have hOpen : IsOpen U := C.isOpen_complexBaseDomain.preimage (continuous_fst.comp continuous_subtype_val)
  let H : C.complexPolynomialSolutions ≃ₜ U where
    toEquiv :=
      { toFun := fun w => ⟨⟨w.val, w.property.2⟩, w.property.1⟩
        invFun := fun w => ⟨w.val.val, w.property, w.val.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let f : C.complexPolynomialSolutions → S := Subtype.val ∘ H
  have hf : IsOpenEmbedding f := hOpen.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  letI : Nonempty C.complexPolynomialSolutions := ⟨p⟩
  let j := hf.toOpenPartialHomeomorph f
  refine ⟨j.trans g, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, hf.toOpenPartialHomeomorph_source]
  refine ⟨mem_univ _, ?_⟩
  change j p ∈ g.source
  rw [congrFun (hf.toOpenPartialHomeomorph_apply f) p]
  exact hg

end

end Uniruledness.AbelianCover
