import Uniruledness.AbelianCover.NormalizationWeightedBranchDLogLocal

/-!
# Pullback of base covectors in the character frame
-/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Ω := V →L[ℂ] ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev U (i : MaximalChart) := f.frameHom (toricAnalyticVertexOpen i)

/-- The character frame multiplied by the pullback of a base covector,
in a specified normalization chart. -/
def normalizationVertexCovectorPullbackInChart (i : MaximalChart) (a : CoverCharacter)
    (η : V → Ω) (A : NormalizationComplexAnalyticChart) (x : V) : Ω :=
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  normalizationVertexCharacterFunctionInChart i a A x • (η (P x)).comp (fderiv ℂ P x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The character-weighted pullback is compatible with all analytic
normalization chart transitions. -/
theorem normalizationVertexCovectorPullbackInChart_chartChange
    (i : MaximalChart) (a : CoverCharacter) (η : V → Ω) (A B : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (U i))
    (hB : A.chart.symm x ∈ B.chart.source) :
    let T := A.chart.symm.trans B.chart
    normalizationVertexCovectorPullbackInChart i a η A x =
      (normalizationVertexCovectorPullbackInChart i a η B (T x)).comp (fderiv ℂ T x) := by
  let T := A.chart.symm.trans B.chart
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  let Q := normalizationProjectionInVertex i ∘ B.chart.symm
  have hT : x ∈ T.source := ⟨hx.1, hB⟩
  have hInv : B.chart.symm (T x) = A.chart.symm x := B.chart.left_inv hB
  have hxB : T x ∈ holomorphicCotangentExtraChartDomain B.chart (U i) := by
    refine ⟨B.chart.map_source hB, ?_⟩
    change B.chart.symm (T x) ∈ U i
    rw [hInv]
    exact hx.2
  have he : Q (T x) = P x := congrArg (normalizationProjectionInVertex i) hInv
  have hNear : Q ∘ T =ᶠ[𝓝 x] P := by
    filter_upwards [T.open_source.eventually_mem hT] with y hy
    exact congrArg (normalizationProjectionInVertex i) (B.chart.left_inv hy.2)
  have hDT : DifferentiableAt ℂ (T : V → V) x := (A.transition_analyticAt B x hx.1 hB).differentiableAt
  have hDQ : DifferentiableAt ℂ Q (T x) :=
    (normalizationProjectionInVertex_chart_analyticAt B i (T x) hxB.1 hxB.2).differentiableAt
  have hD : fderiv ℂ P x = (fderiv ℂ Q (T x)).comp (fderiv ℂ T x) :=
    (hNear.fderiv_eq (𝕜 := ℂ)).symm.trans (fderiv_comp x hDQ hDT)
  have hφ : normalizationVertexCharacterFunctionInChart i a A x =
      normalizationVertexCharacterFunctionInChart i a B (T x) := by
    let F := normalizationVertexCharacterFunction i a
    change normalizationAnalyticFunctionInChart A (U i) F x =
      normalizationAnalyticFunctionInChart B (U i) F (T x)
    exact (holomorphicFunctionInChart_apply (fun _ : Unit => A.chart) F.val () x hx).trans
      ((congrArg F.val (Subtype.ext hInv.symm)).trans
        (holomorphicFunctionInChart_apply (fun _ : Unit => B.chart) F.val () (T x) hxB).symm)
  change normalizationVertexCharacterFunctionInChart i a A x • (η (P x)).comp (fderiv ℂ P x) =
    (normalizationVertexCharacterFunctionInChart i a B (T x) • (η (Q (T x))).comp (fderiv ℂ Q (T x))).comp (fderiv ℂ T x)
  rw [hφ, he, hD]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem normalizationVertexCovectorPullbackInChart_differentiableOn
    (i : MaximalChart) (a : CoverCharacter) (η : V → Ω) (hη : Differentiable ℂ η)
    (A : NormalizationComplexAnalyticChart) :
    DifferentiableOn ℂ (normalizationVertexCovectorPullbackInChart i a η A)
      (holomorphicCotangentExtraChartDomain A.chart (U i)) := by
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  let W := holomorphicCotangentExtraChartDomain A.chart (U i)
  have hP (x : V) (hx : x ∈ W) : AnalyticAt ℂ P x :=
    normalizationProjectionInVertex_chart_analyticAt A i x hx.1 hx.2
  have hProp : DifferentiableOn ℂ (η ∘ P) W :=
    hη.differentiableOn.comp (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt)
      (fun _ _ => mem_univ _)
  have hφ := normalizationAnalyticFunctionInChart_differentiableOn A (U i) (normalizationVertexCharacterFunction i a)
  exact hφ.fun_smul (hProp.clm_comp (fun x hx => (hP x hx).fderiv.differentiableAt.differentiableWithinAt))

set_option backward.isDefEq.respectTransparency false in
/-- The weighted branch differential is the character-weighted
pullback of the polynomial logarithmic covector. -/
theorem normalizationWeightedBranchDLogInChart_eq_pullback
    (i : MaximalChart) (a : CoverCharacter) (b : Fin 4) (A : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (U i)) :
    normalizationWeightedBranchDLogInChart i a b A x =
      normalizationVertexCovectorPullbackInChart i a (toricAnalyticBranchDLog i b) A x := by
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  let β := toricAnalyticBranchCoefficient b i
  have hP : DifferentiableAt ℂ P x :=
    (normalizationProjectionInVertex_chart_analyticAt A i x hx.1 hx.2).differentiableAt
  have hβ := toricAnalyticBranchCoefficient_differentiable b i (P x)
  change (normalizationVertexCharacterFunctionInChart i a A x / β (P x)) • fderiv ℂ (β ∘ P) x =
    normalizationVertexCharacterFunctionInChart i a A x •
      (((β (P x))⁻¹ • fderiv ℂ β (P x)).comp (fderiv ℂ P x))
  rw [fderiv_comp x hβ hP, div_eq_mul_inv, mul_smul]
  rfl

end

end Uniruledness.AbelianCover
