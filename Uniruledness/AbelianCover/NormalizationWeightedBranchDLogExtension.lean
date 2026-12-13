import Uniruledness.AbelianCover.NormalizationCotangentExtendUnramified

/-!
# Lifting weighted branch logarithmic covectors to analytic charts
-/

namespace Uniruledness.AbelianCover

open Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Ω := V →L[ℂ] ℂ
private abbrev A₀ (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose
private abbrev c (p : Z) := (A₀ p).chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev U (i : MaximalChart) := f.frameHom (toricAnalyticVertexOpen i)
private abbrev unramified := normalizationComplexProjection ⁻¹' toricComplexBranchComplement

private theorem unramified_branch_evaluation_ne_zero
    (i : MaximalChart) (q : Z) (hq : q ∈ U i) (hUnram : q ∈ unramified) (b : Fin 4) :
    toricAnalyticBranchCoefficient b i (normalizationProjectionInVertex i q) ≠ 0 := by
  have hp : toricComplexVertexMap i (normalizationProjectionInVertex i q) = normalizationComplexProjection q :=
    (toricComplexVertexChart i).left_inv hq
  have hB : toricComplexVertexMap i (normalizationProjectionInVertex i q) ∈ toricComplexBranchComplement := by
    rw [hp]
    exact hUnram
  exact (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) _).mp hB b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The weighted branch differential has a local holomorphic
extension around each point of an arbitrary analytic chart. -/
theorem normalizationWeightedBranchDLogInChart_exists_local_extension
    (i : MaximalChart) (a : CoverCharacter) (b : Fin 4) (ha : cubicBranchWeight a b ≠ 0)
    (A : NormalizationComplexAnalyticChart) (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (U i)) :
    ∃ (W : Set V) (g : V → Ω), IsOpen W ∧ x ∈ W ∧ W ⊆ holomorphicCotangentExtraChartDomain A.chart (U i) ∧
      DifferentiableOn ℂ g W ∧ EqOn g (normalizationWeightedBranchDLogInChart i a b A)
        (W ∩ A.chart.symm ⁻¹' unramified) := by
  obtain ⟨B, O, g, hB, hO, hX, hSub, hg, hG⟩ :=
    normalizationWeightedBranchDLog_exists_local_extension i a b ha (A.chart.symm x) hx.2
  let T := A.chart.symm.trans B.chart
  let W := holomorphicCotangentExtraChartDomain A.chart (U i) ∩ (T.source ∩ T ⁻¹' O)
  let p := fun y => (g (T y)).comp (fderiv ℂ T y)
  have hOpen : IsOpen W :=
    (A.chart.isOpen_inter_preimage_symm (U i).isOpen).inter (T.isOpen_inter_preimage hO)
  have hxW : x ∈ W := ⟨hx, ⟨hx.1, hB⟩, hX⟩
  have hT (y : V) (hy : y ∈ W) : AnalyticAt ℂ (T : V → V) y :=
    A.transition_analyticAt B y hy.2.1.1 hy.2.1.2
  have hp : DifferentiableOn ℂ p W :=
    (hg.comp (fun y hy => (hT y hy).differentiableAt.differentiableWithinAt) (fun _ hy => hy.2.2)).clm_comp
      (fun y hy => (hT y hy).fderiv.differentiableAt.differentiableWithinAt)
  refine ⟨W, p, hOpen, hxW, inter_subset_left, hp, fun y hy => ?_⟩
  have hyO : T y ∈ O := hy.1.2.2
  have hyB := hy.1.2.1.2
  have hInv : B.chart.symm (T y) = A.chart.symm y := B.chart.left_inv hyB
  have hD : B.chart.symm (T y) ∈ unramified := by
    rw [hInv]
    exact hy.2
  have he := hG ⟨hyO, unramified_branch_evaluation_ne_zero i (B.chart.symm (T y)) (hSub hyO).2 hD b⟩
  change (g (T y)).comp (fderiv ℂ T y) = normalizationWeightedBranchDLogInChart i a b A y
  rw [he, normalizationWeightedBranchDLogInChart_eq_pullback i a b B (T y) (hSub hyO),
    normalizationWeightedBranchDLogInChart_eq_pullback i a b A y hy.1.1]
  exact (normalizationVertexCovectorPullbackInChart_chartChange i a _ A B y hy.1.1 hyB).symm

end

end Uniruledness.AbelianCover
