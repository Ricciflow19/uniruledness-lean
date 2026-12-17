import Uniruledness.AbelianCover.NormalizationWeightedBranchDLogExtension
import Uniruledness.AbelianCover.ToricAnalyticLogCechResidueElimination

/-!
# Assembling logarithmic vertex covectors on the actual normalization
-/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Ω := V →L[ℂ] ℂ
private abbrev A₀ (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose
private abbrev c (p : Z) := (A₀ p).chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev U (i : MaximalChart) := f.frameHom (toricAnalyticVertexOpen i)
private abbrev unramified := normalizationComplexProjection ⁻¹' toricComplexBranchComplement

set_option maxRecDepth 4096 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationVertexLogCovectorPullback_local
    (i : MaximalChart) (a : CoverCharacter) (p : V → Ω) (hp : Differentiable ℂ p)
    (r : Fin 4 → V → ℂ) (hr : ∀ b, Differentiable ℂ (r b))
    (hR : ∀ b, cubicBranchWeight a b = 0 → r b = 0)
    (A : NormalizationComplexAnalyticChart) (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (U i)) :
    let η := p + toricAnalyticLogCovectorOfResidues i r
    ∃ (W : Set V) (g : V → Ω), IsOpen W ∧ x ∈ W ∧ W ⊆ holomorphicCotangentExtraChartDomain A.chart (U i) ∧
      DifferentiableOn ℂ g W ∧ EqOn g (normalizationVertexCovectorPullbackInChart i a η A)
        (W ∩ A.chart.symm ⁻¹' unramified) := by
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  let D := holomorphicCotangentExtraChartDomain A.chart (U i)
  have hD : IsOpen D := A.chart.isOpen_inter_preimage_symm (U i).isOpen
  have hP (y : V) (hy : y ∈ D) : DifferentiableAt ℂ P y :=
    (normalizationProjectionInVertex_chart_analyticAt A i y hy.1 hy.2).differentiableAt
  have hLocal (b : Fin 4) :
      ∃ W : Set V, ∃ g : V → Ω, IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧ DifferentiableOn ℂ g W ∧
        EqOn g (fun y => r b (P y) • normalizationWeightedBranchDLogInChart i a b A y)
          (W ∩ A.chart.symm ⁻¹' unramified) := by
    by_cases hb : cubicBranchWeight a b = 0
    · refine ⟨D, 0, hD, hx, Subset.rfl, differentiableOn_const _, fun y _ => ?_⟩
      rw [hR b hb]
      change 0 = (0 : ℂ) • normalizationWeightedBranchDLogInChart i a b A y
      exact (zero_smul ℂ (normalizationWeightedBranchDLogInChart i a b A y)).symm
    · obtain ⟨W, g, hW, hxW, hSub, hg, he⟩ :=
        normalizationWeightedBranchDLogInChart_exists_local_extension i a b hb A x hx
      have hRb : DifferentiableOn ℂ (r b ∘ P) W :=
        (hr b).differentiableOn.comp (fun y hy => (hP y (hSub hy)).differentiableWithinAt) (fun _ _ => mem_univ _)
      exact ⟨W, fun y => r b (P y) • g y, hW, hxW, hSub, hRb.fun_smul hg, fun y hy =>
        congrArg (r b (P y) • ·) (he hy)⟩
  choose W g hW hxW hSub hg hE using hLocal
  let O := ⋂ b, W b
  have hO : IsOpen O := isOpen_iInter_of_finite hW
  have hxO : x ∈ O := mem_iInter.mpr hxW
  have hOD : O ⊆ D := fun y hy => hSub 0 (mem_iInter.mp hy 0)
  let q := fun y => normalizationVertexCovectorPullbackInChart i a p A y + ∑ b, g b y
  have hq : DifferentiableOn ℂ q O := by
    apply ((normalizationVertexCovectorPullbackInChart_differentiableOn i a p hp A).mono hOD).fun_add
    apply DifferentiableOn.fun_sum
    intro b _
    exact (hg b).mono (fun _ hy => mem_iInter.mp hy b)
  refine ⟨O, q, hO, hxO, hOD, hq, fun y hy => ?_⟩
  have hyD := hOD hy.1
  have hS : (∑ b, g b y) = ∑ b, r b (P y) •
      normalizationVertexCovectorPullbackInChart i a (toricAnalyticBranchDLog i b) A y := by
    apply Finset.sum_congr rfl
    intro b _
    exact (hE b ⟨mem_iInter.mp hy.1 b, hy.2⟩).trans
      (congrArg (r b (P y) • ·) (normalizationWeightedBranchDLogInChart_eq_pullback i a b A y hyD))
  apply ContinuousLinearMap.ext
  intro v
  change (normalizationVertexCovectorPullbackInChart i a p A y + ∑ b, g b y) v =
    normalizationVertexCovectorPullbackInChart i a (p + toricAnalyticLogCovectorOfResidues i r) A y v
  rw [hS]
  simp only [normalizationVertexCovectorPullbackInChart, toricAnalyticLogCovectorOfResidues,
    Pi.add_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_eq_mul,
    mul_left_comm (normalizationVertexCharacterFunctionInChart i a A y), mul_add, Finset.mul_sum, P]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular or logarithmic analytic vertex covector, with residues
supported on the allowed branches, lifts to an actual holomorphic
cotangent section on the normalization vertex preimage. -/
theorem normalizationAnalyticLogCotangentVertexAssembly_exists
    (i : MaximalChart) (a : CoverCharacter) (p : V → Ω) (hp : Differentiable ℂ p)
    (r : Fin 4 → V → ℂ) (hr : ∀ b, Differentiable ℂ (r b))
    (hR : ∀ b, cubicBranchWeight a b = 0 → r b = 0) :
    ∃ ω : holomorphicCotangentSections c (U i),
      IsUnramifiedVertexCotangentQuotient i a (toricAnalyticVertexOpen i) ω
        (p + toricAnalyticLogCovectorOfResidues i r) := by
  let η := p + toricAnalyticLogCovectorOfResidues i r
  let C := fun j => normalizationVertexCovectorPullbackInChart i a η (A₀ j)
  obtain ⟨ω, hω⟩ := normalizationCotangentSection_exists_of_unramified_extensions (U i) C
    (fun j x hx => normalizationVertexLogCovectorPullback_local i a p hp r hr hR (A₀ j) x hx)
    (fun j k x hx hk _ => normalizationVertexCovectorPullbackInChart_chartChange i a η (A₀ j) (A₀ k) x hx hk)
  refine ⟨ω, ?_⟩
  intro A hA z hz hzA hProj
  let q := A.chart.symm z
  let T := A.chart.symm.trans (c q)
  have hq : q ∈ (c q).source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  have hqD : q ∈ unramified := by
    change normalizationComplexProjection (A.chart.symm z) ∈ toricComplexBranchComplement
    exact hProj.symm ▸ hz.2
  have hqU : q ∈ U i := by
    change normalizationComplexProjection (A.chart.symm z) ∈ toricAnalyticVertexOpen i
    exact hProj.symm ▸ hz.1
  have hInv : (c q).symm (T z) = q := (c q).left_inv hq
  have hzQ : T z ∈ cotangentChartDomain c (U i) q := by
    refine ⟨(c q).map_source hq, ?_⟩
    change (c q).symm (T z) ∈ U i
    rwa [hInv]
  have hEval := hω q (T z) hzQ (hInv.symm ▸ hqD)
  have he : normalizationAnalyticCotangentChartCoordinates A (U i) ω z =
      normalizationVertexCovectorPullbackInChart i a η A z := by
    change (holomorphicCotangentCoordinates c (U i) ω q (T z)).comp (fderiv ℂ T z) = _
    rw [hEval]
    exact (normalizationVertexCovectorPullbackInChart_chartChange i a η A (A₀ q) z ⟨hzA, hqU⟩ hq).symm
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  have hNear : P =ᶠ[𝓝 z] id := by
    filter_upwards [A.chart.open_target.eventually_mem hzA] with y hy
    change normalizationProjectionInVertex i (A.chart.symm y) = y
    rw [hA _ (A.chart.map_target hy), A.chart.right_inv hy]
  have hPhi := normalizationVertexCharacterFunctionInChart_apply i a A z z ⟨hzA, hqU⟩ hProj
  let u := normalizationVertexCharacterFrameValue i z q hProj a
  have hu := normalizationVertexCharacterFrameValue_ne_zero i z q hProj hz.2 a
  rw [he]
  change η z = u⁻¹ • (normalizationVertexCharacterFunctionInChart i a A z • (η (P z)).comp (fderiv ℂ P z))
  rw [hPhi, hNear.eq_of_nhds, hNear.fderiv_eq, id_eq, fderiv_id, ContinuousLinearMap.comp_id]
  change η z = u⁻¹ • (u • η z)
  rw [smul_smul, inv_mul_cancel₀ hu, one_smul]

end

end Uniruledness.AbelianCover
