import Uniruledness.AbelianCover.NormalizationCotangentProjectionFrame
import Uniruledness.AbelianCover.NormalizationAnalyticFunctionVertexAssembly

/-!
# Sheet-independent division of cotangent characters on the unramified locus
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat
private abbrev Ω := V →L[ℂ] ℂ

private theorem mem_preimageOpen {U : Opens Y} {q : Z} {p : Y}
    (hq : normalizationComplexProjection q = p) (hp : p ∈ U) : q ∈ f.frameHom U := by
  change normalizationComplexProjection q ∈ U
  exact hq.symm ▸ hp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Dividing by the scalar character frame gives the same cotangent
coefficient in any projection chart over the same unramified base point. -/
theorem normalizationAnalyticCotangentCharacter_quotient_eq_of_fiber
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (ω : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) ω = cubicDeckWeight ξ a g • ω)
    (i : MaximalChart) (A B : NormalizationComplexAnalyticChart)
    (hA : ∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q)
    (hB : ∀ q ∈ B.chart.source, normalizationProjectionInVertex i q = B.chart q)
    (z : V) (hz : z ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom U))
    (hzB : z ∈ B.chart.target)
    (hP : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z)
    (hQ : normalizationComplexProjection (B.chart.symm z) = toricComplexVertexMap i z) :
    (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hP a)⁻¹ •
      normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω z =
    (normalizationVertexCharacterFrameValue i z (B.chart.symm z) hQ a)⁻¹ •
      normalizationAnalyticCotangentChartCoordinates B (f.frameHom U) ω z := by
  obtain ⟨σ, hσ⟩ := normalizationComplexProjection_fiber_deck_smul (hP.trans hQ.symm)
  let E := normalizationComplexDeckCharacterEquiv (complexCubeRootParameterOfPrimitive hξ)
  let g := E (Additive.ofMul σ)
  have hσ' : (E.symm g).toMul = σ := congrArg Additive.toMul (E.symm_apply_apply (Additive.ofMul σ))
  have hσB : (E.symm g).toMul • A.chart.symm z ∈ B.chart.source := by
    rw [hσ', hσ]
    exact B.chart.map_target hzB
  have hW := normalizationAnalyticCotangentCharacter_projectionCharts_weight hξ a g U ω (hEigen g) i A B hA hB z hz hσB
  have hF := normalizationVertexCharacterFrameValue_eigen hξ i z (A.chart.symm z) hP a g
  have hFrame :
      normalizationVertexCharacterFrameValue i z (B.chart.symm z) hQ a =
        cubicDeckWeight ξ a g * normalizationVertexCharacterFrameValue i z (A.chart.symm z) hP a := by
    change normalizationVertexCharacterFrameValue i z ((E.symm g).toMul • A.chart.symm z) _ a = _ at hF
    have hPoint : (E.symm g).toMul • A.chart.symm z = B.chart.symm z := by
      rw [hσ', hσ]
    have hCongr {p q : Z} (h : p = q)
        (hp : normalizationComplexProjection p = toricComplexVertexMap i z)
        (hq : normalizationComplexProjection q = toricComplexVertexMap i z) :
        normalizationVertexCharacterFrameValue i z p hp a =
          normalizationVertexCharacterFrameValue i z q hq a := by
      subst q
      rfl
    exact (hCongr hPoint _ hQ).symm.trans hF
  have hW₀ : cubicDeckWeight ξ a g ≠ 0 := by
    unfold cubicDeckWeight
    exact pow_ne_zero _ (hξ.ne_zero (by decide))
  rw [hW, hFrame, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hW₀, mul_one]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A cotangent character has a single holomorphic quotient on the
unramified part of a vertex intersection. Its value is obtained in
any projection chart above that point. -/
theorem normalizationAnalyticCotangentCharacter_exists_unramified_quotient
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (hUi : U ≤ toricAnalyticVertexOpen i)
    (ω : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) ω = cubicDeckWeight ξ a g • ω) :
    let W := toricComplexVertexMap i ⁻¹' ((U : Set Y) ∩ toricComplexBranchComplement)
    ∃ η : V → Ω, DifferentiableOn ℂ η W ∧
      ∀ (A : NormalizationComplexAnalyticChart)
        (_hA : ∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q)
        (z : V) (_hz : z ∈ W) (_hzA : z ∈ A.chart.target)
        (hP : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z),
        η z = (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hP a)⁻¹ •
          normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω z := by
  classical
  let W := toricComplexVertexMap i ⁻¹' ((U : Set Y) ∩ toricComplexBranchComplement)
  have hPick (z : V) (hz : z ∈ W) :
      ∃ A : NormalizationComplexAnalyticChart,
        (∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q) ∧
        z ∈ A.chart.target ∧ normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z := by
    obtain ⟨q, hq⟩ := normalizationComplexProjection_surjective (toricComplexVertexMap i z)
    obtain ⟨A, hqA, _, hA⟩ := normalizationProjectionInVertex_exists_analyticChart i q (hq.symm ▸ hz.2) z hq
    have hZ : A.chart q = z := by
      rw [← hA q hqA, normalizationProjectionInVertex, hq, toricComplexVertexChart_apply_vertexMap]
    refine ⟨A, hA, hZ ▸ A.chart.map_source hqA, ?_⟩
    rw [← hZ, A.chart.left_inv hqA, hZ]
    exact hq
  choose C hC hCt hCp using hPick
  let η : V → Ω := fun z => if hz : z ∈ W then
    (normalizationVertexCharacterFrameValue i z ((C z hz).chart.symm z) (hCp z hz) a)⁻¹ •
      normalizationAnalyticCotangentChartCoordinates (C z hz) (f.frameHom U) ω z
    else 0
  have hEq (A : NormalizationComplexAnalyticChart)
      (hA : ∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q)
      (z : V) (hz : z ∈ W) (hzA : z ∈ A.chart.target)
      (hP : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z) :
      η z = (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hP a)⁻¹ •
        normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω z := by
    rw [show η z = _ from dite_eq_left hz]
    exact normalizationAnalyticCotangentCharacter_quotient_eq_of_fiber hξ a U ω hEigen i (C z hz) A (hC z hz)
      hA z ⟨hCt z hz, mem_preimageOpen (hCp z hz) hz.1⟩ hzA (hCp z hz) hP
  refine ⟨η, ?_, hEq⟩
  intro z hz
  let A := C z hz
  let F := normalizationAnalyticFunctionVertexAssembly i a U hUi
    (fun _ => 1) (differentiableOn_const _)
  let G := normalizationAnalyticFunctionInChart A (f.frameHom U) F
  let D := holomorphicCotangentExtraChartDomain A.chart (f.frameHom U)
  have hD : IsOpen D :=
    A.chart.symm.continuousOn.isOpen_inter_preimage A.chart.open_target (f.frameHom U).isOpen
  have hzD : z ∈ D := ⟨hCt z hz, mem_preimageOpen (hCp z hz) hz.1⟩
  have hG (w : V) (hw : w ∈ D)
      (hP : normalizationComplexProjection (A.chart.symm w) = toricComplexVertexMap i w) :
      G w = normalizationVertexCharacterFrameValue i w (A.chart.symm w) hP a := by
    rw [show G w = F.val ⟨A.chart.symm w, hw.2⟩ from holomorphicFunctionInChart_apply
        (fun _ : Unit => A.chart) F.val () w hw,
      normalizationAnalyticFunctionVertexAssembly_apply _ _ _ _ _ _ _ _ hP, mul_one]
  have hGNZ : G z ≠ 0 := by
    rw [hG z hzD (hCp z hz)]
    exact normalizationVertexCharacterFrameValue_ne_zero i z _ (hCp z hz) hz.2 a
  have hGD := (normalizationAnalyticFunctionInChart_differentiableOn A (f.frameHom U) F z hzD).differentiableAt
    (hD.mem_nhds hzD)
  have hΩ := (normalizationAnalyticCotangentChartCoordinates_differentiableOn A (f.frameHom U) ω z hzD).differentiableAt
    (hD.mem_nhds hzD)
  apply DifferentiableAt.differentiableWithinAt
  apply ((hGD.inv hGNZ).smul hΩ).congr_of_eventuallyEq
  have hW : IsOpen W :=
    (U.isOpen.inter toricComplexBranchComplement_isOpen_isPathConnected.1).preimage (toricComplexVertexMap_openEmbedding i).continuous
  filter_upwards [hW.eventually_mem hz, hD.eventually_mem hzD] with w hwW hwD
  have hP : normalizationComplexProjection (A.chart.symm w) = toricComplexVertexMap i w := by
    have he := hC z hz (A.chart.symm w) (A.chart.map_target hwD.1)
    rw [A.chart.right_inv hwD.1] at he
    have hp := (toricComplexVertexChart i).left_inv (hUi hwD.2)
    change toricComplexVertexMap i (normalizationProjectionInVertex i (A.chart.symm w)) = _ at hp
    rw [he] at hp
    exact hp.symm
  change η w = (G w)⁻¹ • normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω w
  rw [hEq A (hC z hz) w hwW hwD.1 hP, hG w hwD hP]

end

end Uniruledness.AbelianCover
