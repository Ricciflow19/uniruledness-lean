import Uniruledness.AbelianCover.NormalizationCotangentCechVertexBoundary
import Uniruledness.AbelianCover.NormalizationCotangentDenseChartEquality
import Uniruledness.AbelianCover.NormalizationCotangentLocalBranchResidues
import Uniruledness.AbelianCover.ToricAnalyticLogCotangentZero

/-!
# Absence of global holomorphic cotangent sections in a character
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev Z := normalizationComplexPoints
private abbrev f := normalizationComplexProjectionTopCat
private abbrev P := normalizationAnalyticCotangentDirectImage.obj
private abbrev U := toricAnalyticVertexOpen
private abbrev c (q : Z) := (normalizationComplexPoint_has_analyticChart q).choose.chart
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationAnalyticCotangentVertexQuotients_closed
    (a : CoverCharacter) (s : ∀ i : MaximalChart, holomorphicCotangentSections c (f.frameHom (U i)))
    (hClosed : modulePresheafCechDifferentialZero P U (normalizationCotangentCechZeroOfVertexSections s) = 0)
    (η : MaximalChart → V → Ω)
    (hη : ∀ i, IsUnramifiedVertexCotangentQuotient i a (U i) (s i) (η i)) :
    ∀ i j, EqOn (toricAnalyticCovectorCechDZero (branchCharacterDivisor a) η i j) 0
      (overlap i {i, j} ∩ toricAnalyticUnbranchedCoordinates i) := by
  intro i j z hz
  let J : Finset MaximalChart := {i, j}
  let W := J.inf U
  let Y := f.frameHom W
  have hW : toricComplexVertexMap i z ∈ W :=
    (toricComplexVertexMap_mem_analyticCech_intersection i J z).mpr hz.1
  have hUnram := (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) z).mpr hz.2
  obtain ⟨q, hq⟩ := normalizationComplexProjection_surjective (toricComplexVertexMap i z)
  obtain ⟨A, hA, hIndex, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i q (hq.symm ▸ hUnram) z hq
  have he : A.chart q = z := by
    rw [← hCoord q hA, normalizationProjectionInVertex, hq, toricComplexVertexChart_apply_vertexMap]
  have hzA : z ∈ A.chart.target := he ▸ A.chart.map_source hA
  have hqA : A.chart.symm z = q := he ▸ A.chart.left_inv hA
  have hZ : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z :=
    (congrArg normalizationComplexProjection hqA).trans hq
  have hx : z ∈ holomorphicCotangentExtraChartDomain A.chart Y := by
    refine ⟨hzA, ?_⟩
    change normalizationComplexProjection (A.chart.symm z) ∈ W
    rwa [hZ]
  have h := normalizationCotangentCechVertexBoundary_quotient a s η hη i j z hz A hIndex hCoord hZ hx
  let τ := normalizationCotangentCechZeroOfVertexSections s
  let E := normalizationAnalyticCotangentChartEvaluation A Y z hx
  have he := congrFun (congrFun hClosed i) j
  change modulePresheafCechDifferentialZero P U τ i j =
    (0 : holomorphicCotangentSections c Y) at he
  change (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hZ a)⁻¹ •
    E (modulePresheafCechDifferentialZero P U τ i j) = _ at h
  rw [he, E.map_zero, smul_zero] at h
  exact h.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any compatible family of holomorphic cotangent sections on the
actual vertex preimages in one deck character is zero. -/
theorem normalizationAnalyticCotangentVertexCharacter_eq_zero
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter)
    (s : ∀ i : MaximalChart, holomorphicCotangentSections c (f.frameHom (U i)))
    (hClosed : modulePresheafCechDifferentialZero P U (normalizationCotangentCechZeroOfVertexSections s) = 0)
    (hEigen : ∀ i g, (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
      (op (U i)) (s i) = cubicDeckWeight ξ a g • s i) :
    ∀ i, s i = 0 := by
  have hPick (i : MaximalChart) :
      ∃ η : V → Ω, IsUnramifiedVertexCotangentQuotient i a (U i) (s i) η := by
    obtain ⟨η, _, hη⟩ := normalizationAnalyticCotangentCharacter_exists_unramified_quotient
      hξ a (U i) (i := i) le_rfl (s i) (hEigen i)
    exact ⟨η, hη⟩
  choose η hη using hPick
  have hLocal (i : MaximalChart) (z : V) (_hz : z ∈ overlap i {i}) :
      ∃ (O : Set V) (p : V → Ω) (r : Fin 4 → V → ℂ),
        IsOpen O ∧ z ∈ O ∧ O ⊆ overlap i {i} ∧ ToricAnalyticLogExpression i O (η i) p r ∧
        ∀ b, cubicBranchWeight a b = 0 → r b = 0 := by
    have hzW : toricComplexVertexMap i z ∈ U i := by
      change toricComplexVertexMap i z ∈ (toricComplexVertexChart i).source
      rw [toricComplexVertexChart_source]
      exact mem_range_self z
    obtain ⟨O, p, r, hO, hzO, _, hp, hr, hZero, hE⟩ :=
      normalizationAnalyticCotangentCharacter_exists_local_branchResidues hξ a (U i) (s i)
        (hEigen i) i (η i) (hη i) z hzW
    refine ⟨O, p, r, hO, hzO, ?_, ⟨hp, hr, fun x hx => hE x hx.1
      ((toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) x).mpr hx.2)⟩, hZero⟩
    simp [overlap, toricCechPuncturedCoordinates_singleton, puncturedCoordinates]
  have hExp (i : MaximalChart) : ∃ (p : V → Ω) (r : Fin 4 → V → ℂ),
      ToricAnalyticLogExpression i (overlap i {i}) (η i) p r :=
    toricAnalyticLogExpression_exists_on_intersection i {i} (η i) (fun z hz => by
      obtain ⟨O, p, r, hO, hzO, hSub, hE, _⟩ := hLocal i z hz
      exact ⟨O, p, r, hO, hzO, hSub, hE⟩)
  choose p r hE using hExp
  have hAllowed (h : (characterDegree a : ℤ) = 0) (b : Fin 4) (i : MaximalChart) :
      EqOn (r i b) 0 (toricAnalyticBranchOnIntersection b i {i}) := by
    have ha : a = 0 := by
      by_contra hn
      rcases characterDegree_eq_one_or_two a hn with h | h <;> omega
    have hWeight : cubicBranchWeight a b = 0 := by simp [ha, cubicBranchWeight]
    intro z hz
    obtain ⟨O, q, s, hO, hzO, _, hQ, hZero⟩ := hLocal i z hz.1
    exact ((hE i).residue_eq (isOpen_puncturedCoordinates _) hO hQ b ⟨⟨hz.1, hzO⟩, hz.2⟩).trans
      (congrFun (hZero b hWeight) z)
  have hC := normalizationAnalyticCotangentVertexQuotients_closed a s hClosed η hη
  rw [branchCharacterDivisor_eq_lift a] at hC
  have hVan := toricAnalyticLogCechZero_eq_zero (characterDegree a : ℤ) (Int.natCast_nonneg _) η p r hE hAllowed hC
  intro i
  let W := f.frameHom (U i)
  apply normalizationAnalyticCotangentSection_eq_of_dense_charts W
    (normalizationComplexProjection ⁻¹' toricComplexBranchComplement) normalizationComplexUnramified_dense
  intro q hq
  have hBase : normalizationComplexProjection q ∈ (toricComplexVertexChart i).source := hq.1
  rw [toricComplexVertexChart_source] at hBase
  obtain ⟨z, hz⟩ := hBase
  have hu := (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) z).mp (hz.symm ▸ hq.2)
  obtain ⟨A, hA, _, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i q hq.2 z hz.symm
  have he : A.chart q = z := by
    rw [← hCoord q hA, normalizationProjectionInVertex, ← hz, toricComplexVertexChart_apply_vertexMap]
  have hqA : A.chart.symm z = q := he ▸ A.chart.left_inv hA
  have hx : A.chart q ∈ holomorphicCotangentExtraChartDomain A.chart W := by
    refine ⟨A.chart.map_source hA, ?_⟩
    change A.chart.symm (A.chart q) ∈ W
    rw [A.chart.left_inv hA]
    exact hq.1
  refine ⟨A, hx, hA, ?_⟩
  let hZ : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z :=
    (congrArg normalizationComplexProjection hqA).trans hz.symm
  have hφ : normalizationVertexCharacterFrameValue i z _ hZ a ≠ 0 :=
    normalizationVertexCharacterFrameValue_ne_zero i z _ hZ (hz.symm ▸ hq.2) a
  have hQ := hη i A hCoord z ⟨hz.symm ▸ hq.1, hz.symm ▸ hq.2⟩
    (he ▸ A.chart.map_source hA) hZ
  rw [hVan i hu] at hQ
  rw [map_zero, normalizationAnalyticCotangentChartEvaluation_apply]
  apply smul_right_injective Ω (inv_ne_zero hφ)
  change (normalizationVertexCharacterFrameValue i z _ hZ a)⁻¹ •
    normalizationAnalyticCotangentChartCoordinates A W (s i) (A.chart q) =
      (normalizationVertexCharacterFrameValue i z _ hZ a)⁻¹ • (0 : Ω)
  have hAq : normalizationAnalyticCotangentChartCoordinates A W (s i) (A.chart q) =
      normalizationAnalyticCotangentChartCoordinates A W (s i) z := congrArg _ he
  let φ := normalizationVertexCharacterFrameValue i z _ hZ a
  change (0 : Ω) = φ⁻¹ • normalizationAnalyticCotangentChartCoordinates A W (s i) z at hQ
  have hZero : φ⁻¹ • (0 : Ω) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  exact (congrArg (φ⁻¹ • ·) hAq).trans
    (hQ.symm.trans hZero.symm)

end

end Uniruledness.AbelianCover
