import Uniruledness.AbelianCover.NormalizationAnalyticLogCotangentAssembly
import Uniruledness.AbelianCover.NormalizationCotangentCechAlgebraicQuotients
import Uniruledness.AbelianCover.NormalizationCotangentCechVertexBoundary
import Uniruledness.AbelianCover.NormalizationCotangentDenseChartEquality
import Uniruledness.AbelianCover.NormalizationRegularCotangentLiftEvaluation
import Uniruledness.AbelianCover.NormalizationToricCechAnalytificationSections
import Uniruledness.AbelianCover.ToricBranchComplementAffineFundamentalGroup
import Uniruledness.AbelianCover.ToricConstantCechCovectorComparison

/-!
# Algebraic representatives of actual analytic character cotangent classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance actualCharacterRepIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance actualCharacterRepCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev Z := normalizationComplexPoints
private abbrev f := normalizationComplexProjectionTopCat
private abbrev P := normalizationAnalyticCotangentDirectImage.obj
private abbrev Q := normalizationCotangentPresheafOnBase ℂ
private abbrev U := toricAnalyticVertexOpen
private abbrev W := toricCechChartOpen ℂ
private abbrev D (a : CoverCharacter) := branchCharacterDivisor a
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))
private abbrev ordinaryTorus := toricComplexVertexMap 0 '' torus
private abbrev unramifiedTorus :=
  normalizationComplexProjection ⁻¹' (ordinaryTorus ∩ toricComplexBranchComplement)

private theorem unramifiedTorus_dense : Dense unramifiedTorus := by
  have hDense : Dense torus := by
    simpa [puncturedCoordinates, Set.pi] using
      (dense_pi (univ : Set (Fin 3)) (s := fun _ => ({0}ᶜ : Set ℂ))
        (fun _ _ => dense_compl_singleton 0))
  have hOrd : Dense ordinaryTorus :=
    DenseRange.dense_image (show DenseRange (toricComplexVertexMap 0) from toricComplexVertexMap_dense_range 0)
      (toricComplexVertexMap_openEmbedding 0).continuous hDense
  have hOpen : IsOpen ordinaryTorus :=
    (toricComplexVertexMap_openEmbedding 0).isOpenMap _ (isOpen_puncturedCoordinates _)
  exact (hOrd.inter_of_isOpen_left toricComplexBranchComplement_dense hOpen).preimage
    normalizationComplexProjection_isOpenMap

set_option backward.isDefEq.respectTransparency false in
private theorem toricAnalyticCovectorCechDZero_add_at (d : InvariantDivisor)
    (r p : MaximalChart → V → Ω) (i j : MaximalChart) (x : V) :
    toricAnalyticCovectorCechDZero d (fun i => p i + r i) i j x =
      toricAnalyticCovectorCechDZero d p i j x + toricAnalyticCovectorCechDZero d r i j x := by
  unfold toricAnalyticCovectorCechDZero toricAnalyticTransportCovector
  simp only [Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.add_comp, smul_add]
  abel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 32000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each analytic character cocycle comes from an actual regular
differential cocycle after subtracting a holomorphic Čech boundary. -/
theorem normalizationAnalyticCotangentCharacterCech_exists_algebraic_representative
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (ω : ModulePresheafCechOne P U)
    (hClosed : modulePresheafCechDifferentialOne P U ω = 0)
    (hEigen : ∀ i j g,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op (({i, j} : Finset MaximalChart).inf U)) (ω i j) = cubicDeckWeight ξ a g • ω i j) :
    ∃ (b : ModulePresheafCechOne Q W) (τ : ModulePresheafCechZero P U),
      modulePresheafCechDifferentialOne Q W b = 0 ∧
      ∀ i j, ω i j = normalizationToricCechAnalytificationSection {i, j} ⟨i, by simp⟩ (b i j) +
        modulePresheafCechDifferentialZero P U τ i j := by
  obtain ⟨η, v, u, p, b, C, hη, hu, hAllowed, hp, hb, hConst, hReg, hLaurent⟩ :=
    normalizationAnalyticCotangentCharacterCech_exists_algebraic_quotient hξ a ω hClosed hEigen
  let d : InvariantDivisor := liftCoordinates ⟨0, 0, -(characterDegree a : ℤ)⟩
  change toricRegularCotangentCechDOne ℂ d b = 0 at hb
  change (∀ i j t, sectionOnTorus ℂ d i (cechCommonRays {i, j})
    (toricRegularCotangentFrameOne ℂ b t i j) = AddMonoidAlgebra.single 0 (C i j t)) at hConst
  change (∀ i j, EqOn (η i j)
    (v i j + toricAnalyticCovectorCechDZero d (fun i => toricAnalyticLogCovectorOfResidues i (u i)) i j)
    (puncturedCoordinates (toricCechPuncturedCoordinates i {i, j}) ∩ toricAnalyticUnbranchedCoordinates i)) at hReg
  change (∀ i j z, z ∈ torus →
    toricAnalyticNormalizeFrame d i (fun x => toricAnalyticCovectorLogVector i x (v i j x)) z =
      C i j + (toricAnalyticNormalizeFrame d j (fun x => toricAnalyticCovectorLogVector j x (p j x)) z -
        toricAnalyticNormalizeFrame d i (fun x => toricAnalyticCovectorLogVector i x (p i x)) z)) at hLaurent
  have hd : d = D a := (branchCharacterDivisor_eq_lift a).symm
  rw [hd] at hb hConst hReg hLaurent
  let r := fun i => toricAnalyticLogCovectorOfResidues i (u i)
  choose s hs using fun i => normalizationAnalyticLogCotangentVertexAssembly_exists
    i a (p i) (hp i) (u i) (hu i) (hAllowed i)
  let τ := normalizationCotangentCechZeroOfVertexSections s
  let b' := normalizationCechRegularCotangentLiftOne a b
  refine ⟨b', τ, normalizationCechRegularCotangentLiftOne_closed a b hb, fun i j => ?_⟩
  let J : Finset MaximalChart := {i, j}
  let hJ : J.Nonempty := ⟨i, by simp [J]⟩
  let Y := f.frameHom (J.inf U)
  apply normalizationAnalyticCotangentSection_eq_of_dense_charts Y unramifiedTorus unramifiedTorus_dense
  intro point hpoint
  have hUnram : normalizationComplexProjection point ∈ toricComplexBranchComplement := hpoint.2.2
  obtain ⟨z, hz, hzP⟩ := hpoint.2.1
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  have hProj : normalizationComplexProjection point = toricComplexVertexMap i x :=
    hzP.symm.trans (toricComplexVertexMap_monomial_change 0 i z (fun t => hz t (Finset.mem_univ t))).symm
  obtain ⟨A, hA, hIndex, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i point hUnram x hProj
  have hAx : A.chart point = x := by
    rw [← hCoord point hA, normalizationProjectionInVertex, hProj, toricComplexVertexChart_apply_vertexMap]
  have hxA : x ∈ A.chart.target := hAx ▸ A.chart.map_source hA
  have hPoint : A.chart.symm x = point := hAx ▸ A.chart.left_inv hA
  have hxY : x ∈ holomorphicCotangentExtraChartDomain A.chart Y := by
    refine ⟨hxA, ?_⟩
    change A.chart.symm x ∈ Y
    rw [hPoint]
    exact hpoint.1
  have hxY' : A.chart point ∈ holomorphicCotangentExtraChartDomain A.chart Y := hAx.symm ▸ hxY
  refine ⟨A, hxY', hA, ?_⟩
  have hZ : normalizationComplexProjection (A.chart.symm x) = toricComplexVertexMap i x :=
    (congrArg normalizationComplexProjection hPoint).trans hProj
  have hBase : toricComplexVertexMap i x ∈ J.inf U := by
    rw [← hProj]
    exact hpoint.1
  have hUn : toricComplexVertexMap i x ∈ toricComplexBranchComplement := hProj ▸ hUnram
  have hx : x ∈ puncturedCoordinates (toricCechPuncturedCoordinates i J) ∩ toricAnalyticUnbranchedCoordinates i :=
    ⟨(toricComplexVertexMap_mem_analyticCech_intersection i J x).mp hBase,
      (toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) x).mp hUn⟩
  let φ := normalizationVertexCharacterFrameValue i x (A.chart.symm x) hZ a
  have hφ : φ ≠ 0 := normalizationVertexCharacterFrameValue_ne_zero i x _ hZ hUn a
  let E := normalizationAnalyticCotangentChartEvaluation A Y x hxY
  have hAt : φ⁻¹ • E (ω i j) = η i j x := by
    rw [show E (ω i j) = normalizationAnalyticCotangentChartCoordinates A Y (ω i j) x from
      normalizationAnalyticCotangentChartEvaluation_apply A Y x hxY (ω i j)]
    exact (hη i j A hCoord x ⟨hBase, hUn⟩ hxA hZ).symm
  have hxR : x ∈ holomorphicCotangentExtraChartDomain A.chart
      (normalizationComplexOpen ((toricKummerCoverMap ℂ (hBranchRatio ℂ)) ⁻¹ᵁ J.inf W)) := by
    rw [normalizationToricCechAnalyticIntersection_eq J]
    exact hxY
  let ev := normalizationCechBaseCoefficientEvaluation J i (by simp [J]) (A.chart.symm x) hxR.2
  let hi : cechCommonRays J ⊆ chartFacets i := fun _ hm => mem_cechCommonRays.mp hm i (by simp [J])
  let cov := toricFaceComplexCovector hi ev (b i j)
  have hAlg : E (normalizationToricCechAnalytificationSection J hJ (b' i j)) = φ • cov := by
    change normalizationAnalyticCotangentChartEvaluation A Y x hxY _ = _
    rw [normalizationToricCechAnalytificationSection_evaluate]
    have h := normalizationCechRegularCotangentLift_evaluation J i (by simp [J]) A x hxR x hZ a (b i j)
    let proj := normalizationProjectionInVertex i ∘ A.chart.symm
    have hNear : proj =ᶠ[𝓝 x] id := by
      filter_upwards [A.chart.open_target.eventually_mem hxA] with y hy
      exact (hCoord (A.chart.symm y) (A.chart.map_target hy)).trans (A.chart.right_inv hy)
    change _ = φ • cov.comp (fderiv ℂ proj x) at h
    rw [hNear.fderiv_eq, fderiv_id, ContinuousLinearMap.comp_id] at h
    exact h
  have hComp : v i j x = cov + toricAnalyticCovectorCechDZero (D a) p i j x := by
    have hEv := normalizationCechBaseCoefficientEvaluation_chart J i (by simp [J]) (A.chart.symm x) hxR.2 x hZ
    exact toricRegularCovectorCech_compare_constant (D a) i j z hz (v i j) (p i) (p j) (C i j)
      (hLaurent i j z hz) (b i j) (hConst i j) ev hi hEv
  have hBdry := normalizationCotangentCechVertexBoundary_quotient a s (fun k => p k + r k) hs
    i j x hx A hIndex hCoord hZ hxY
  have hFinal : E (ω i j) =
      E (normalizationToricCechAnalytificationSection J hJ (b' i j) +
        modulePresheafCechDifferentialZero P U τ i j) := by
    rw [map_add]
    apply smul_right_injective Ω (inv_ne_zero hφ)
    change φ⁻¹ • E (ω i j) =
      φ⁻¹ • (E (normalizationToricCechAnalytificationSection J hJ (b' i j)) +
        E (modulePresheafCechDifferentialZero P U τ i j))
    rw [smul_add, hAt, hAlg, smul_smul, inv_mul_cancel₀ hφ, one_smul]
    change η i j x = cov + _
    rw [show φ⁻¹ • E (modulePresheafCechDifferentialZero P U τ i j) =
      toricAnalyticCovectorCechDZero (D a) (fun k => p k + r k) i j x from hBdry,
      toricAnalyticCovectorCechDZero_add_at]
    calc
      η i j x = v i j x + toricAnalyticCovectorCechDZero (D a) r i j x := hReg i j hx
      _ = _ := by rw [hComp, add_assoc]
  have atPoint (y : V) (hy : y = x) (hY : y ∈ holomorphicCotangentExtraChartDomain A.chart Y) :
      normalizationAnalyticCotangentChartEvaluation A Y y hY (ω i j) =
        normalizationAnalyticCotangentChartEvaluation A Y y hY
          (normalizationToricCechAnalytificationSection J hJ (b' i j) +
            modulePresheafCechDifferentialZero P U τ i j) := by
    subst y
    exact hFinal
  exact atPoint _ hAx hxY'

end

end Uniruledness.AbelianCover
