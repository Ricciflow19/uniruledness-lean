import Uniruledness.AbelianCover.ExplicitBranchBoundary
import Uniruledness.AbelianCover.ToricComplexOverlapEvaluation
import Uniruledness.AbelianCover.NormalizationUnramifiedAnalyticCharts
import Uniruledness.AbelianCover.NormalizationComplexZariskiOpens

/-!
# Normal coordinates over the exceptional toric boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a toric vertex chart, a complex point lies on ray zero precisely
when the chart contains that ray and the corresponding coordinate vanishes. -/
theorem toricComplexChartEvaluation_mem_rayZero_iff (i : MaximalChart) (z : V) :
    (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) (IsLocalRing.closedPoint ℂ) ∈
      rayBoundarySet ℂ 0 ↔ ∃ k : Fin 3, chartFacet i k = 0 ∧ z k = 0 := by
  let e := toricComplexChartEvaluation i z
  have hSpec : complexAffinePoint z ≫ hBranchPolynomialChart ℂ i =
      Spec.map (CommRingCat.ofHom e) ≫ maximalChartInclusion ℂ i := by
    rw [hBranchPolynomialChart, ← Category.assoc, complexAffinePoint, ← Spec.map_comp]
    rfl
  rw [hSpec]
  change maximalChartInclusion ℂ i (Spec.map (CommRingCat.ofHom e) (IsLocalRing.closedPoint ℂ)) ∈ _ ↔ _
  rw [maximalChartInclusion_mem_rayBoundarySet_iff]
  let t : faceScheme ℂ (chartFacets i) := Spec.map (CommRingCat.ofHom e) (IsLocalRing.closedPoint ℂ)
  constructor
  · intro h
    have hRay : (0 : Fin 6) ∈ chartFacets i := by
      by_contra hNot
      rw [chartRayZero_eq_empty_of_notMem ℂ Finset.Subset.rfl hNot] at h
      exact h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hRay
    refine ⟨k, hk, ?_⟩
    change t ∈ chartRayZero ℂ Finset.Subset.rfl 0 at h
    rw [← hk] at h
    have hZ : e (rayEquation ℂ Finset.Subset.rfl (chartFacet i k)) = 0 := by
      change t ∈ PrimeSpectrum.zeroLocus {rayEquation ℂ Finset.Subset.rfl (chartFacet i k)} at h
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at h
      change e (rayEquation ℂ Finset.Subset.rfl (chartFacet i k)) ∈ (IsLocalRing.closedPoint ℂ).asIdeal at h
      rw [show IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) from Subsingleton.elim _ _] at h
      exact h
    change MvPolynomial.aeval z (maximalChartRingEquiv ℂ i (rayEquation ℂ Finset.Subset.rfl (chartFacet i k))) = 0 at hZ
    rwa [maximalChartRingEquiv_rayEquation, MvPolynomial.aeval_X] at hZ
  · rintro ⟨k, hk, hZ⟩
    change t ∈ chartRayZero ℂ Finset.Subset.rfl 0
    rw [← hk]
    change t ∈ PrimeSpectrum.zeroLocus {rayEquation ℂ Finset.Subset.rfl (chartFacet i k)}
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change e (rayEquation ℂ Finset.Subset.rfl (chartFacet i k)) ∈ (IsLocalRing.closedPoint ℂ).asIdeal
    rw [show IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) from Subsingleton.elim _ _]
    change MvPolynomial.aeval z (maximalChartRingEquiv ℂ i (rayEquation ℂ Finset.Subset.rfl (chartFacet i k))) = 0
    rwa [maximalChartRingEquiv_rayEquation, MvPolynomial.aeval_X]

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- All four branch equations are nonzero when the ray-zero coordinate
in a toric vertex chart vanishes. -/
theorem toricComplexVertexMap_rayZero_mem_branchComplement
    (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0) (z : V) (hz : z k = 0) :
    toricComplexVertexMap i z ∈ toricComplexBranchComplement := by
  apply (toricComplexBranchComplement_chart i (toricComplexVertexMap i)
    (toricComplexVertexMap_schemePoint i) z).mpr
  intro b
  let e : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval z).toRingHom
  have hZ : e (MvPolynomial.X k) = 0 := by
    change MvPolynomial.aeval (R := ℂ) z (MvPolynomial.X k) = 0
    rw [MvPolynomial.aeval_X, hz]
  have h := hBranchSection_map_eq_one_on_rayZero b i k hk e hZ
  exact h.trans_ne (by norm_num)

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over the exceptional boundary, the normalization has holomorphic
coordinates given by the toric base, including its normal coordinate. -/
theorem normalizationComplexPoint_has_rayZeroProjectionChart
    (q : normalizationComplexPoints) (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = 0)
    (z : V) (hz : z k = 0) (hq : normalizationComplexProjection q = toricComplexVertexMap i z) :
    ∃ A : NormalizationComplexAnalyticChart, q ∈ A.chart.source ∧ A.chart q = z ∧
      (∀ v ∈ A.chart.target, normalizationComplexProjection (A.chart.symm v) = toricComplexVertexMap i v) := by
  have hComplement : normalizationComplexProjection q ∈ toricComplexBranchComplement :=
    hq.symm ▸ toricComplexVertexMap_rayZero_mem_branchComplement i k hk z hz
  obtain ⟨A, hA, _, _, hProjection⟩ :=
    normalizationComplexPoint_has_unramified_analyticProjectionChart_in_vertex q hComplement i z hq
  have hCenter := hProjection (A.chart q) (A.chart.map_source hA)
  rw [A.chart.left_inv hA, hq] at hCenter
  exact ⟨A, hA, (toricComplexVertexMap_openEmbedding i).injective hCenter.symm, hProjection⟩

section SchemeProjection

local instance projectionChartIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance projectionChartCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev K := Spec (CommRingCat.of ℂ)
private abbrev H := ToricHomogeneousIndex
private abbrev J := Fin 4
private abbrev E := toricProjectiveEmbedding ℂ
private abbrev P := normalizationComplexProjectiveEmbedding
private abbrev proj := pullback.fst (polynomialProjectiveStructureMap H ℂ) (polynomialProjectiveStructureMap J ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The morphism to the toric base associated to an ordinary point is
the evaluation morphism in its toric vertex chart. -/
theorem normalizationComplexPoint_projectionMorphism_in_vertex (q : normalizationComplexPoints)
    (i : MaximalChart) (z : V) (h : normalizationComplexProjection q = toricComplexVertexMap i z) :
    (normalizationComplexPointEquiv.symm q).val ≫ p = complexAffinePoint z ≫ hBranchPolynomialChart ℂ i := by
  letI : IsClosedImmersion E := toricProjectiveEmbedding_isClosedImmersion ℂ
  let x : K ⟶ Z := (normalizationComplexPointEquiv.symm q).val
  have hX : x ≫ P = complexProjectiveProductPoint q.val := normalizationComplexPointEquiv_symm_comp q
  have hFirst : q.val.1 = (toricComplexVertexMap i z).val :=
    congrArg (fun y : toricComplexPoints => y.val) h
  have hComp : (x ≫ p) ≫ E = (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ E := by
    calc
      (x ≫ p) ≫ E = x ≫ p ≫ E := Category.assoc _ _ _
      _ = x ≫ P ≫ proj := congrArg (fun u => x ≫ u) normalizationComplexProjectiveEmbedding_comp_fst.symm
      _ = (x ≫ P) ≫ proj := (Category.assoc _ _ _).symm
      _ = complexProjectiveSchemePoint H q.val.1 := by
        rw [hX, complexProjectiveProductPoint, pullback.lift_fst]
      _ = (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ E := by
        rw [hFirst, toricComplexVertexMap_schemePoint]
  exact (cancel_mono E).mp hComp

/-- Scheme support after projection is ordinary evaluation in the
toric vertex chart. -/
theorem normalizationComplexPointSupport_projection_in_vertex (q : normalizationComplexPoints)
    (i : MaximalChart) (z : V) (h : normalizationComplexProjection q = toricComplexVertexMap i z) :
    p (normalizationComplexPointSupport q) =
      (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) (IsLocalRing.closedPoint ℂ) :=
  congrArg (fun u : K ⟶ toricScheme ℂ => u (IsLocalRing.closedPoint ℂ))
    (normalizationComplexPoint_projectionMorphism_in_vertex q i z h)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of the boundary preimage has coordinates in which the
preimage is a coordinate hyperplane. -/
theorem normalizationComplexPoint_has_rayZeroNormalCoordinates_of_support
    (q : normalizationComplexPoints) (hQ : p (normalizationComplexPointSupport q) ∈ rayBoundarySet ℂ 0) :
    ∃ (A : NormalizationComplexAnalyticChart) (k : Fin 3), q ∈ A.chart.source ∧ A.chart q k = 0 ∧
      ∀ v ∈ A.chart.target, p (normalizationComplexPointSupport (A.chart.symm v)) ∈ rayBoundarySet ℂ 0 ↔ v k = 0 := by
  obtain ⟨i, z, hz⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1
    (normalizationComplexProjection q)
  have hp : normalizationComplexProjection q = toricComplexVertexMap i z := hz.symm
  rw [normalizationComplexPointSupport_projection_in_vertex q i z hp] at hQ
  obtain ⟨k, hk, h0⟩ := (toricComplexChartEvaluation_mem_rayZero_iff i z).mp hQ
  obtain ⟨A, hA, hCenter, hProj⟩ := normalizationComplexPoint_has_rayZeroProjectionChart q i k hk z h0 hp
  refine ⟨A, k, hA, congrFun hCenter k ▸ h0, ?_⟩
  intro v hv
  rw [normalizationComplexPointSupport_projection_in_vertex _ i v (hProj v hv),
    toricComplexChartEvaluation_mem_rayZero_iff]
  constructor
  · rintro ⟨j, hj, hZ⟩
    have hJ : j = k := chartFacet_injective i (hj.trans hk.symm)
    rwa [hJ] at hZ
  · exact fun h => ⟨k, hk, h⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At each point of a sheet over ray zero, ordinary complex coordinates
identify the full boundary preimage with a coordinate hyperplane. -/
theorem normalizationComplexPoint_has_rayZeroNormalCoordinates
    (s : rayBoundary ℂ 0 ⟶ Z) [IsClosedImmersion s]
    (hs : s ≫ p = rayBoundaryInclusion ℂ 0)
    (q : normalizationComplexPoints) (hq : normalizationComplexPointSupport q ∈ s.ker.support) :
    ∃ (A : NormalizationComplexAnalyticChart) (k : Fin 3), q ∈ A.chart.source ∧ A.chart q k = 0 ∧
      ∀ v ∈ A.chart.target, p (normalizationComplexPointSupport (A.chart.symm v)) ∈ rayBoundarySet ℂ 0 ↔ v k = 0 := by
  have hRange : (s.ker.support : Set Z) = range s := by
    rw [Scheme.Hom.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq]
  obtain ⟨u, hu⟩ : normalizationComplexPointSupport q ∈ range s := hRange ▸ hq
  have hQ : p (normalizationComplexPointSupport q) ∈ rayBoundarySet ℂ 0 := by
    rw [← rayBoundaryInclusion_range ℂ 0]
    exact ⟨u, (congrArg (fun j : rayBoundary ℂ 0 ⟶ toricScheme ℂ => j u) hs).symm.trans (congrArg p hu)⟩
  exact normalizationComplexPoint_has_rayZeroNormalCoordinates_of_support q hQ

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complement of the exceptional preimage is dense in the ordinary
complex topology. -/
theorem normalizationComplexPoint_dense_rayZeroComplement :
    Dense {q : normalizationComplexPoints | p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0} := by
  rw [dense_iff_inter_open]
  intro W hW hN
  obtain ⟨q, hq⟩ := hN
  by_cases hB : p (normalizationComplexPointSupport q) ∈ rayBoundarySet ℂ 0
  · obtain ⟨A, k, hA, h0, hz⟩ := normalizationComplexPoint_has_rayZeroNormalCoordinates_of_support q hB
    let c := A.chart
    let z := c q
    let v (t : ℂ) : V := fun j => z j + if j = k then t else 0
    have hV : Continuous v := continuous_pi fun j => by
      change Continuous (fun t : ℂ => z j + if j = k then t else 0)
      by_cases hj : j = k
      · have hAdd : Continuous (fun t : ℂ => z j + t) := continuous_const.add continuous_id
        exact hAdd.congr fun t => by simp [hj]
      · simpa only [ite_eq_right hj] using (continuous_const : Continuous fun _ : ℂ => z j + 0)
    have hv0 : v 0 = z := by simp [v]
    have hZ : z ∈ c.target := c.map_source hA
    have hInv : c.symm z = q := c.left_inv hA
    have hN : ∀ᶠ w in 𝓝 z, w ∈ c.target ∧ c.symm w ∈ W :=
      (c.open_target.eventually_mem hZ).and
        ((c.continuousAt_symm hZ).eventually (hW.eventually_mem (by rwa [hInv])))
    have hV' : Tendsto v (𝓝[≠] (0 : ℂ)) (𝓝 z) := hv0 ▸ (hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hT : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
    obtain ⟨t, ⟨ht, hu⟩, hn⟩ := ((hV'.eventually hN).and hT).exists
    refine ⟨c.symm (v t), hu, ?_⟩
    change p (normalizationComplexPointSupport (c.symm (v t))) ∉ rayBoundarySet ℂ 0
    rw [hz (v t) ht]
    have hCoord : v t k = t := by
      change z k + (if k = k then t else 0) = t
      rw [ite_eq_left rfl, show z k = 0 from h0, zero_add]
    rwa [hCoord]
  · exact ⟨q, hq, hB⟩

end SchemeProjection

end

end Uniruledness.AbelianCover
