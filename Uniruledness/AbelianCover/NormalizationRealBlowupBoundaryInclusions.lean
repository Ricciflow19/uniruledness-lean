import Uniruledness.AbelianCover.NormalizationRealNormalProjectiveManifold

/-!
# Smooth inclusions of the original and exceptional boundary components
-/

namespace Uniruledness.AbelianCover

open Bundle Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev Y := NormalizationComplexCylinder
private abbrev O := ↥normalizationComplexCylinderFreeOrbit
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev X := NormalizationRealCylinderBlowup
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev J := 𝓘(ℝ, U × U)
private abbrev K := 𝓘(ℝ, V)
private abbrev L := normalizationCylinderHalfSpaceLinearEquiv
private abbrev Lb := normalizationBlowupHalfSpaceLinearEquiv

local instance blowupInclusionsNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance blowupInclusionsNativeSmooth : IsManifold K ω Z := normalizationComplexPoints_isRealManifold
local instance blowupInclusionsNormalCharts : ChartedSpace (U × U) N := normalizationRealNormalProjectiveChartedSpace
local instance blowupInclusionsNormalSmooth : IsManifold J ∞ N := normalizationRealNormalProjective_isManifold
local instance blowupInclusionsAmbientCharts : ChartedSpace H X := normalizationRealBlowupChartedSpace
local instance blowupInclusionsAmbientSmooth : IsManifold I ∞ X := normalizationRealBlowup_isManifold

/-- In an actual natural projective bundle chart the exceptional
inclusion is the smooth linear zero-radius embedding. -/
theorem normalizationRealBlowupExceptionalInclusion_contMDiff : ContMDiff J I ∞ (Sum.inr : N → X) := by
  intro z
  obtain ⟨p, i, hz⟩ := normalizationRealNormalProjectiveChart_cover z
  let c := normalizationRealNormalProjectiveChart p i
  let d := normalizationRealBlowupStandardChart p i
  have hc : c ∈ IsManifold.maximalAtlas J ∞ N :=
    (contDiffGroupoid ∞ J).subset_maximalAtlas ⟨(p, i), rfl⟩
  have hd : d ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨Sum.inr (p, i), rfl⟩
  let f (z : N) : H := ⟨Lb (0, c z), le_rfl⟩
  have hfCoord : ContMDiffOn J 𝓘(ℝ, E) ∞ (fun z : N => Lb (0, c z)) c.source :=
    Lb.contDiff.contMDiff.comp_contMDiffOn (contMDiff_const.contMDiffOn.prodMk_space (contMDiffOn_of_mem_maximalAtlas hc))
  have hf : ContMDiffOn J I ∞ f c.source := by
    have hComp := (I.contMDiffOn_symm (n := ∞)).comp hfCoord
      (show MapsTo (fun z : N => Lb (0, c z)) c.source (range I) from fun z _ => mem_range_self (f z))
    exact hComp.congr (fun z _ => (I.left_inv (f z)).symm)
  have hData (z : N) (hz : z ∈ c.source) : (Sum.inr z : X) ∈ d.source ∧ d (Sum.inr z) = f z := by
    have h := (normalizationRealNormalProjectiveChart_source p i z).mp hz
    have hSrc := (normalizationRealBlowupExceptional_mem_chart_iff p i z).mpr h
    refine ⟨(normalizationRealBlowupStandardChart_source p i).symm ▸ hSrc, I.injective ?_⟩
    rw [normalizationRealBlowupStandardChart_apply, normalizationRealBlowupPartialChart_exceptional_apply p i z hSrc]
    change _ = Lb (0, normalizationRealNormalProjectiveChart p i z)
    rw [normalizationRealNormalProjectiveChart_apply p i z hz]
  have hInv := (contMDiffOn_symm_of_mem_maximalAtlas hd).comp hf
    (fun z hz => by
      change f z ∈ d.target
      rw [← (hData z hz).2]
      exact d.map_source (hData z hz).1)
  have hInclusion : ContMDiffOn J I ∞ (Sum.inr : N → X) c.source :=
    hInv.congr (fun z hz => by
      change Sum.inr z = d.symm (f z)
      rw [← (hData z hz).2, d.left_inv (hData z hz).1])
  exact hInclusion.contMDiffAt (c.open_source.mem_nhds hz)

private def outerPoint (z : Z) : Y := (z, ⟨1, by norm_num⟩)

/-- The entire positive-time half of a chosen upper cylinder chart
is a free sheet. -/
def normalizationRealBlowupOuterFreeSheet (A : NormalizationComplexAnalyticChart) (z : Z) (hz : z ∈ A.chart.source) :
    NormalizationCylinderFreeSheet := by
  let c := normalizationComplexCylinderHalfChart A true
  let S : Opens Y := ⟨c.source ∩ (fun x : Y => x.2.val) ⁻¹' Ioi (0 : ℝ),
    c.open_source.inter (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd))⟩
  have hSrc : outerPoint z ∈ c.source :=
    (normalizationComplexCylinderHalfChart_source A true _).mpr
      ⟨hz, by norm_num [outerPoint, normalizationCylinderInwardTime, normalizationCylinderTimeSlope]⟩
  refine ⟨A, true, S, inter_subset_left, ?_, ⟨outerPoint z, hSrc, by norm_num [outerPoint]⟩⟩
  apply Set.disjoint_left.mpr
  intro x hx hX
  have ht : 0 < x.2.val := hx.2
  have ht' : 0 < -x.2.val := hX.2
  linarith

theorem normalizationRealBlowupOuterFreeSheet_apply (A : NormalizationComplexAnalyticChart) (z : Z)
    (hz : z ∈ A.chart.source) (y : Z) (hy : y ∈ A.chart.source) :
    normalizationRealBlowupOuterInclusion y ∈ (normalizationRealBlowupOuterFreeSheet A z hz).blowupChart.source ∧
      I ((normalizationRealBlowupOuterFreeSheet A z hz).blowupChart (normalizationRealBlowupOuterInclusion y)) =
        L (0, normalizationCylinderSideLinear true (A.chart y)) := by
  let B := normalizationRealBlowupOuterFreeSheet A z hz
  let x := outerPoint y
  have hx : x ∈ B.domain := by
    refine ⟨(normalizationComplexCylinderHalfChart_source A true x).mpr
      ⟨hy, by norm_num [x, outerPoint, normalizationCylinderInwardTime, normalizationCylinderTimeSlope]⟩, by norm_num [x, outerPoint]⟩
  let a : O := ⟨normalizationComplexCylinderPositiveBoundary y,
    (normalizationComplexCylinderOrbitProjection_mem_free_iff x).mpr (B.free hx)⟩
  have hEq : normalizationRealBlowupOuterInclusion y = Sum.inl a := rfl
  refine ⟨hEq.symm ▸ (B.blowupChart_source_inl a).mpr ⟨x, hx, rfl⟩, ?_⟩
  rw [hEq, B.blowupChart_apply x hx a rfl, normalizationComplexCylinderHalfChart_apply]
  change L (normalizationCylinderInwardTime true 1, normalizationCylinderSideLinear true (A.chart y)) = _
  norm_num [normalizationCylinderInwardTime, normalizationCylinderTimeSlope]

/-- The positive face of the actual resolution is a smooth inclusion
of the original native complex normalization. -/
theorem normalizationRealBlowupOuterInclusion_contMDiff : ContMDiff K I ∞ normalizationRealBlowupOuterInclusion := by
  intro z
  let A := (normalizationComplexPoint_has_analyticChart z).choose
  have hz : z ∈ A.chart.source := (normalizationComplexPoint_has_analyticChart z).choose_spec
  let c := A.chart
  let B := normalizationRealBlowupOuterFreeSheet A z hz
  let d := B.blowupChart
  have hc : c ∈ IsManifold.maximalAtlas K ∞ Z :=
    (contDiffGroupoid ∞ K).subset_maximalAtlas (mem_range_self z)
  have hd : d ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨Sum.inl B, rfl⟩
  let f (y : Z) : H := ⟨L (0, normalizationCylinderSideLinear true (c y)), le_rfl⟩
  have hfCoord : ContMDiffOn K 𝓘(ℝ, E) ∞ (fun y : Z => L (0, normalizationCylinderSideLinear true (c y))) c.source :=
    L.contDiff.contMDiff.comp_contMDiffOn (contMDiff_const.contMDiffOn.prodMk_space
      ((normalizationCylinderSideLinear true).contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)))
  have hf : ContMDiffOn K I ∞ f c.source := by
    have hComp := (I.contMDiffOn_symm (n := ∞)).comp hfCoord
      (show MapsTo (fun y : Z => L (0, normalizationCylinderSideLinear true (c y))) c.source (range I) from
        fun y _ => mem_range_self (f y))
    exact hComp.congr (fun y _ => (I.left_inv (f y)).symm)
  have hData (y : Z) (hy : y ∈ c.source) : normalizationRealBlowupOuterInclusion y ∈ d.source ∧
      d (normalizationRealBlowupOuterInclusion y) = f y := by
    have h := normalizationRealBlowupOuterFreeSheet_apply A z hz y hy
    exact ⟨h.1, I.injective h.2⟩
  have hInv := (contMDiffOn_symm_of_mem_maximalAtlas hd).comp hf
    (fun y hy => by
      change f y ∈ d.target
      rw [← (hData y hy).2]
      exact d.map_source (hData y hy).1)
  have hInclusion : ContMDiffOn K I ∞ normalizationRealBlowupOuterInclusion c.source :=
    hInv.congr (fun y hy => by
      change normalizationRealBlowupOuterInclusion y = d.symm (f y)
      rw [← (hData y hy).2, d.left_inv (hData y hy).1])
  exact hInclusion.contMDiffAt (c.open_source.mem_nhds hz)

end

end Uniruledness.AbelianCover
