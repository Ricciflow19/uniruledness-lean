import Uniruledness.AbelianCover.KahlerMetricFromCompatibleAtlas
import Uniruledness.AbelianCover.NormalizationFermatProductKahlerSplitting
import Uniruledness.AbelianCover.RiemannianProductSelfModel

/-!
# Every product Kähler form defines a native smooth Riemannian metric
-/

namespace Uniruledness.AbelianCover

open Bundle ContinuousAlternatingMap Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev W (m : ℕ) := Fin m → ℂ
private abbrev E (m : ℕ) := V × W m
private abbrev X (m : ℕ) := Z × T m

local instance nativeKahlerCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance nativeKahlerSmooth : IsManifold 𝓘(ℝ,V) ω Z := normalizationComplexPoints_isRealManifold
local instance nativeKahlerPowerCharts (m : ℕ) : ChartedSpace (W m) (T m) := fermatPowerChartedSpace m
local instance nativeKahlerPowerSmooth (m : ℕ) : IsManifold 𝓘(ℝ,W m) ω (T m) := fermatPower_isManifold m ℝ
local instance nativeKahlerProductCharts (m : ℕ) : ChartedSpace (E m) (X m) := productSelfChartedSpace
local instance nativeKahlerProductAnalytic (m : ℕ) : IsManifold 𝓘(ℝ,E m) ω (X m) := productSelf_isManifold
local instance nativeKahlerProductSmooth (m : ℕ) : IsManifold 𝓘(ℝ,E m) ∞ (X m) := IsManifold.of_le (n := ω) le_top

private abbrev c (p : Z) := chartAt V p
private abbrev b {m : ℕ} (p : T m) := chartAt (W m) p
private abbrev C {m : ℕ} (F : FermatPowerConvexAtlas m) := holomorphicProductCharts c F.chart
private abbrev preferred {m : ℕ} (p : X m) := chartAt (E m) p
private abbrev A {M Y J : Type*} [TopologicalSpace M] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (d : J → OpenPartialHomeomorph M Y) := fun i j x => fderiv ℂ ((d i).symm.trans (d j)) x

private abbrev preferIndex {m : ℕ} {F : FermatPowerConvexAtlas m} (i : Z × F.points) : X m := (i.1,i.2)
private abbrev Metric (m : ℕ) := ContMDiffRiemannianMetric 𝓘(ℝ,E m) ∞ (E m) (TangentSpace (M := X m) 𝓘(ℝ,E m))

private theorem product_chartTransition_analyticAt {m : ℕ} (p q : X m) (x : E m)
    (hx : x ∈ ((preferred p).symm.trans (preferred q)).source) :
    AnalyticAt ℂ ((preferred p).symm.trans (preferred q)) x :=
  holomorphicProductCharts_transition_analyticAt c b normalizationComplexPoints_chartTransition_analyticAt
    (fermatPowerChartAt_transition_analyticAt m) p q x hx

private theorem product_preferredToRefined_analyticAt {m : ℕ} (F : FermatPowerConvexAtlas m)
    (p : X m) (i : Z × F.points) (x : E m)
    (hx : x ∈ ((preferred p).symm.trans (C F i)).source) :
    AnalyticAt ℂ ((preferred p).symm.trans (C F i)) x := by
  have h₁ : x.1 ∈ ((c p.1).symm.trans (c i.1)).source := ⟨hx.1.1,hx.2.1⟩
  have h₂ : x.2 ∈ ((b p.2).symm.trans (F.chart i.2)).source := ⟨hx.1.2,hx.2.2⟩
  exact ((normalizationComplexPoints_chartTransition_analyticAt p.1 i.1 x.1 h₁).comp analyticAt_fst).prod
    ((F.nativeToRefined p.2 i.2 x.2 h₂).comp analyticAt_snd)

private theorem product_refinedToPreferred_analyticAt {m : ℕ} (F : FermatPowerConvexAtlas m)
    (i : Z × F.points) (p : X m) (x : E m)
    (hx : x ∈ ((C F i).symm.trans (preferred p)).source) :
    AnalyticAt ℂ ((C F i).symm.trans (preferred p)) x := by
  have h₁ : x.1 ∈ ((c i.1).symm.trans (c p.1)).source := ⟨hx.1.1,hx.2.1⟩
  have h₂ : x.2 ∈ ((F.chart i.2).symm.trans (b p.2)).source := ⟨hx.1.2,hx.2.2⟩
  exact ((normalizationComplexPoints_chartTransition_analyticAt i.1 p.1 x.1 h₁).comp analyticAt_fst).prod
    ((F.refinedToNative i.2 p.2 x.2 h₂).comp analyticAt_snd)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem product_preferredToOwnRefined {m : ℕ} (F : FermatPowerConvexAtlas m)
    (i : Z × F.points) (x : E m) (hx : x ∈ (C F i).target) :
    x ∈ ((preferred (preferIndex i)).symm.trans (C F i)).source ∧
    ((preferred (preferIndex i)).symm.trans (C F i) : E m → E m) =ᶠ[𝓝 x] id := by
  obtain ⟨r,hr⟩ := F.nativeBall i.2
  have hxF : x.2 ∈ (F.chart i.2).target := hx.2
  rw [hr] at hxF
  have hxN : x ∈ (preferred (preferIndex i)).target := ⟨hx.1,hxF.2⟩
  have hInv : (preferred (preferIndex i)).symm x ∈ (C F i).source := by
    change (c i.1).symm x.1 ∈ (c i.1).source ∧ (b (i.2 : T m)).symm x.2 ∈ (F.chart i.2).source
    refine ⟨(c i.1).map_target hx.1,?_⟩
    rw [hr,ballTargetChart_source]
    exact ⟨(b (i.2 : T m)).map_target hxF.2, by
      change b (i.2 : T m) ((b (i.2 : T m)).symm x.2) ∈ Metric.ball _ _
      rw [(b (i.2 : T m)).right_inv hxF.2]
      exact hxF.1⟩
  refine ⟨⟨hxN,hInv⟩,?_⟩
  filter_upwards [(preferred (preferIndex i)).open_target.eventually_mem hxN] with y hy
  have hEq : (C F i : X m → E m) = preferred (preferIndex i) := by
    funext p
    change ((c i.1) p.1,(F.chart i.2) p.2) = ((c i.1) p.1,(b (i.2 : T m)) p.2)
    rw [hr]
    rfl
  change C F i ((preferred (preferIndex i)).symm y) = y
  rw [hEq,(preferred (preferIndex i)).right_inv hy]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every Kähler form on the native product atlas assembles to a genuine
smooth Riemannian metric on the product manifold. Reading the metric in
the preferred chart containing a refined chart recovers its tensor
pointwise on the refined chart. -/
theorem normalizationFermat_exists_nativeKahlerMetric {m : ℕ} (F : FermatPowerConvexAtlas m)
    (η : closedChartTwoForms (C F) (A (C F)))
    (hJ : η ∈ realOneOneChartForms (C F) (A (C F)))
    (hP : ∀ i x, x ∈ (C F i).target → PositiveOnComplexLines (η.val i x)) :
    ∃ G : Metric m, ∀ i x, x ∈ (C F i).target →
      tangentMetricChartForm G (preferIndex i) ((preferred (preferIndex i)).symm x) =
        kahlerMetricBilinearFormMap (η.val i x) := by
  let s (p : X m) : Z × F.points := (p.1,F.selector p.2)
  have hs (p : X m) : p ∈ (C F (s p)).source := ⟨mem_chart_source V p.1,F.mem_source p.2⟩
  obtain ⟨G,hG⟩ := exists_nativeKahlerMetric_of_compatibleAtlas (C F) s
    product_chartTransition_analyticAt
    (holomorphicProductCharts_transition_analyticAt c F.chart normalizationComplexPoints_chartTransition_analyticAt F.analyticTransition)
    (product_preferredToRefined_analyticAt F) (product_refinedToPreferred_analyticAt F) hs η hJ hP
  refine ⟨G,?_⟩
  intro i x hx
  obtain ⟨hOverlap,hNear⟩ := product_preferredToOwnRefined F i x hx
  have h := hG (preferIndex i) i x hOverlap
  let P := (preferred (preferIndex i)).symm.trans (C F i)
  have hVal : P x = x := hNear.self_of_nhds
  have hD : fderiv ℂ P x = ContinuousLinearMap.id ℂ (E m) := by
    exact hNear.fderiv_eq.trans (fderiv_id)
  change tangentMetricChartForm G (preferIndex i) ((preferred (preferIndex i)).symm x) =
    (kahlerMetricBilinearFormMap (η.val i (P x))).bilinearComp ((fderiv ℂ P x).restrictScalars ℝ) ((fderiv ℂ P x).restrictScalars ℝ) at h
  rw [hVal,hD] at h
  rw [h]
  rfl

end

end Uniruledness.AbelianCover
