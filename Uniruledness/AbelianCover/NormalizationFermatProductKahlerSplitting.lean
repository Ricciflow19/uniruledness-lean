import Uniruledness.AbelianCover.NormalizationStokes
import Uniruledness.AbelianCover.NormalizationComplexSimplyConnectedConclusion
import Uniruledness.AbelianCover.FermatPowerComplexPoints
import Uniruledness.AbelianCover.FermatPowerManifold
import Uniruledness.AbelianCover.FermatComplexPathConnected
import Uniruledness.AbelianCover.FiniteConvexChartPartitionExistence
import Uniruledness.AbelianCover.ProductDeRhamTwoSplitting

/-!
# Kähler class splitting on the constructed higher-dimensional products
-/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff LinearAlgebra.Projectivization Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev T (m : ℕ) := Fin m → fermatProjectiveComplexCurve
private abbrev W (m : ℕ) := Fin m → ℂ

local instance splitting_projectivizationT2Space : T2Space (ℙ ℂ (Fin 3 → ℂ)) :=
  Uniruledness.AppendixA.complexProjectivization_t2Space (Fin 3)

local instance splitting_normalizationChartedSpace : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance splitting_fermatPowerChartedSpace (m : ℕ) : ChartedSpace (W m) (T m) := fermatPowerChartedSpace m
local instance splitting_fermatPowerAnalyticManifold (m : ℕ) : IsManifold (𝓘(ℝ, W m)) ω (T m) :=
  fermatPower_isManifold m ℝ
local instance splitting_fermatPowerSmoothManifold (m : ℕ) : IsManifold (𝓘(ℝ, W m)) ∞ (T m) :=
  IsManifold.of_le (n := ω) le_top

private abbrev c (p : Z) := chartAt V p

/-- A finite convex refinement of the translation atlas on the actual Fermat power. -/
structure FermatPowerConvexAtlas (m : ℕ) where
  points : Finset (T m)
  chart : points → OpenPartialHomeomorph (T m) (W m)
  selector : T m → points
  mem_source : ∀ q, q ∈ (chart (selector q)).source
  analyticTransition : ∀ j k x, x ∈ ((chart j).symm.trans (chart k)).source →
    AnalyticAt ℂ ((chart j).symm.trans (chart k)) x
  derivative_transition : ∀ j k x, x ∈ ((chart j).symm.trans (chart k)).source →
    fderiv ℂ ((chart j).symm.trans (chart k)) x = ContinuousLinearMap.id ℂ (W m)
  partition : FiniteConvexChartPartition chart
  nativeBall : ∀ j : points, ∃ r : ℝ,
    chart j = ballTargetChart (chartAt (W m) (j : T m)) (chartAt (W m) (j : T m) (j : T m)) r

/-- The finite atlas charts are restrictions of the actual preferred charts. -/
theorem FermatPowerConvexAtlas.nativeToRefined {m : ℕ} (F : FermatPowerConvexAtlas m)
    (p : T m) (j : F.points) (x : W m)
    (hx : x ∈ ((chartAt (W m) p).symm.trans (F.chart j)).source) :
    AnalyticAt ℂ ((chartAt (W m) p).symm.trans (F.chart j)) x := by
  obtain ⟨r,hr⟩ := F.nativeBall j
  rw [hr] at hx ⊢
  exact fermatPowerChartAt_transition_analyticAt m p j x ⟨hx.1,hx.2.1⟩

/-- The reverse transitions to the actual preferred charts are holomorphic. -/
theorem FermatPowerConvexAtlas.refinedToNative {m : ℕ} (F : FermatPowerConvexAtlas m)
    (j : F.points) (p : T m) (x : W m)
    (hx : x ∈ ((F.chart j).symm.trans (chartAt (W m) p)).source) :
    AnalyticAt ℂ ((F.chart j).symm.trans (chartAt (W m) p)) x := by
  obtain ⟨r,hr⟩ := F.nativeBall j
  rw [hr] at hx ⊢
  exact fermatPowerChartAt_transition_analyticAt m j p x ⟨hx.1.2,hx.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite Fermat powers admit finite convex chart covers
with smooth subordinate partitions. -/
theorem exists_fermatPowerConvexAtlas (m : ℕ) : Nonempty (FermatPowerConvexAtlas m) := by
  classical
  let d (q : T m) := chartAt (W m) q
  obtain ⟨K, r, hCover, hAnalytic, ⟨partition⟩⟩ := exists_finite_ballTargetChart_partition
    d id (mem_chart_source (W m)) (fermatPowerChartAt_transition_analyticAt m)
    (fun j => IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, W m)) (n := ∞) (chart_mem_atlas (W m) j))
  let e (q : K) := ballTargetChart (d q) (d q q) (r q)
  refine ⟨⟨K, e, fun p => (hCover p).choose, fun p => (hCover p).choose_spec, hAnalytic, ?_, partition, fun j => ⟨r j,rfl⟩⟩⟩
  · intro j k x hx
    have hOld : x ∈ ((d j).symm.trans (d k)).source := ⟨hx.1.2, hx.2.1⟩
    exact fermatPowerChartAt_transition_fderiv m j k x hOld

private abbrev A {X Y I : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (k : I → OpenPartialHomeomorph X Y) :=
  fun i j x => fderiv ℂ ((k i).symm.trans (k j)) x

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the product of the constructed threefold and any finite Fermat
power, every Kähler class splits as a sum of Kähler classes from the factors. -/
theorem normalizationFermatProductKahlerClass_split {m : ℕ} (F : FermatPowerConvexAtlas m)
    (o : Z) (q : T m)
    (a : AtlasDeRhamTwo (holomorphicProductCharts c F.chart) (A (holomorphicProductCharts c F.chart)))
    (ha : a ∈ kahlerChartClasses (holomorphicProductCharts c F.chart) (A (holomorphicProductCharts c F.chart))) :
    ∃ b : AtlasDeRhamTwo c (A c), ∃ e : AtlasDeRhamTwo F.chart (A F.chart),
      b ∈ kahlerChartClasses c (A c) ∧ e ∈ kahlerChartClasses F.chart (A F.chart) ∧
        productDeRhamTwoAssembly normalizationComplexPoints_chartTransition_analyticAt
          F.analyticTransition (mem_chart_source V) F.mem_source (b, e) = a := by
  letI : SimplyConnectedSpace Z := normalizationComplexPoints_simplyConnected
  letI : LocallyPathConnectedSpace Z := normalizationComplexPoints_locallyPathConnectedSpace
  letI : PathConnectedSpace fermatProjectiveComplexCurve := fermatProjectiveComplexCurve_pathConnectedSpace
  haveI : PathConnectedSpace (T m) := inferInstance
  exact productKahlerClass_eq_assembly normalizationComplexPoints_chartTransition_analyticAt
    F.analyticTransition (mem_chart_source V) F.mem_source F.partition o q a ha

end

end Uniruledness.AbelianCover
