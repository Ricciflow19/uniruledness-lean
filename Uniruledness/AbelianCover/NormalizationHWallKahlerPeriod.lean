import Uniruledness.AbelianCover.FermatCurveDeRhamIntegral
import Uniruledness.AbelianCover.HolomorphicAtlasFormPullback
import Uniruledness.AbelianCover.NormalizationHWallFermatCurve

/-!
# The Kähler period of the Fermat component over the H wall
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

namespace FermatCurveIntegrationAtlas

variable (F : FermatCurveIntegrationAtlas) {I : Type*} (C : I → NormalizationComplexAnalyticChart)

private abbrev c (i : I) := (C i).chart

/-- The H-wall lift gives a holomorphic map to every analytic chart family
of the normalization. -/
theorem hWall_holomorphicAtlasMap : HolomorphicAtlasMap F.chart (c C) hWallFermatLift where
  continuous := hWallFermatLift_continuous
  analyticAt i j x hx hj := hWallFermatLift_chart_analyticAt (F.analysisChart i) (C j) x hx hj

theorem hWall_chartTransition_analyticAt (i j : I) (x : V)
    (hx : x ∈ ((c C i).symm.trans (c C j)).source) :
    AnalyticAt ℂ ((c C i).symm.trans (c C j)) x :=
  (C i).transition_analyticAt (C j) x hx.1 hx.2

private theorem hWall_immersion (i : F.indices) (j : I) (x : ℂ)
    (hx : x ∈ (F.chart i).target) (hj : hWallFermatLift ((F.chart i).symm x) ∈ (c C j).source) :
    Function.Injective (fderiv ℂ (c C j ∘ hWallFermatLift ∘ (F.chart i).symm) x) := by
  let L := fderiv ℂ (c C j ∘ hWallFermatLift ∘ (F.chart i).symm) x
  have hL : L 1 ≠ 0 := hWallFermatLift_chart_fderiv_one_ne_zero (F.analysisChart i) (C j) x hx hj
  intro a b hab
  have hZero : L ((a - b) • (1 : ℂ)) = 0 := by rw [smul_eq_mul, mul_one, L.map_sub, hab, sub_self]
  rw [L.map_smul, smul_eq_zero] at hZero
  exact sub_eq_zero.mp (hZero.resolve_right hL)

variable (hCover : ∀ q : Z, ∃ i, q ∈ (c C i).source)

/-- Pull a real degree-two class back along the H-wall Fermat curve. -/
def hWallPullback :
    AtlasDeRhamTwo (c C) (holomorphicAtlasDerivative (c C)) →ₗ[ℝ]
      AtlasDeRhamTwo F.chart (holomorphicAtlasDerivative F.chart) :=
  HolomorphicAtlasMap.deRhamTwoPullback (F.hWall_holomorphicAtlasMap C)
    F.transition_analyticAt (FermatCurveIntegrationAtlas.hWall_chartTransition_analyticAt C) (fun q => (hCover q).choose_spec)

/-- The period of a class on the H-wall Fermat curve. -/
def hWallPeriod : AtlasDeRhamTwo (c C) (holomorphicAtlasDerivative (c C)) →ₗ[ℝ] ℝ :=
  F.integral.comp (F.hWallPullback C hCover)

theorem hWallPeriod_pos_of_kahler {a : AtlasDeRhamTwo (c C) (holomorphicAtlasDerivative (c C))}
    (ha : a ∈ kahlerChartClasses (c C) (holomorphicAtlasDerivative (c C))) :
    0 < F.hWallPeriod C hCover a := by
  apply F.integral_pos_of_kahler
  exact HolomorphicAtlasMap.deRhamTwoPullback_mem_kahler (F.hWall_holomorphicAtlasMap C)
    F.transition_analyticAt (FermatCurveIntegrationAtlas.hWall_chartTransition_analyticAt C) (fun q => (hCover q).choose_spec)
    (F.hWall_immersion C) ha

end FermatCurveIntegrationAtlas

end

end Uniruledness.AbelianCover
