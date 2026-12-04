import Uniruledness.AppendixA.ToricTriviality

/-!
# Generating sections of geometric line bundles

A line bundle has a global section trivializing each maximal chart,
with the section allowed to depend on the chart, exactly when its three
Cartier coordinates are nonnegative.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u
variable (K : Type u) [Field K]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

/-- Each maximal chart admits a trivialization given by a global section of the module. -/
def HasGlobalSectionFrames (M : (toricScheme K).Modules) : Prop :=
  ∀ i, ∃ x : Γ(M, ⊤),
    IsIso ((Scheme.Modules.restrictFunctor (maximalChartInclusion K i)).map (globalSectionHom M x))

/-- The chart-generation criterion for global sections of a geometric line bundle. -/
theorem lineBundleCoordinates_chartGenerators_iff_nonnegative (K : Type u) [Field K]
    (M : (toricScheme K).Modules) [M.IsQuasicoherent] (h : HasLocalFrames M) :
    (∀ i, ∃ x : Γ(M, ⊤),
      maximalChartSectionCoordinate K (maximalChartFramesOfLocalFrames K M h) x i = 1) ↔
      0 ≤ (lineBundleCoordinates K M h).x ∧
      0 ≤ (lineBundleCoordinates K M h).y ∧
      0 ≤ (lineBundleCoordinates K M h).z := by
  let frames := maximalChartFramesOfLocalFrames K M h
  let c := maximalChartFramesCocycle K frames
  let E := globalSectionsEquivCocycle K frames
  refine Iff.trans ?_ c.hasChartGenerators_iff_coordinates
  constructor
  · intro hs i
    obtain ⟨x, hx⟩ := hs i
    exact ⟨E x, hx⟩
  · intro hs i
    obtain ⟨σ, hσ⟩ := hs i
    refine ⟨E.symm σ, ?_⟩
    exact (congrArg (fun y : c.Section => y.onChart i) (E.apply_symm_apply σ)).trans hσ

set_option backward.isDefEq.respectTransparency false in
/-- The existence of global sections trivializing the maximal charts is detected by Cartier coordinates. -/
theorem hasGlobalSectionFrames_iff_nonnegative
    (M : (toricScheme K).Modules) [M.IsQuasicoherent] (h : HasLocalFrames M) :
    HasGlobalSectionFrames K M ↔
      0 ≤ (lineBundleCoordinates K M h).x ∧
      0 ≤ (lineBundleCoordinates K M h).y ∧
      0 ≤ (lineBundleCoordinates K M h).z := by
  let frames := maximalChartFramesOfLocalFrames K M h
  let c := maximalChartFramesCocycle K frames
  let E := globalSectionsEquivCocycle K frames
  rw [← lineBundleCoordinates_chartGenerators_iff_nonnegative K M h]
  constructor
  · intro H i
    obtain ⟨x, hx⟩ := H i
    obtain ⟨u, hu⟩ := (chartSectionHom_isIso_iff_isUnit K frames x i).mp hx
    let a := chartUnitScalar K u
    let σ := (E x).scale (↑a⁻¹ : K)
    refine ⟨E.symm σ, ?_⟩
    have hs := congrArg (fun z : c.Section => z.onChart i) (E.apply_symm_apply σ)
    change maximalChartSectionCoordinate K frames (E.symm σ) i = 1
    refine hs.trans ?_
    change algebraMap K (ChartRing K (chartFacets i)) (↑a⁻¹ : K) *
      maximalChartSectionCoordinate K frames x i = 1
    rw [← hu, maximalChartUnit_eq_scalar K i u, chartMonomialUnit_zero_exponent]
    change algebraMap K (ChartRing K (chartFacets i)) (↑a⁻¹ : K) *
      algebraMap K (ChartRing K (chartFacets i)) (a : K) = 1
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  · intro H i
    obtain ⟨x, hx⟩ := H i
    refine ⟨x, (chartSectionHom_isIso_iff_isUnit K frames x i).mpr ?_⟩
    change IsUnit (maximalChartSectionCoordinate K frames x i)
    rw [hx]
    exact isUnit_one

end Uniruledness.AppendixA
