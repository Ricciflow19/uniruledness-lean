import Uniruledness.AppendixA.RestrictionUnits
import Uniruledness.AppendixA.ToricOpens

/-!
# Frames on common-face charts

A trivialization on a maximal chart restricts to a trivialization on
each of its faces. Two maximal-chart frames determine a unit over their
common face.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u
variable (R : Type u) [CommRing R]

local instance (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion R i) :=
  maximalChartInclusion_isOpenImmersion R i

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

/-- Trivializations of a module on all maximal charts of the toric scheme. -/
abbrev MaximalChartFrames (M : (toricScheme R).Modules) :=
  ∀ i : MaximalChart, M.restrict (maximalChartInclusion R i) ≅ structureModule (faceScheme R (chartFacets i))

/-- The frame induced on a face by a maximal chart that contains it. -/
noncomputable def restrictChartFrame {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M)
    (i : MaximalChart) (s : FanFace) (h : s.val ⊆ chartFacets i) :
    M.restrict (toricFaceInclusion R s) ≅ structureModule (faceScheme R s.val) := by
  let f := faceMap R h
  let _ : IsOpenImmersion f := faceMap_isOpenImmersion R (Finset.Subset.rfl : chartFacets i ⊆ _) h
  exact (Scheme.Modules.restrictFunctorCongr (faceMap_comp_maximalChartInclusion R s i h).symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp f (maximalChartInclusion R i)).app M ≪≫
    (Scheme.Modules.restrictFunctor f).mapIso (frames i) ≪≫ Scheme.Modules.restrictUnitIso f

/-- The change of frames from chart `i` to chart `j` on a face lying in both. -/
noncomputable def chartFrameTransition {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M)
    (i j : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) :
    (ChartRing R s.val)ˣ :=
  specStructureModuleIsoUnit ((restrictChartFrame R frames i s hi).symm ≪≫
    restrictChartFrame R frames j s hj)

theorem chartFrameTransition_mul {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M)
    (i j k : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    (hj : s.val ⊆ chartFacets j) (hk : s.val ⊆ chartFacets k) :
    chartFrameTransition R frames i j s hi hj * chartFrameTransition R frames j k s hj hk =
      chartFrameTransition R frames i k s hi hk := by
  simp only [chartFrameTransition, specStructureModuleIsoUnit, ← map_mul]
  exact congrArg (Units.map (Scheme.ΓSpecIso (CommRingCat.of (ChartRing R s.val))).hom.hom.toMonoidHom)
    (structureModuleIsoUnit_changeFrame (restrictChartFrame R frames i s hi)
      (restrictChartFrame R frames j s hj) (restrictChartFrame R frames k s hk))

/-- The unit on the full intersection of two maximal charts. -/
noncomputable def overlapFrameUnit {M : (toricScheme R).Modules} (frames : MaximalChartFrames R M)
    (i j : MaximalChart) : (ChartRing R (chartOverlap i j))ˣ :=
  chartFrameTransition R frames i j (overlapFace i j) Finset.inter_subset_left Finset.inter_subset_right

end Uniruledness.AppendixA
