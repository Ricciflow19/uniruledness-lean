import Uniruledness.AbelianCover.ToricVertexCurvaturePotentials
import Uniruledness.AbelianCover.ToricCotangentCechHOneConstant
import Uniruledness.AbelianCover.LocalCurvaturePotentialOperations
import Uniruledness.AbelianCover.AntiInvariantCurvatureStokes
import Uniruledness.AbelianCover.AntiInvariantTwoFormPositivity
import Uniruledness.AbelianCover.NormalizationKahlerVolumeOrientation
import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.HermitianMatrixFromKahlerForm
import Uniruledness.AbelianCover.ToricNefBasisKahlerClasses
import Uniruledness.AbelianCover.NormalizationComplexCubicTopology

/-!
# The real curvature comparison on the toric vertex cover
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Complex Matrix MeasureTheory Set TopologicalSpace Uniruledness.AppendixA
open scoped BigOperators ComplexOrder ContDiff LinearAlgebra.Projectivization Manifold Topology

noncomputable section

private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev C := toricComplexVertexChart
private abbrev U := toricAnalyticVertexOpen
private abbrev A := holomorphicAtlasDerivative C
private abbrev P := holomorphicCotangentPresheaf C
private abbrev Forms := realOneOneChartForms C A

local instance toricOneOneProjectiveHausdorff (J : Type) [Fintype J] :
    T2Space (ℙ ℂ (J → ℂ)) := complexProjectivization_t2Space J
local instance toricOneOneCompact : CompactSpace Y :=
  normalizationComplexProjection_surjective.compactSpace normalizationComplexProjection_continuous
local instance toricOneOneCharted : ChartedSpace V Y := toricComplexAnalyticChartedSpace
local instance toricOneOneRealAnalytic : IsManifold (𝓘(ℝ,V)) ω Y := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i,rfl⟩ := he
  obtain ⟨j,rfl⟩ := he'
  intro x hx
  have hR : AnalyticAt ℝ ((C i).symm.trans (C j)) x :=
    (toricComplexVertexChart_transition_analyticAt i j x hx.1).restrictScalars
  exact hR.contDiffAt.contDiffWithinAt
local instance toricOneOneRealSmooth : IsManifold (𝓘(ℝ,V)) ∞ Y := IsManifold.of_le (n := ω) le_top
local instance toricOneOneHasExt : HasExt.{0} (TopCat.Sheaf (ModuleCat ℂ) (TopCat.of Y)) :=
  hasExt_of_enoughInjectives _

private theorem hTrans (i j : MaximalChart) (x : V) (hx : x ∈ ((C i).symm.trans (C j)).source) :
    AnalyticAt ℂ ((C i).symm.trans (C j)) x :=
  toricComplexVertexChart_transition_analyticAt i j x hx

private abbrev hDiff (i j : MaximalChart) (x : V) (hx : x ∈ ((C i).symm.trans (C j)).source) :=
  (hTrans i j x hx).differentiableAt

private def potentials (η : Forms) : LocalCurvaturePotentials C U η.val.val :=
  (exists_toricVertexCurvaturePotentials η.val η.property).choose

private theorem potentials_smooth (η : Forms) (j i : MaximalChart) (x : V)
    (hx : x ∈ cotangentChartDomain C (U j) i) :
    ContDiffAt ℝ ∞ ((potentials η).potential j ∘ (C i).symm) x :=
  (exists_toricVertexCurvaturePotentials η.val η.property).choose_spec j i x hx

private def cotangentClass (η : Forms) : ModulePresheafCechHOne P U :=
  localCurvaturePotentialCechClass hDiff (potentials η)

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cotangentClass_add (η ζ : Forms) :
    cotangentClass (η + ζ) = cotangentClass η + cotangentClass ζ :=
  (localCurvaturePotentialCechClass_eq hDiff (potentials (η+ζ)) ((potentials η).add (potentials ζ))).trans
    (localCurvaturePotentialCechClass_add hDiff (potentials η) (potentials ζ))

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cotangentClass_smul (r : ℝ) (η : Forms) :
    cotangentClass (r • η) = (r : ℂ) • cotangentClass η :=
  (localCurvaturePotentialCechClass_eq hDiff (potentials (r • η)) ((potentials η).smul r)).trans
    (localCurvaturePotentialCechClass_smul hDiff r (potentials η))

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Real closed (1,1) forms on the toric seed map linearly to the
three complex Laurent coordinates of their analytic cotangent class. -/
def toricOneOneCotangentCoordinates : Forms →ₗ[ℝ] V where
  toFun η := toricCotangentCechHOneCoordinates (cotangentClass η)
  map_add' η ζ := by rw [cotangentClass_add,map_add]
  map_smul' r η := by
    rw [cotangentClass_smul,map_smul]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A complex relation among real curvature forms in the three
analytic cotangent coordinates forces both real de Rham classes
to be zero. -/
theorem toricOneOneCotangentCoordinates_kernel (η ζ : Forms)
    (hZero : toricOneOneCotangentCoordinates η + I • toricOneOneCotangentCoordinates ζ = 0) :
    η.val ∈ exactChartTwoForms C A ∧ ζ.val ∈ exactChartTwoForms C A := by
  have hC : cotangentClass η + I • cotangentClass ζ = 0 := by
    apply toricCotangentCechHOneCoordinates_injective
    rw [map_add,map_smul,map_zero]
    exact hZero
  let hCover := toricAnalyticVertexOpen_iSup
  let F := (topologicalModuleCechHOneToDerived (K := ℂ) (T := TopCat.of Y) U
    (holomorphicCotangentSheaf C) hCover).val
  have hDerived : localCurvaturePotentialDerivedClass hDiff hCover (potentials η) +
      I • localCurvaturePotentialDerivedClass hDiff hCover (potentials ζ) = 0 := by
    change F (cotangentClass η) + I • F (cotangentClass ζ) = 0
    rw [← map_smul,← map_add,hC,map_zero]
  obtain ⟨θ,φ,α,β,hη,hζ,hα,hβ⟩ :=
    exists_antiInvariantCurvatureDecomposition hTrans hCover η.val ζ.val (potentials η) (potentials ζ)
      (potentials_smooth η) (potentials_smooth ζ) hDerived
  obtain ⟨background,hBg,hPositive,_⟩ := toricNefBasisChernClass_positiveCombination_mem_kahler
    (fun _ => 1) (fun _ => zero_lt_one)
  have hChartCover : (univ : Set Y) ⊆ ⋃ i : MaximalChart, (C i).source := by
    intro q _
    have h : q ∈ iSup U := by rw [hCover]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
    exact mem_iUnion_of_mem i hi
  obtain ⟨w,hwNonneg,hwOne,hwSupp,hwSmooth⟩ :=
    exists_finite_smooth_chart_partition C (fun i => IsManifold.subset_maximalAtlas (mem_range_self i)) hChartCover
  let b := rayZeroNormalRealBasis 0 toricProjectiveRealBasis
  let H (i : MaximalChart) (x : V) := hermitianMatrixFromKahlerForm (background.val i x)
  have hPos (a : closedChartTwoForms C A) (ha : IsAntiInvariantChartTwoForm a)
      (i : MaximalChart) (x : V) (hx : x ∈ (C i).target) (hn : a.val i x ≠ 0) :
      0 < coordinateWedgeTwo (background.val i x) (coordinateTwoFormPower (a.val i x) 2) b := by
    have hH := hermitianMatrixFromKahlerForm_posDef (background.val i x) (hBg i x hx) (hPositive i x hx)
    have hAssoc := hermitianMatrixFromKahlerForm_assoc (background.val i x) (hBg i x hx)
    obtain ⟨B,hJ,hDiag,hCross⟩ := exists_hermitianCoordinatePlaneBasis 3 (by simp) (H i x)
      (background.val i x) hH hAssoc
    have hVol := normalizationKahlerVolumeCoordinate_pos 0 (H i x) (background.val i x) hH hAssoc
    exact antiInvariantTwoForm_square_wedge_pos B b _ _ hn (ha i x hx) hJ hDiag hCross hVol
  exact ⟨oneOneChartForm_exact_of_antiInvariantRepresentative (μ := volume) b id w hwNonneg hwOne
      hwSupp hwSmooth hTrans background η.val α hBg η.property hα θ hη (hPos α hα),
    oneOneChartForm_exact_of_antiInvariantRepresentative (μ := volume) b id w hwNonneg hwOne
      hwSupp hwSmooth hTrans background ζ.val β hBg ζ.property hβ φ hζ (hPos β hβ)⟩

end
end Uniruledness.AbelianCover
