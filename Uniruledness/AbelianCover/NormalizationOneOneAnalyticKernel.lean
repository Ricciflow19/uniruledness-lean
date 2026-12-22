import Uniruledness.AbelianCover.AntiInvariantCurvatureStokes
import Uniruledness.AbelianCover.AntiInvariantTwoFormPositivity
import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.HermitianKahlerLinePositivity
import Uniruledness.AbelianCover.KahlerMetricVolumeWedge
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCohomology
import Uniruledness.AbelianCover.NormalizationKahlerVolumeOrientation
import Uniruledness.AbelianCover.NormalizationStokes
import Uniruledness.AbelianCover.OneOneAnalyticCotangentClass

/-!
# The complex kernel of the curvature-to-cotangent comparison
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Complex Matrix MeasureTheory Set TopologicalSpace
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace LinearAlgebra.Projectivization
  Manifold Matrix.Norms.Elementwise Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev Sheaves := TopCat.Sheaf (ModuleCat ℂ) (TopCat.of Z)

local instance oneOneKernelProjectiveHausdorff (J : Type) [Fintype J] :
    T2Space (ℙ ℂ (J → ℂ)) := Uniruledness.AppendixA.complexProjectivization_t2Space J

local instance oneOneKernelCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance oneOneKernelRealAnalytic : IsManifold (𝓘(ℝ, V)) ω Z := normalizationComplexPoints_isRealManifold
local instance oneOneKernelRealSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top
local instance oneOneKernelHasExt : HasExt.{0} Sheaves := hasExt_of_enoughInjectives _

private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c
private abbrev hSource (q : Z) := mem_chart_source V q
private abbrev hTrans := normalizationComplexPoints_chartTransition_analyticAt

/-- The analytic cotangent comparison on closed real (1,1) forms of
the normalization. -/
def normalizationOneOneAnalyticLinearMap :
    realOneOneChartForms c A →ₗ[ℝ] chartAnalyticCotangentHOne c :=
  chartOneOneAnalyticCotangentLinearMap c hSource hTrans

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the analytic comparison annihilates the complex combination of
two closed real (1,1) forms, both of their real de Rham classes vanish. -/
theorem normalizationOneOneAnalyticKernel_exact_of_kahler
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (background : closedChartTwoForms c A)
    (hH : ∀ i x, x ∈ (c i).target → (H i x).PosDef)
    (hAssoc : ∀ i x, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a b : ℂ,
      background.val i x ![Pi.single j a, Pi.single l b] = (star a * H i x j l * b).im)
    (η ζ : realOneOneChartForms c A)
    (hZero : normalizationOneOneAnalyticLinearMap η + I • normalizationOneOneAnalyticLinearMap ζ = 0) :
    η.val ∈ exactChartTwoForms c A ∧ ζ.val ∈ exactChartTwoForms c A := by
  classical
  obtain ⟨S, U, hU, p, hp⟩ :=
    exists_finite_smoothChartCurvaturePotentials c hSource hTrans η.val η.property
  obtain ⟨T, W, hW, q, hq⟩ :=
    exists_finite_smoothChartCurvaturePotentials c hSource hTrans ζ.val ζ.property
  let D (a : S × T) := U a.1 ⊓ W a.2
  have hD : iSup D = ⊤ := by
    apply top_unique
    intro x _
    have h₁ : x ∈ iSup U := by rw [hU]; trivial
    have h₂ : x ∈ iSup W := by rw [hW]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp h₁
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp h₂
    exact Opens.mem_iSup.mpr ⟨(j, l), hj, hl⟩
  let pp := p.refine (V := D) Prod.fst (fun _ => inf_le_left)
  let qq := q.refine (V := D) Prod.snd (fun _ => inf_le_right)
  have hpp (j : S × T) (i : Z) (x : V) (hx : x ∈ cotangentChartDomain c (D j) i) :
      ContDiffAt ℝ ∞ (pp.potential j ∘ (c i).symm) x :=
    hp j.1 i x (cotangentChartDomain_mono c (show D j ≤ U j.1 from inf_le_left) i hx)
  have hqq (j : S × T) (i : Z) (x : V) (hx : x ∈ cotangentChartDomain c (D j) i) :
      ContDiffAt ℝ ∞ (qq.potential j ∘ (c i).symm) x :=
    hq j.2 i x (cotangentChartDomain_mono c (show D j ≤ W j.2 from inf_le_right) i hx)
  let hDiff (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :=
    (hTrans i j x hx).differentiableAt
  have hEta : normalizationOneOneAnalyticLinearMap η = localCurvaturePotentialDerivedClass hDiff hD pp :=
    chartOneOneAnalyticCotangentClass_eq_of_potentials c hSource hTrans hD η pp
  have hZeta : normalizationOneOneAnalyticLinearMap ζ = localCurvaturePotentialDerivedClass hDiff hD qq :=
    chartOneOneAnalyticCotangentClass_eq_of_potentials c hSource hTrans hD ζ qq
  have hC : localCurvaturePotentialDerivedClass hDiff hD pp +
      I • localCurvaturePotentialDerivedClass hDiff hD qq = 0 :=
    (congrArg₂ (fun a b => a + I • b) hEta hZeta).symm.trans hZero
  obtain ⟨θ, φ, α, β, hη, hζ, hα, hβ⟩ :=
    exists_antiInvariantCurvatureDecomposition hTrans hD η.val ζ.val pp qq hpp hqq hC
  have hCover : (univ : Set Z) ⊆ ⋃ i : Z, (c i).source :=
    fun q _ => mem_iUnion_of_mem q (mem_chart_source V q)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : Z => (c i).source)
    (fun i => (c i).open_source) hCover
  have hCover' : (univ : Set Z) ⊆ ⋃ i : t, (c i).source := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hit, hiy⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem ⟨i, hit⟩ hiy
  obtain ⟨w, hwNonneg, hwOne, hwSupp, hwSmooth⟩ :=
    exists_finite_smooth_chart_partition (fun i : t => c i.val)
      (fun i => IsManifold.chart_mem_maximalAtlas i.val) hCover'
  let b := rayZeroNormalRealBasis 0 toricProjectiveRealBasis
  have hBg : background ∈ realOneOneChartForms c A := by
    intro i x hx u v
    exact hermitianCoordinateTwoForm_complexStructure_invariant (H i x) (background.val i x)
      (hAssoc i x hx) u v
  have hPos (a : closedChartTwoForms c A) (ha : IsAntiInvariantChartTwoForm a)
      (i : t) (x : V) (hx : x ∈ (c i.val).target) (hn : a.val i.val x ≠ 0) :
      0 < coordinateWedgeTwo (background.val i.val x) (coordinateTwoFormPower (a.val i.val x) 2) b := by
    obtain ⟨B, hJ, hDiag, hCross⟩ := exists_hermitianCoordinatePlaneBasis 3 (by simp) (H i.val x)
      (background.val i.val x) (hH i.val x hx) (hAssoc i.val x hx)
    have hVolume := normalizationKahlerVolumeCoordinate_pos 0 (H i.val x) (background.val i.val x)
      (hH i.val x hx) (hAssoc i.val x hx)
    exact antiInvariantTwoForm_square_wedge_pos B b _ _ hn (ha i.val x hx) hJ hDiag hCross hVolume
  exact ⟨oneOneChartForm_exact_of_antiInvariantRepresentative (μ := volume) b Subtype.val w hwNonneg hwOne
      hwSupp (fun i j => (hwSmooth i j).of_le (by simp)) hTrans background η.val α hBg η.property hα θ hη (hPos α hα),
    oneOneChartForm_exact_of_antiInvariantRepresentative (μ := volume) b Subtype.val w hwNonneg hwOne
      hwSupp (fun i j => (hwSmooth i j).of_le (by simp)) hTrans background ζ.val β hBg ζ.property hβ φ hζ (hPos β hβ)⟩

end

end Uniruledness.AbelianCover
