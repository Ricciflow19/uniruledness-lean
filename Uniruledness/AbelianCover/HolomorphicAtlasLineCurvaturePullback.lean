import Uniruledness.AbelianCover.HolomorphicAtlasFormPullback
import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization

/-!
# Curvature in a local frame after holomorphic pullback
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  {φ : M → N} {s : N → J} {g : J → J → F → ℂ}
  (hφ : HolomorphicAtlasMap c d φ)
  (hC : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hT : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (hs : ∀ p, p ∈ (d (s p)).source)
  (hg : ∀ j k x, x ∈ ((d j).symm.trans (d k)).source → AnalyticAt ℂ (g j k) x)
  (hg₀ : ∀ j k x, x ∈ ((d j).symm.trans (d k)).source → g j k x ≠ 0)
  (m : ChartHermitianLineMetric d g)

private abbrev C (i j : I) (x : E) := fderiv ℂ ((c i).symm.trans (c j)) x
private abbrev D (j k : J) (y : F) := fderiv ℂ ((d j).symm.trans (d k)) y

private abbrev curvature := chartHermitianLineMetricCurvature d (D (d := d)) g hT
  (fun j k x hx => (hT j k x hx).differentiableAt.hasFDerivAt) hg hg₀ m

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] in
/-- The pullback of line curvature is the curvature of the pulled-back
metric expressed in any local nonvanishing holomorphic frame. -/
theorem HolomorphicAtlasMap.pullback_lineCurvature_in_frame
    (i : I) (j : J) (x : E) (hx : x ∈ (c i).target) (hj : φ ((c i).symm x) ∈ (d j).source)
    (q : E → ℝ) (a : E → ℂ) (ha : AnalyticAt ℂ a x) (ha₀ : a x ≠ 0)
    (hFrame : q =ᶠ[𝓝 x] fun y => m.density j ((d j ∘ φ ∘ (c i).symm) y) * Complex.normSq (a y)) :
    (HolomorphicAtlasMap.closedChartTwoFormsPullback hφ hC hT hs (curvature hT hg hg₀ m)).val i x =
      hermitianLineCurvature q x := by
  let P := d j ∘ φ ∘ (c i).symm
  let β := curvature hT hg hg₀ m
  have hβ := HolomorphicAtlasMap.chartFormPullback_eventuallyEq hφ hT hs
    (closedChartTwoForms_compatible β) i j x hx hj
  have hPt : P x ∈ (d j).target := (d j).map_source hj
  have hM := ((m.smooth j).contDiffAt ((d j).open_target.mem_nhds hPt)).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)
  have h := hermitianLineCurvature_pullback (hφ.analyticAt i j x hx hj) hM (m.positive j _ hPt) ha ha₀ hFrame
  exact hβ.eq_of_nhds.trans h.symm

omit [CompleteSpace E] [CompleteSpace F] in
theorem normSq_contDiff_comp_of_analyticAt {a : E → ℂ} {x : E} (h : AnalyticAt ℂ a x) :
    ContDiffAt ℝ ∞ (fun y => Complex.normSq (a y)) x := by
  have ha := (h.contDiffAt : ContDiffAt ℂ ∞ a x).restrict_scalars ℝ
  have hR := Complex.reCLM.contDiff.contDiffAt.comp x ha
  have hI := Complex.imCLM.contDiff.contDiffAt.comp x ha
  exact (hR.mul hR).add (hI.mul hI)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic section that never vanishes along a map makes
the pulled-back real curvature class vanish. -/
theorem HolomorphicAtlasMap.pullback_lineCurvature_eq_zero_of_section
    (σ : ChartHolomorphicLineSection d g)
    (hNZ : ∀ q : M, ∀ j, ∀ _hj : φ q ∈ (d j).source,
      σ.coefficient j (d j (φ q)) ≠ 0) :
    HolomorphicAtlasMap.deRhamTwoPullback hφ hC hT hs
      (Submodule.Quotient.mk (curvature hT hg hg₀ m)) = 0 := by
  let Nrm (q : M) : ℝ :=
    chartLineSectionNormSq m σ (s (φ q)) (d (s (φ q)) (φ q))
  let f (q : M) := Real.log (Nrm q)
  have hLoc (i : I) (j : J) (x : E) (hx : x ∈ (c i).target)
      (hj : φ ((c i).symm x) ∈ (d j).source) :
      Nrm ∘ (c i).symm =ᶠ[𝓝 x] fun y =>
        chartLineSectionNormSq m σ j ((d j ∘ φ ∘ (c i).symm) y) := by
    have hCont := hφ.continuous.continuousAt.comp ((c i).symm.continuousAt hx)
    filter_upwards [hCont.eventually ((d j).open_source.eventually_mem hj)] with y hy
    change φ ((c i).symm y) ∈ (d j).source at hy
    exact chartLineSectionNormSq_transition m σ _ j _ (hs _) hy
  have hf (i : I) : ContDiffOn ℝ ∞ (f ∘ (c i).symm) (c i).target := by
    intro x hx
    let j := s (φ ((c i).symm x))
    let P := d j ∘ φ ∘ (c i).symm
    have hj : φ ((c i).symm x) ∈ (d j).source := hs _
    have hPt : P x ∈ (d j).target := (d j).map_source hj
    have hA := hφ.analyticAt i j x hx hj
    have hTq := (hA.contDiffAt : ContDiffAt ℂ ∞ P x).restrict_scalars ℝ
    have hM := (m.smooth j).contDiffAt ((d j).open_target.mem_nhds hPt)
    have hS := (σ.analyticAt j (P x) hPt).comp hA
    have hGood : ContDiffAt ℝ ∞ (fun y => chartLineSectionNormSq m σ j (P y)) x :=
      (hM.comp x hTq).mul (normSq_contDiff_comp_of_analyticAt hS)
    have hPos : 0 < chartLineSectionNormSq m σ j (P x) :=
      mul_pos (m.positive j (P x) hPt) (Complex.normSq_pos.mpr (hNZ ((c i).symm x) j hj))
    exact ((hGood.log hPos.ne').congr_of_eventuallyEq
      ((hLoc i j x hx hj).mono fun _ he => congrArg Real.log he)).contDiffWithinAt
  let β := HolomorphicAtlasMap.closedChartTwoFormsPullback hφ hC hT hs (curvature hT hg hg₀ m)
  change (Submodule.Quotient.mk β : AtlasDeRhamTwo c (C (c := c))) = Submodule.Quotient.mk 0
  apply atlasDeRhamTwo_eq_of_globalComplexPotential c (C (c := c)) hC
    (fun i j x hx => (hC i j x hx).differentiableAt.hasFDerivAt) f hf β 0
  intro i x hx
  let j := s (φ ((c i).symm x))
  let P := d j ∘ φ ∘ (c i).symm
  have hj : φ ((c i).symm x) ∈ (d j).source := hs _
  have hS := (σ.analyticAt j (P x) ((d j).map_source hj)).comp (hφ.analyticAt i j x hx hj)
  have h := HolomorphicAtlasMap.pullback_lineCurvature_in_frame hφ hC hT hs hg hg₀ m i j x hx hj
    (Nrm ∘ (c i).symm) (σ.coefficient j ∘ P) hS (hNZ ((c i).symm x) j hj) (hLoc i j x hx hj)
  change β.val i x - 0 = hermitianLineCurvature (Nrm ∘ (c i).symm) x
  simpa only [sub_zero] using h

end

end Uniruledness.AbelianCover
