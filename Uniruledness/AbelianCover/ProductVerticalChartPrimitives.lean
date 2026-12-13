import Uniruledness.AbelianCover.CoordinateVerticalTwoFormHomotopy
import Uniruledness.AbelianCover.ProductHolomorphicAtlas

/-!
# Vertical primitives across the horizontal chart transitions
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped Topology ContDiff

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}

private abbrev transitionDerivative {X V L : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (a : L → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((a i).symm.trans (a j)) x

local notation "P" => holomorphicProductCharts c d

set_option backward.isDefEq.respectTransparency false in
omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
private theorem productTransition_sameVertical_realDerivative
    (hc : ∀ i k u, u ∈ ((c i).symm.trans (c k)).source → AnalyticAt ℂ ((c i).symm.trans (c k)) u)
    (i k : I) (j : J) (x : E) (y : F)
    (hx : x ∈ ((c i).symm.trans (c k)).source) (hy : y ∈ (d j).target) :
    fderiv ℝ ((P (i, j)).symm.trans (P (k, j))) (x, y) =
      ((fderiv ℂ ((c i).symm.trans (c k)) x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F) := by
  let T := (c i).symm.trans (c k)
  have hNear : ⇑((P (i, j)).symm.trans (P (k, j))) =ᶠ[𝓝 (x, y)] fun p => (T p.1, p.2) := by
    have hS : ContinuousAt (Prod.snd : E × F → F) (x, y) := continuousAt_snd
    filter_upwards [hS.eventually ((d j).open_target.eventually_mem hy)] with p hp
    exact Prod.ext rfl ((d j).right_inv hp)
  have hD : HasFDerivAt (fun p : E × F => (T p.1, p.2))
      (((fderiv ℂ T x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)) (x, y) := by
    have hF := ((hc i k x hx).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp
      (x, y) (ContinuousLinearMap.fst ℝ E F).hasFDerivAt
    have h := hF.prodMk (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
    change HasFDerivAt (fun p : E × F => (T p.1, p.2)) _ (x, y) at h
    simpa only [ContinuousLinearMap.prodMap, ContinuousLinearMap.id_comp] using h
  exact (hNear.fderiv_eq (𝕜 := ℝ)).trans hD.fderiv

private abbrev ProductClosedForms := closedChartTwoForms P (transitionDerivative P)

set_option backward.isDefEq.respectTransparency false in
/-- Contracting the vertical coordinate in a fixed right chart gives
covectors compatible across all left chart changes. -/
theorem productVerticalPrimitive_changeHorizontal
    (hc : ∀ i k u, u ∈ ((c i).symm.trans (c k)).source → AnalyticAt ℂ ((c i).symm.trans (c k)) u)
    (hd : ∀ j l u, u ∈ ((d j).symm.trans (d l)).source → AnalyticAt ℂ ((d j).symm.trans (d l)) u)
    (η : ProductClosedForms (c := c) (d := d))
    (i k : I) (j : J) {T : Set F} {b y : F} {x : E}
    (hT : T ⊆ (d j).target) (hConv : Convex ℝ T) (hb : b ∈ T) (hy : y ∈ T)
    (hx : x ∈ ((c i).symm.trans (c k)).source) :
    coordinateVerticalTwoFormPrimitive b (η.val (i, j)) (x, y) =
      (coordinateVerticalTwoFormPrimitive b (η.val (k, j)) (((c i).symm.trans (c k)) x, y)).comp
        (((fderiv ℂ ((c i).symm.trans (c k)) x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)) := by
  let A := (fderiv ℂ ((c i).symm.trans (c k)) x).restrictScalars ℝ
  have hη (l : I) : ContDiffOn ℝ 0 (η.val (l, j)) ((c l).target ×ˢ T) := by
    have hSub : (c l).target ×ˢ T ⊆ (P (l, j)).target := fun _ hp => ⟨hp.1, hT hp.2⟩
    exact ((smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) (l, j)).mono hSub).of_le (by simp)
  have hx' : ((c i).symm.trans (c k)) x ∈ (c k).target := (c k).map_source hx.2
  refine coordinateVerticalTwoFormPrimitive_changeHorizontal hConv hb hx.1 hx' hy (hη i) (hη k) A ?_
  intro v hv
  let U := (P (i, j)).symm.trans (P (k, j))
  have hv' := hT hv
  have hU : (x, v) ∈ U.source := ⟨⟨hx.1, hv'⟩, ⟨hx.2, (d j).map_target hv'⟩⟩
  have hAct : U (x, v) = (((c i).symm.trans (c k)) x, v) :=
    Prod.ext rfl ((d j).right_inv hv')
  have hF := (holomorphicProductCharts_transition_analyticAt c d hc hd _ _ _ hU).differentiableAt.hasFDerivAt
  have hD : (fderiv ℂ U (x, v)).restrictScalars ℝ =
      A.prodMap (ContinuousLinearMap.id ℝ F) :=
    (hF.restrictScalars ℝ).fderiv.symm.trans (productTransition_sameVertical_realDerivative hc i k j x v hx hv')
  have h := smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η) (i, j) (k, j) (x, v) hU
  change η.val (i, j) (x, v) = (η.val (k, j) (U (x, v))).compContinuousLinearMap
    ((fderiv ℂ U (x, v)).restrictScalars ℝ) at h
  simpa only [hAct, hD] using h

end

end Uniruledness.AbelianCover
