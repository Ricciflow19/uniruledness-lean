import Uniruledness.AbelianCover.ProductHolomorphicAtlas

/-!
# Form pullback by changes in the right factor coordinates
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

private abbrev Form (n : ℕ) := (E × F) [⋀^Fin n]→L[ℝ] ℝ

/-- The product coordinate map which changes only the right coordinate. -/
def productRightCoordinateMap (φ : F → F) (z : E × F) : E × F := (z.1, φ z.2)

set_option backward.isDefEq.respectTransparency false in
theorem productRightCoordinateMap_hasFDerivAt {φ : F → F} {z : E × F}
    (hφ : AnalyticAt ℂ φ z.2) :
    HasFDerivAt (productRightCoordinateMap φ)
      ((ContinuousLinearMap.id ℝ E).prodMap ((fderiv ℂ φ z.2).restrictScalars ℝ)) z := by
  have h := (hφ.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
  have hProd := (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.prodMk h
  change HasFDerivAt (productRightCoordinateMap φ) _ z at hProd
  simpa only [ContinuousLinearMap.prodMap, ContinuousLinearMap.id_comp] using hProd

/-- Pullback of a form by a coordinate change on the right factor. -/
def productRightCoordinateFormPullback {n : ℕ} (φ : F → F) (η : E × F → Form (E := E) (F := F) n)
    (z : E × F) : Form (E := E) (F := F) n :=
  (η (productRightCoordinateMap φ z)).compContinuousLinearMap (fderiv ℝ (productRightCoordinateMap φ) z)

variable [CompleteSpace F]

set_option backward.isDefEq.respectTransparency false in
private theorem productRightCoordinateMap_contDiffAt {φ : F → F} {z : E × F}
    (hφ : AnalyticAt ℂ φ z.2) :
    ContDiffAt ℝ ∞ (productRightCoordinateMap φ) z :=
  contDiffAt_fst.prodMk (((hφ.contDiffAt : ContDiffAt ℂ ∞ φ z.2).restrict_scalars ℝ).comp z contDiffAt_snd)

set_option backward.isDefEq.respectTransparency false in
theorem productRightCoordinateFormPullback_contDiffAt {n : ℕ} {φ : F → F} {z : E × F}
    {η : E × F → Form (E := E) (F := F) n}
    (hφ : AnalyticAt ℂ φ z.2) (hη : ContDiffAt ℝ ∞ η (productRightCoordinateMap φ z)) :
    ContDiffAt ℝ ∞ (productRightCoordinateFormPullback φ η) z := by
  let T := productRightCoordinateMap φ (E := E)
  have hT : ContDiffAt ℝ ∞ T z := productRightCoordinateMap_contDiffAt hφ
  have hC : ContDiff ℝ ∞ (compContinuousLinearMapCLM :
      ((E × F) →L[ℝ] (E × F)) → (Form (E := E) (F := F) n →L[ℝ] Form (E := E) (F := F) n)) := by
    rw [← contDiffOn_univ]
    exact (cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
  exact (hC.contDiffAt.comp z (hT.fderiv_right (by simp))).clm_apply (hη.comp z hT)

set_option backward.isDefEq.respectTransparency false in
theorem productRightCoordinateFormPullback_extDeriv {n : ℕ} {φ : F → F} {z : E × F}
    {η : E × F → Form (E := E) (F := F) n}
    (hφ : AnalyticAt ℂ φ z.2) (hη : DifferentiableAt ℝ η (productRightCoordinateMap φ z)) :
    extDeriv (productRightCoordinateFormPullback φ η) z =
      productRightCoordinateFormPullback φ (extDeriv η) z :=
  extDeriv_pullback (r := ∞) hη (productRightCoordinateMap_contDiffAt hφ) (by simp)

variable {M N I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace F] in
/-- The real derivative of a product chart transition acts on each
factor by the derivative of its own transition. -/
theorem productTransition_hasFDerivAt
    (i l : I) (j k : J) (z : E × F)
    (hX : AnalyticAt ℂ ((c i).symm.trans (c l)) z.1)
    (hY : AnalyticAt ℂ ((d j).symm.trans (d k)) z.2) :
    HasFDerivAt ((holomorphicProductCharts c d (i, j)).symm.trans (holomorphicProductCharts c d (l, k)))
      (((fderiv ℂ ((c i).symm.trans (c l)) z.1).restrictScalars ℝ).prodMap
        ((fderiv ℂ ((d j).symm.trans (d k)) z.2).restrictScalars ℝ)) z := by
  have hF := (hX.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt
  have hG := (hY.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
  exact hF.prodMk hG

set_option backward.isDefEq.respectTransparency false in
omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
/-- A product chart change that keeps the left chart fixed agrees
locally with the corresponding right coordinate change. -/
theorem productTransition_sameHorizontal_eventuallyEq
    (i : I) (j k : J) {z : E × F} (hz : z.1 ∈ (c i).target) :
    ⇑((holomorphicProductCharts c d (i, j)).symm.trans (holomorphicProductCharts c d (i, k))) =ᶠ[𝓝 z]
      productRightCoordinateMap ((d j).symm.trans (d k)) := by
  have hC : ContinuousAt (Prod.fst : E × F → E) z := continuousAt_fst
  filter_upwards [hC.eventually ((c i).open_target.eventually_mem hz)] with w hw
  exact Prod.ext ((c i).right_inv hw) rfl

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace F] in
/-- A compatible form on a product transforms by the right coordinate
pullback when the horizontal chart is fixed. -/
theorem productRightCoordinateFormPullback_eq_at {n : ℕ}
    (hc : ∀ i l x, x ∈ ((c i).symm.trans (c l)).source → AnalyticAt ℂ ((c i).symm.trans (c l)) x)
    (hd : ∀ j k y, y ∈ ((d j).symm.trans (d k)).source → AnalyticAt ℂ ((d j).symm.trans (d k)) y)
    (η : smoothCompatibleChartForms (holomorphicProductCharts c d)
      (fun a b z => fderiv ℂ ((holomorphicProductCharts c d a).symm.trans (holomorphicProductCharts c d b)) z) n)
    (i : I) (j k : J) {z : E × F} (hX : z.1 ∈ (c i).target) (hY : z.2 ∈ ((d j).symm.trans (d k)).source) :
    η.val (i, j) z = productRightCoordinateFormPullback ((d j).symm.trans (d k)) (η.val (i, k)) z := by
  let T := (holomorphicProductCharts c d (i, j)).symm.trans (holomorphicProductCharts c d (i, k))
  have hT : z ∈ T.source := ⟨⟨hX, hY.1⟩, ⟨(c i).map_target hX, hY.2⟩⟩
  have hNear := productTransition_sameHorizontal_eventuallyEq (c := c) (d := d) i j k hX
  have hD := (holomorphicProductCharts_transition_analyticAt c d hc hd _ _ _ hT).differentiableAt.hasFDerivAt
  have hA : (fderiv ℂ T z).restrictScalars ℝ = fderiv ℝ (productRightCoordinateMap ((d j).symm.trans (d k))) z :=
    (hD.restrictScalars ℝ).fderiv.symm.trans (hNear.fderiv_eq (𝕜 := ℝ))
  have h := smoothCompatibleChartForms_pullback η.property (i, j) (i, k) z hT
  change η.val (i, j) z = (η.val (i, k) (T z)).compContinuousLinearMap ((fderiv ℂ T z).restrictScalars ℝ) at h
  rw [hNear.eq_of_nhds, hA] at h
  exact h

end

end Uniruledness.AbelianCover
