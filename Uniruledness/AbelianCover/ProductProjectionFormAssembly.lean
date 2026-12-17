import Uniruledness.AbelianCover.ProductKahlerFiberRestrictions
import Uniruledness.AbelianCover.ProductRightFiberNormalization

/-!
# Representatives of the sum of the two projection pullbacks
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter
open scoped Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  {s : M → I} {t : N → J}
  (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hd : ∀ i j y, y ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) y)
  (hs : ∀ x, x ∈ (c (s x)).source) (ht : ∀ y, y ∈ (d (t y)).source)

private abbrev A {X W L : Type*} [TopologicalSpace X] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : L → OpenPartialHomeomorph X W) := fun i j x => fderiv ℂ ((e i).symm.trans (e j)) x
local notation "P" => holomorphicProductCharts c d

include hc hs in
set_option backward.isDefEq.respectTransparency false in
/-- In a product chart, the first factor pullback uses the first
coordinate and the first projection of tangent vectors. -/
theorem productFst_chartFormPullback_at {n : ℕ}
    (η : smoothCompatibleChartForms c (A c) n) (i : I) (j : J) (z : E × F)
    (hz : z ∈ (P (i, j)).target) :
    HolomorphicAtlasMap.chartFormPullback P c Prod.fst s η.val (i, j) z =
      (η.val i z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) := by
  let T := c i ∘ Prod.fst ∘ (P (i, j)).symm
  have hP : (c i).symm z.1 ∈ (c i).source := (c i).map_target hz.1
  have h := (holomorphicProductCharts_fst c d hc).chartFormPullback_eventuallyEq
    hc hs η.property (i, j) i z hz hP
  have hNear : T =ᶠ[𝓝 z] Prod.fst := ((P (i, j)).open_target.eventually_mem hz).mono
    (fun _ hw => (c i).right_inv hw.1)
  have hVal := h.eq_of_nhds
  change HolomorphicAtlasMap.chartFormPullback P c Prod.fst s η.val (i, j) z =
    (η.val i (T z)).compContinuousLinearMap (fderiv ℝ T z) at hVal
  have hD : fderiv ℝ (Prod.fst : E × F → E) z = ContinuousLinearMap.fst ℝ E F :=
    (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.fderiv
  rw [hNear.eq_of_nhds, hNear.fderiv_eq (𝕜 := ℝ), hD] at hVal
  exact hVal

variable [CompleteSpace E] [CompleteSpace F]

/-- A closed representative for the sum of the two pullback classes. -/
def productClosedChartTwoFormAssembly (η : closedChartTwoForms c (A c))
    (ξ : closedChartTwoForms d (A d)) : closedChartTwoForms P (A P) :=
  let hP := holomorphicProductCharts_transition_analyticAt c d hc hd
  (holomorphicProductCharts_fst c d hc).closedChartTwoFormsPullback hP hc hs η +
    (holomorphicProductCharts_snd c d hd).closedChartTwoFormsPullback hP hd ht ξ

/-- The assembled form represents exactly the sum of the pulled-back classes. -/
theorem productClosedChartTwoFormAssembly_class (η : closedChartTwoForms c (A c))
    (ξ : closedChartTwoForms d (A d)) :
    (Submodule.Quotient.mk (productClosedChartTwoFormAssembly hc hd hs ht η ξ) : AtlasDeRhamTwo P (A P)) =
      productDeRhamTwoAssembly hc hd hs ht (Submodule.Quotient.mk η, Submodule.Quotient.mk ξ) := by
  rw [productClosedChartTwoFormAssembly, Submodule.Quotient.mk_add]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In a product chart the assembled form is the split two-form. -/
theorem productClosedChartTwoFormAssembly_val (η : closedChartTwoForms c (A c))
    (ξ : closedChartTwoForms d (A d)) (i : I) (j : J) (z : E × F)
    (hz : z ∈ (P (i, j)).target) :
    (productClosedChartTwoFormAssembly hc hd hs ht η ξ).val (i, j) z =
      (η.val i z.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) +
        (ξ.val j z.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F) := by
  change HolomorphicAtlasMap.chartFormPullback P c Prod.fst s η.val (i, j) z +
    HolomorphicAtlasMap.chartFormPullback P d Prod.snd t ξ.val (i, j) z = _
  rw [productFst_chartFormPullback_at hc hs ⟨η.val, η.property.1⟩ i j z hz,
    productSnd_chartFormPullback_at hd ht ⟨ξ.val, ξ.property.1⟩ i j z hz]

end

end Uniruledness.AbelianCover
