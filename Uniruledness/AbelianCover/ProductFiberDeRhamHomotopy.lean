import Uniruledness.AbelianCover.ProductVerticalChartPrimitives
import Uniruledness.AbelianCover.CoordinateClosedProductOneForms
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Independence of the left fiber in degree-two de Rham cohomology
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Set Metric
open scoped ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}
  (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hd : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  {s : M × N → I × J} (hs : ∀ p, p ∈ (holomorphicProductCharts c d (s p)).source)

private abbrev A {X V L : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k : L → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((k i).symm.trans (k j)) x

local notation "P" => holomorphicProductCharts c d
local notation "L" => ContinuousLinearMap.inl ℝ E F

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] [CompleteSpace F] in
include hc hd hs in
/-- In product charts, restriction of a form to a left fiber is its
value on the horizontal tangent vectors. -/
theorem productLeftFiber_chartFormPullback_at {n : ℕ}
    (q : N) (j : J) (hq : q ∈ (d j).source)
    (η : smoothCompatibleChartForms P (A P) n) (i : I) (x : E) (hx : x ∈ (c i).target) :
    HolomorphicAtlasMap.chartFormPullback c P (fun p => (p, q)) s η.val i x =
      (η.val (i, j) (x, d j q)).compContinuousLinearMap L := by
  let T := P (i, j) ∘ (fun p : M => (p, q)) ∘ (c i).symm
  have hP : ((c i).symm x, q) ∈ (P (i, j)).source := ⟨(c i).map_target hx, hq⟩
  have h := (holomorphicProductCharts_leftFiber c d hc q).chartFormPullback_eventuallyEq
    (holomorphicProductCharts_transition_analyticAt c d hc hd) hs η.property i (i, j) x hx hP
  have hNear : T =ᶠ[𝓝 x] fun z => (z, d j q) :=
    ((c i).open_target.eventually_mem hx).mono (fun z hz => Prod.ext ((c i).right_inv hz) rfl)
  have hVal := h.eq_of_nhds
  change HolomorphicAtlasMap.chartFormPullback c P (fun p => (p, q)) s η.val i x =
    (η.val (i, j) (T x)).compContinuousLinearMap (fderiv ℝ T x) at hVal
  rw [hNear.eq_of_nhds, hNear.fderiv_eq (𝕜 := ℝ), (coordinateHorizontalInsert_hasFDerivAt x (d j q)).fderiv] at hVal
  exact hVal

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fibers whose points lie in the same convex vertical chart domain
have the same restriction on degree-two real de Rham classes. -/
theorem productLeftFiber_deRhamTwoPullback_eqOn_convex
    (j : J) {T : Set F} (hT : IsOpen T) (hConv : Convex ℝ T) (hSub : T ⊆ (d j).target)
    {q q₀ : N} (hq : q ∈ (d j).source) (hq₀ : q₀ ∈ (d j).source)
    (hy : d j q ∈ T) (hb : d j q₀ ∈ T) (a : AtlasDeRhamTwo P (A P)) :
    (holomorphicProductCharts_leftFiber c d hc q).deRhamTwoPullback hc
        (holomorphicProductCharts_transition_analyticAt c d hc hd) hs a =
      (holomorphicProductCharts_leftFiber c d hc q₀).deRhamTwoPullback hc
        (holomorphicProductCharts_transition_analyticAt c d hc hd) hs a := by
  refine Quotient.inductionOn a fun η => ?_
  let hProd := holomorphicProductCharts_transition_analyticAt c d hc hd
  let ηq := (holomorphicProductCharts_leftFiber c d hc q).closedChartTwoFormsPullback hc hProd hs η
  let ηb := (holomorphicProductCharts_leftFiber c d hc q₀).closedChartTwoFormsPullback hc hProd hs η
  change (Submodule.Quotient.mk ηq : AtlasDeRhamTwo c (A c)) = Submodule.Quotient.mk ηb
  apply (atlasDeRhamTwo_classes_eq_iff c (A c) ηq ηb).mpr
  let b := d j q₀
  let y := d j q
  let R (i : I) (z : E × F) := coordinateVerticalTwoFormPrimitive b (η.val (i, j)) z
  let B (i : I) (z : E × F) := ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (R i z)
  let θ (i : I) (x : E) := (B i (x, y)).compContinuousLinearMap L
  let C := (ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hη (i : I) : ContDiffOn ℝ ∞ (η.val (i, j)) ((c i).target ×ˢ T) :=
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) (i, j)).mono
      (show (c i).target ×ˢ T ⊆ (P (i, j)).target from fun _ hz => ⟨hz.1, hSub hz.2⟩)
  have hB (i : I) : ContDiffOn ℝ ∞ (B i) ((c i).target ×ˢ T) :=
    C.contDiff.comp_contDiffOn (coordinateVerticalTwoFormPrimitive_contDiffOn
      (c i).open_target hT hConv hb (hη i))
  let H : ((E × F) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) := compContinuousLinearMapCLM L
  have hComp : ContDiff ℝ ∞ H := H.contDiff
  refine ⟨⟨θ, ⟨?_, ?_⟩⟩, ?_⟩
  · intro i
    exact hComp.comp_contDiffOn ((hB i).comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx => ⟨hx, hy⟩))
  · intro i k x hx
    let W := (c i).symm.trans (c k)
    let f := (fderiv ℂ W x).restrictScalars ℝ
    have hR := productVerticalPrimitive_changeHorizontal hc hd η i k j hSub hConv hb hy hx
    change R i (x, y) = (R k (W x, y)).comp (f.prodMap (ContinuousLinearMap.id ℝ F)) at hR
    change θ i x = (θ k (W x)).compContinuousLinearMap f
    apply ContinuousAlternatingMap.ext
    intro v
    change R i (x, y) (L (v 0)) = R k (W x, y) (L (f (v 0)))
    rw [hR]
    rfl
  · intro i x hx
    have hExact := extDeriv_coordinateVerticalTwoFormPrimitive_eqOn (c i).open_target hT hConv hb
      ((hη i).of_le (by simp)) (fun w hw => closedChartTwoForms_closed η (i, j) w ⟨hw.1, hSub hw.2⟩)
      (show (x, y) ∈ (c i).target ×ˢ T from ⟨hx, hy⟩)
    have hSmooth : ContDiffAt ℝ 2 (fun z : E => (z, y)) x :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    have hD (z : E) : fderiv ℝ (fun w => (w, y)) z = L :=
      (coordinateHorizontalInsert_hasFDerivAt z y).fderiv
    have hBD : DifferentiableAt ℝ (B i) (x, y) :=
      ((hB i).contDiffAt (((c i).open_target.prod hT).mem_nhds
        (show (x, y) ∈ (c i).target ×ˢ T from ⟨hx, hy⟩))).differentiableAt (by simp)
    have hDeriv := extDeriv_pullback (f := fun z : E => (z, y)) hBD hSmooth (by simp)
    simp only [hD] at hDeriv
    change extDeriv (θ i) x = (extDeriv (B i) (x, y)).compContinuousLinearMap L at hDeriv
    change extDeriv (B i) (x, y) =
      η.val (i, j) (x, y) - (η.val (i, j) (x, b)).compContinuousLinearMap coordinateHorizontalProjection at hExact
    change HolomorphicAtlasMap.chartFormPullback c P (fun p => (p, q)) s η.val i x -
      HolomorphicAtlasMap.chartFormPullback c P (fun p => (p, q₀)) s η.val i x = extDeriv (θ i) x
    rw [productLeftFiber_chartFormPullback_at hc hd hs q j hq ⟨η.val, η.property.1⟩ i x hx,
      productLeftFiber_chartFormPullback_at hc hd hs q₀ j hq₀ ⟨η.val, η.property.1⟩ i x hx,
      hDeriv, hExact]
    let K : ((E × F) [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) := compContinuousLinearMapₗ L
    exact (K.map_sub (η.val (i, j) (x, y))
      ((η.val (i, j) (x, b)).compContinuousLinearMap coordinateHorizontalProjection)).symm

set_option backward.isDefEq.respectTransparency false in
/-- On a connected right factor the restriction of a degree-two class
to the left fiber is independent of the point of the right factor. -/
theorem productLeftFiber_deRhamTwoPullback_eq [PreconnectedSpace N]
    (t : N → J) (ht : ∀ q, q ∈ (d (t q)).source) (q q₀ : N) (a : AtlasDeRhamTwo P (A P)) :
    (holomorphicProductCharts_leftFiber c d hc q).deRhamTwoPullback hc
        (holomorphicProductCharts_transition_analyticAt c d hc hd) hs a =
      (holomorphicProductCharts_leftFiber c d hc q₀).deRhamTwoPullback hc
        (holomorphicProductCharts_transition_analyticAt c d hc hd) hs a := by
  let f (p : N) := (holomorphicProductCharts_leftFiber c d hc p).deRhamTwoPullback hc
    (holomorphicProductCharts_transition_analyticAt c d hc hd) hs a
  have hLC : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).mpr fun p => ?_
    let j := t p
    have hp : p ∈ (d j).source := ht p
    have hp' : d j p ∈ (d j).target := (d j).map_source hp
    obtain ⟨r, hr, hSub⟩ := Metric.isOpen_iff.mp (d j).open_target _ hp'
    filter_upwards [(d j).open_source.eventually_mem hp,
      ((d j).continuousAt hp).eventually (isOpen_ball.eventually_mem (mem_ball_self hr))] with z hZ hBall
    exact productLeftFiber_deRhamTwoPullback_eqOn_convex hc hd hs j isOpen_ball (convex_ball _ _)
      hSub hZ hp hBall (mem_ball_self hr) a
  exact hLC.apply_eq_of_preconnectedSpace q q₀

end

end Uniruledness.AbelianCover
