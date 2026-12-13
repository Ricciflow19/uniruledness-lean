import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Uniruledness.AbelianCover.HolomorphicAtlasFormPullback

/-!
# Projections and fiber inclusions in the product holomorphic atlas
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- Each product chart is the product of the two chosen factor charts. -/
def holomorphicProductCharts (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph N F) :
    I × J → OpenPartialHomeomorph (M × N) (E × F) :=
  fun i => (c i.1).prod (d i.2)

variable (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph N F)
variable (hc : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
  AnalyticAt ℂ ((c i).symm.trans (c j)) x)
variable (hd : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source →
  AnalyticAt ℂ ((d i).symm.trans (d j)) x)

include hc hd in
set_option backward.isDefEq.respectTransparency false in
theorem holomorphicProductCharts_transition_analyticAt (i j : I × J) (x : E × F)
    (hx : x ∈ ((holomorphicProductCharts c d i).symm.trans (holomorphicProductCharts c d j)).source) :
    AnalyticAt ℂ ((holomorphicProductCharts c d i).symm.trans (holomorphicProductCharts c d j)) x := by
  have h₁ : x.1 ∈ ((c i.1).symm.trans (c j.1)).source := ⟨hx.1.1, hx.2.1⟩
  have h₂ : x.2 ∈ ((d i.2).symm.trans (d j.2)).source := ⟨hx.1.2, hx.2.2⟩
  exact ((hc i.1 j.1 x.1 h₁).comp analyticAt_fst).prod ((hd i.2 j.2 x.2 h₂).comp analyticAt_snd)

include hc in
set_option backward.isDefEq.respectTransparency false in
theorem holomorphicProductCharts_fst : HolomorphicAtlasMap (holomorphicProductCharts c d) c Prod.fst := by
  refine ⟨continuous_fst, fun i j x hx hJ => ?_⟩
  have h : x.1 ∈ ((c i.1).symm.trans (c j)).source := ⟨hx.1, hJ⟩
  exact (hc i.1 j x.1 h).comp analyticAt_fst

include hd in
set_option backward.isDefEq.respectTransparency false in
theorem holomorphicProductCharts_snd : HolomorphicAtlasMap (holomorphicProductCharts c d) d Prod.snd := by
  refine ⟨continuous_snd, fun i j x hx hJ => ?_⟩
  have h : x.2 ∈ ((d i.2).symm.trans (d j)).source := ⟨hx.2, hJ⟩
  exact (hd i.2 j x.2 h).comp analyticAt_snd

include hc in
set_option backward.isDefEq.respectTransparency false in
theorem holomorphicProductCharts_leftFiber (q : N) :
    HolomorphicAtlasMap c (holomorphicProductCharts c d) (fun p => (p, q)) := by
  refine ⟨continuous_id.prodMk continuous_const, fun i j x hx hJ => ?_⟩
  have h : x ∈ ((c i).symm.trans (c j.1)).source := ⟨hx, hJ.1⟩
  exact (hc i j.1 x h).prod (analyticAt_const (v := d j.2 q))

include hd in
set_option backward.isDefEq.respectTransparency false in
theorem holomorphicProductCharts_rightFiber (p : M) :
    HolomorphicAtlasMap d (holomorphicProductCharts c d) (fun q => (p, q)) := by
  refine ⟨continuous_const.prodMk continuous_id, fun i j x hx hJ => ?_⟩
  have h : x ∈ ((d i).symm.trans (d j.2)).source := ⟨hx, hJ.2⟩
  exact (analyticAt_const (v := c j.1 p)).prod (hd i j.2 x h)

set_option maxHeartbeats 9000000 in
include hc in
set_option backward.isDefEq.respectTransparency false in
private theorem derivative_injective_of_chart_transition {i j : I} {x : E}
    (hx : x ∈ ((c i).symm.trans (c j)).source) :
    Function.Injective (fderiv ℂ ((c i).symm.trans (c j)) x) := by
  let T := (c i).symm.trans (c j)
  have hT : x ∈ T.source := hx
  have hU : T x ∈ ((c j).symm.trans (c i)).source := by
    change T x ∈ T.symm.source
    exact T.map_source hT
  have hNear : T.symm ∘ T =ᶠ[𝓝 x] id :=
    (T.open_source.eventually_mem hT).mono (fun _ hy => T.left_inv hy)
  have hF : DifferentiableAt ℂ T x := (hc i j x hx).differentiableAt
  have hG : DifferentiableAt ℂ T.symm (T x) := (hc j i (T x) hU).differentiableAt
  have hD : (fderiv ℂ T.symm (T x)).comp (fderiv ℂ T x) = ContinuousLinearMap.id ℂ E := by
    rw [← fderiv_comp x hG hF, hNear.fderiv_eq, fderiv_id]
  exact (show Function.LeftInverse (fderiv ℂ T.symm (T x)) (fderiv ℂ T x) from
    fun v => DFunLike.congr_fun hD v).injective

set_option maxHeartbeats 8500000 in
include hc in
set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of a left fiber has injective complex differential. -/
theorem holomorphicProductCharts_leftFiber_derivative_injective
    (q : N) (i : I) (j : I × J) (x : E) (hx : x ∈ (c i).target)
    (hJ : ((c i).symm x, q) ∈ (holomorphicProductCharts c d j).source) :
    Function.Injective (fderiv ℂ (holomorphicProductCharts c d j ∘ (fun p => (p, q)) ∘ (c i).symm) x) := by
  let T := (c i).symm.trans (c j.1)
  have hT : x ∈ T.source := ⟨hx, hJ.1⟩
  have hDeriv := ((hc i j.1 x hT).differentiableAt.hasFDerivAt).prodMk
    (hasFDerivAt_const (d j.2 q) x)
  change Function.Injective (fderiv ℂ (fun y => (T y, d j.2 q)) x)
  rw [hDeriv.fderiv]
  exact fun _ _ h => derivative_injective_of_chart_transition c hc hT (congrArg Prod.fst h)

set_option maxHeartbeats 8500000 in
include hd in
set_option backward.isDefEq.respectTransparency false in
/-- Inclusion of a right fiber has injective complex differential. -/
theorem holomorphicProductCharts_rightFiber_derivative_injective
    (p : M) (i : J) (j : I × J) (x : F) (hx : x ∈ (d i).target)
    (hJ : (p, (d i).symm x) ∈ (holomorphicProductCharts c d j).source) :
    Function.Injective (fderiv ℂ (holomorphicProductCharts c d j ∘ (fun q => (p, q)) ∘ (d i).symm) x) := by
  let T := (d i).symm.trans (d j.2)
  have hT : x ∈ T.source := ⟨hx, hJ.2⟩
  have hDeriv := (hasFDerivAt_const (c j.1 p) x).prodMk
    ((hd i j.2 x hT).differentiableAt.hasFDerivAt)
  change Function.Injective (fderiv ℂ (fun y => (c j.1 p, T y)) x)
  rw [hDeriv.fderiv]
  exact fun _ _ h => derivative_injective_of_chart_transition d hd hT (congrArg Prod.snd h)

end

end Uniruledness.AbelianCover
