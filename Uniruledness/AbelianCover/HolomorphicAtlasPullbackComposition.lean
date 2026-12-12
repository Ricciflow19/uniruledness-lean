import Uniruledness.AbelianCover.HolomorphicAtlasFormPullback

/-!
# Composition of holomorphic atlas pullbacks
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped Topology

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

variable {c : I → OpenPartialHomeomorph M E} {φ ψ : M → M} {s : M → I}
  (hφ : HolomorphicAtlasChartMap c φ) (hψ : HolomorphicAtlasChartMap c ψ)
  (hs : ∀ p, p ∈ (c (s p)).source)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
include hφ in
private theorem chartComposition_eventuallyEq
    (i j k : I) (x : E) (hx : x ∈ (c i).target) (hj : φ ((c i).symm x) ∈ (c j).source) :
    (c k ∘ (ψ ∘ φ) ∘ (c i).symm) =ᶠ[𝓝 x] (c k ∘ ψ ∘ (c j).symm) ∘ (c j ∘ φ ∘ (c i).symm) := by
  have hp : ContinuousAt (φ ∘ (c i).symm) x :=
    hφ.continuous.continuousAt.comp ((c i).symm.continuousAt hx)
  filter_upwards [hp.eventually ((c j).open_source.eventually_mem hj)] with y hy
  change φ ((c i).symm y) ∈ (c j).source at hy
  exact (congrArg (c k ∘ ψ) ((c j).left_inv hy)).symm

include hφ hψ hs

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic atlas maps are closed under composition. -/
theorem HolomorphicAtlasChartMap.comp :
    HolomorphicAtlasChartMap c (ψ ∘ φ) where
  continuous := hψ.continuous.comp hφ.continuous
  analyticAt i k x hx hk := by
    let p := φ ((c i).symm x)
    let j := s p
    let P := c j ∘ φ ∘ (c i).symm
    let Q := c k ∘ ψ ∘ (c j).symm
    have hj : p ∈ (c j).source := hs _
    have hInv : (c j).symm (P x) = p := (c j).left_inv hj
    have hk' : ψ ((c j).symm (P x)) ∈ (c k).source := by rw [hInv]; exact hk
    have hP : AnalyticAt ℂ P x := hφ.analyticAt i j x hx hj
    have hQ : AnalyticAt ℂ Q (P x) := hψ.analyticAt j k _ ((c j).map_source hj) hk'
    exact (hQ.comp hP).congr (chartComposition_eventuallyEq hφ i j k x hx hj).symm

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In every valid chart, pulling back by a composition is the reversed
composition of the individual form pullbacks. -/
theorem atlasChartFormPullback_comp_at {n : ℕ}
    (η : I → E → E [⋀^Fin n]→L[ℝ] ℝ) (i : I) (x : E) (hx : x ∈ (c i).target) :
    atlasChartFormPullback c (ψ ∘ φ) s η i x =
      atlasChartFormPullback c φ s (atlasChartFormPullback c ψ s η) i x := by
  let p := φ ((c i).symm x)
  let j := s p
  let k := s (ψ p)
  let P := c j ∘ φ ∘ (c i).symm
  let Q := c k ∘ ψ ∘ (c j).symm
  let R := c k ∘ (ψ ∘ φ) ∘ (c i).symm
  have hj : p ∈ (c j).source := hs _
  have hInv : (c j).symm (P x) = p := (c j).left_inv hj
  have hK : s (ψ ((c j).symm (P x))) = k := congrArg (s ∘ ψ) hInv
  have hk : ψ ((c j).symm (P x)) ∈ (c k).source := by rw [hInv]; exact hs _
  have hP : DifferentiableAt ℝ P x := (hφ.analyticAt i j x hx hj).differentiableAt.restrictScalars ℝ
  have hQ : DifferentiableAt ℝ Q (P x) :=
    (hψ.analyticAt j k _ ((c j).map_source hj) hk).differentiableAt.restrictScalars ℝ
  have hNear : R =ᶠ[𝓝 x] Q ∘ P := chartComposition_eventuallyEq hφ i j k x hx hj
  have hAt : R x = Q (P x) := hNear.eq_of_nhds
  have hD : fderiv ℝ R x = (fderiv ℝ Q (P x)).comp (fderiv ℝ P x) :=
    (hNear.fderiv_eq (𝕜 := ℝ)).trans (fderiv_comp x hQ hP)
  change (η k (R x)).compContinuousLinearMap (fderiv ℝ R x) =
    (atlasChartFormPullback c ψ s η j (P x)).compContinuousLinearMap (fderiv ℝ P x)
  unfold atlasChartFormPullback HolomorphicAtlasMap.chartFormPullback
  rw [hK, hAt, hD]
  rfl

variable (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)

/-- The pullback linear map depends on the underlying holomorphic map. -/
theorem atlasDeRhamTwoPullback_congr (h : φ = ψ) :
    atlasDeRhamTwoPullback hφ hT hs = atlasDeRhamTwoPullback hψ hT hs := by
  subst ψ
  rfl

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Composition of holomorphic maps reverses composition of the induced
real de Rham pullbacks. -/
theorem atlasDeRhamTwoPullback_comp
    (a : AtlasDeRhamTwo c (fun i j x => fderiv ℂ ((c i).symm.trans (c j)) x)) :
    atlasDeRhamTwoPullback (hφ.comp hψ hs) hT hs a =
      atlasDeRhamTwoPullback hφ hT hs (atlasDeRhamTwoPullback hψ hT hs a) := by
  refine Quotient.inductionOn a fun η => ?_
  change Submodule.Quotient.mk (atlasClosedChartTwoFormsPullback (hφ.comp hψ hs) hT hs η) =
    Submodule.Quotient.mk (atlasClosedChartTwoFormsPullback hφ hT hs
      (atlasClosedChartTwoFormsPullback hψ hT hs η))
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  change atlasChartFormPullback c (ψ ∘ φ) s η.val i x -
    atlasChartFormPullback c φ s (atlasChartFormPullback c ψ s η.val) i x =
      extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [atlasChartFormPullback_comp_at hφ hψ hs η.val i x hx, sub_self, chartForm_extDeriv_zero]

end

end Uniruledness.AbelianCover
