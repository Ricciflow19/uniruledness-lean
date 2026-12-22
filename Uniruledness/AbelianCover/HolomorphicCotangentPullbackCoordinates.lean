import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf
import Uniruledness.AbelianCover.HolomorphicAtlasChartMap
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Local pullback of holomorphic cotangent sections
-/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace
open scoped Topology

universe u

noncomputable section

variable {M N V W I J : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  {c : I → OpenPartialHomeomorph M V} {d : J → OpenPartialHomeomorph N W}
  {φ : M → N}

variable (hφ : HolomorphicAtlasMap c d φ)
variable (hDD : ∀ j k x, x ∈ ((d j).symm.trans (d k)).source →
  AnalyticAt ℂ ((d j).symm.trans (d k)) x)

include hφ hDD

set_option maxHeartbeats 8200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of cotangent coefficients is independent of the target
chart used to express the section at the image point. -/
theorem holomorphicCotangentPullback_eq_of_target
    {U : Opens N} (b : holomorphicCotangentSections d U) (i : I)
    (j k : J) (x : V) (hx : x ∈ (c i).target) (hU : φ ((c i).symm x) ∈ U)
    (hj : φ ((c i).symm x) ∈ (d j).source) (hk : φ ((c i).symm x) ∈ (d k).source) :
    let P := d j ∘ φ ∘ (c i).symm
    let Q := d k ∘ φ ∘ (c i).symm
    (holomorphicCotangentCoordinates d U b j (P x)).comp (fderiv ℂ P x) =
      (holomorphicCotangentCoordinates d U b k (Q x)).comp (fderiv ℂ Q x) := by
  let P := d j ∘ φ ∘ (c i).symm
  let Q := d k ∘ φ ∘ (c i).symm
  let T := (d j).symm.trans (d k)
  have hInv : (d j).symm (P x) = φ ((c i).symm x) := (d j).left_inv hj
  have hS : P x ∈ T.source := by
    change P x ∈ (d j).target ∧ (d j).symm (P x) ∈ (d k).source
    rw [hInv]
    exact ⟨(d j).map_source hj, hk⟩
  have hDj : P x ∈ cotangentChartDomain d U j := by
    refine ⟨(d j).map_source hj, ?_⟩
    change (d j).symm (P x) ∈ U
    rw [hInv]
    exact hU
  have hAt : T (P x) = Q x := congrArg (d k) hInv
  have hPcont : ContinuousAt (φ ∘ (c i).symm) x :=
    hφ.continuous.continuousAt.comp ((c i).symm.continuousAt hx)
  have hNear : Q =ᶠ[𝓝 x] (T : W → W) ∘ P := by
    filter_upwards [hPcont.eventually ((d j).open_source.eventually_mem hj)] with y hy
    have hy' : φ ((c i).symm y) ∈ (d j).source := hy
    change d k (φ ((c i).symm y)) = d k ((d j).symm ((d j) (φ ((c i).symm y))))
    rw [(d j).left_inv hy']
  have hDeriv : fderiv ℂ Q x = (fderiv ℂ (T : W → W) (P x)).comp (fderiv ℂ P x) :=
    (hNear.fderiv_eq (𝕜 := ℂ)).trans
      (fderiv_comp x (hDD j k _ hS).differentiableAt (hφ.analyticAt i j x hx hj).differentiableAt)
  have hForm := holomorphicCotangentCoordinates_chartChange d U b j k (P x) hDj hS.2
  change holomorphicCotangentCoordinates d U b j (P x) =
    (holomorphicCotangentCoordinates d U b k (T (P x))).comp (fderiv ℂ (T : W → W) (P x)) at hForm
  change (holomorphicCotangentCoordinates d U b j (P x)).comp (fderiv ℂ P x) =
    (holomorphicCotangentCoordinates d U b k (Q x)).comp (fderiv ℂ Q x)
  rw [hForm, hAt, hDeriv]
  rfl

omit hφ hDD

/-- The local formula for the pullback, using a chosen target chart at
the image of each point. -/
def holomorphicCotangentPullbackCoordinates
    (s : N → J) {U : Opens N} (b : holomorphicCotangentSections d U) (i : I) (x : V) :
    V →L[ℂ] ℂ :=
  let j := s (φ ((c i).symm x))
  let P := d j ∘ φ ∘ (c i).symm
  (holomorphicCotangentCoordinates d U b j (P x)).comp (fderiv ℂ P x)

variable (s : N → J) (hs : ∀ p, p ∈ (d (s p)).source)

include hφ hDD hs

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Near each point, a single target chart computes the pullback
throughout the neighborhood. -/
theorem holomorphicCotangentPullbackCoordinates_eventuallyEq
    {U : Opens N} (b : holomorphicCotangentSections d U)
    (i : I) (j : J) (x : V) (hx : x ∈ (c i).target)
    (hU : φ ((c i).symm x) ∈ U) (hj : φ ((c i).symm x) ∈ (d j).source) :
    let P := d j ∘ φ ∘ (c i).symm
    holomorphicCotangentPullbackCoordinates (c := c) (φ := φ) s b i =ᶠ[𝓝 x]
      fun y => (holomorphicCotangentCoordinates d U b j (P y)).comp (fderiv ℂ P y) := by
  have hCont : ContinuousAt (φ ∘ (c i).symm) x :=
    hφ.continuous.continuousAt.comp ((c i).symm.continuousAt hx)
  filter_upwards [(c i).open_target.eventually_mem hx, hCont.eventually (U.isOpen.eventually_mem hU),
    hCont.eventually ((d j).open_source.eventually_mem hj)] with y hy hUy hjy
  exact holomorphicCotangentPullback_eq_of_target hφ hDD b i (s (φ ((c i).symm y))) j y hy hUy (hs _) hjy

end

end Uniruledness.AbelianCover
