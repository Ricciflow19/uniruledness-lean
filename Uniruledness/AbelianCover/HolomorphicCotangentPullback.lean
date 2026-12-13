import Uniruledness.AbelianCover.HolomorphicCotangentPullbackCoordinates

/-!
# Linear pullback on holomorphic cotangent sections
-/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace
open scoped Topology

universe u

noncomputable section

variable {M N V W I J : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
  [CompleteSpace W]
  {c : I → OpenPartialHomeomorph M V} {d : J → OpenPartialHomeomorph N W}
  {φ : M → N}

variable (hφ : HolomorphicAtlasMap c d φ)
variable (hCC : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source → AnalyticAt ℂ ((c i).symm.trans (c j)) x)
variable (hDD : ∀ i j x, x ∈ ((d i).symm.trans (d j)).source → AnalyticAt ℂ ((d i).symm.trans (d j)) x)
variable (s : N → J) (hs : ∀ p, p ∈ (d (s p)).source)
variable {U : Opens N} {U' : Opens M} (hU : MapsTo φ (U' : Set M) (U : Set N))

include hφ hDD hs hU

set_option maxHeartbeats 7900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem holomorphicCotangentPullbackCoordinates_differentiableOn
    (b : holomorphicCotangentSections d U) (i : I) :
    DifferentiableOn ℂ (holomorphicCotangentPullbackCoordinates (c := c) (φ := φ) s b i)
      (cotangentChartDomain c U' i) := by
  intro x hx
  let j := s (φ ((c i).symm x))
  let P := d j ∘ φ ∘ (c i).symm
  have hj : φ ((c i).symm x) ∈ (d j).source := hs _
  have hxU : φ ((c i).symm x) ∈ U := hU hx.2
  have hPU : P x ∈ cotangentChartDomain d U j := by
    refine ⟨(d j).map_source hj, ?_⟩
    change (d j).symm (d j (φ ((c i).symm x))) ∈ U
    rw [(d j).left_inv hj]
    exact hxU
  have hP := hφ.analyticAt i j x hx.1 hj
  have hD := (holomorphicCotangentCoordinates_differentiableOn d U b j (P x) hPU).differentiableAt
    ((cotangentChartDomain_open d U j).mem_nhds hPU)
  have hDiff := (hD.comp x hP.differentiableAt).clm_comp hP.fderiv.differentiableAt
  exact (hDiff.congr_of_eventuallyEq
    (holomorphicCotangentPullbackCoordinates_eventuallyEq hφ hDD s hs b i j x hx.1 hxU hj)).differentiableWithinAt

omit hDD hU in
include hCC in
set_option maxHeartbeats 9400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem holomorphicCotangentPullbackCoordinates_compatible
    (b : holomorphicCotangentSections d U) (i j : I) (x : V)
    (hx : x ∈ cotangentChartDomain c U' i) (hj : (c i).symm x ∈ (c j).source) :
    holomorphicCotangentPullbackCoordinates (c := c) (φ := φ) s b i x =
      (holomorphicCotangentPullbackCoordinates (c := c) (φ := φ) s b j (c j ((c i).symm x))).comp
        (fderiv ℂ ((c i).symm.trans (c j)) x) := by
  let T := (c i).symm.trans (c j)
  let k := s (φ ((c i).symm x))
  let P := d k ∘ φ ∘ (c i).symm
  let Q := d k ∘ φ ∘ (c j).symm
  have hInv : (c j).symm (T x) = (c i).symm x := (c j).left_inv hj
  have hT : x ∈ T.source := ⟨hx.1, hj⟩
  have hk : φ ((c j).symm (T x)) ∈ (d k).source := by rw [hInv]; exact hs _
  have hQx : Q (T x) = P x := congrArg (d k ∘ φ) hInv
  have hNear : P =ᶠ[𝓝 x] Q ∘ (T : V → V) := by
    filter_upwards [T.open_source.eventually_mem hT] with y hy
    have h : (c i).symm y ∈ (c j).source := hy.2
    exact (congrArg (d k ∘ φ) ((c j).left_inv h)).symm
  have hDeriv : fderiv ℂ P x =
      (fderiv ℂ Q (T x)).comp (fderiv ℂ (T : V → V) x) :=
    (hNear.fderiv_eq (𝕜 := ℂ)).trans (fderiv_comp x
      (hφ.analyticAt j k (T x) ((c j).map_source hj) hk).differentiableAt
      (hCC i j x hT).differentiableAt)
  change holomorphicCotangentPullbackCoordinates s b i x =
    (holomorphicCotangentPullbackCoordinates s b j (T x)).comp (fderiv ℂ (T : V → V) x)
  have hK : s (φ ((c j).symm (T x))) = k := congrArg (s ∘ φ) hInv
  unfold holomorphicCotangentPullbackCoordinates
  rw [hK]
  change (holomorphicCotangentCoordinates d U b k (P x)).comp (fderiv ℂ P x) =
    ((holomorphicCotangentCoordinates d U b k (Q (T x))).comp (fderiv ℂ Q (T x))).comp
      (fderiv ℂ (T : V → V) x)
  rw [hQx, hDeriv]
  rfl

include hCC

set_option maxHeartbeats 10100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic map pulls back holomorphic cotangent sections on
opens which map into the open of the section. -/
def holomorphicCotangentPullback :
    holomorphicCotangentSections d U →ₗ[ℂ] holomorphicCotangentSections c U' where
  toFun b := holomorphicCotangentSectionOfCoefficients c U'
    (holomorphicCotangentPullbackCoordinates (φ := φ) s b)
    (holomorphicCotangentPullbackCoordinates_differentiableOn hφ hDD s hs hU b)
    (holomorphicCotangentPullbackCoordinates_compatible hφ hCC s hs b)
  map_add' b e := by
    apply Subtype.ext
    funext i x
    let j := s (φ ((c i).symm x.val))
    let P := d j ∘ φ ∘ (c i).symm
    have hj : φ ((c i).symm x.val) ∈ (d j).source := hs _
    have hPU : P x.val ∈ cotangentChartDomain d U j := by
      refine ⟨(d j).map_source hj, ?_⟩
      change (d j).symm (d j (φ ((c i).symm x.val))) ∈ U
      rw [(d j).left_inv hj]
      exact hU x.property.2
    change (holomorphicCotangentCoordinates d U (b + e) j (P x.val)).comp (fderiv ℂ P x.val) =
      (holomorphicCotangentCoordinates d U b j (P x.val)).comp (fderiv ℂ P x.val) +
        (holomorphicCotangentCoordinates d U e j (P x.val)).comp (fderiv ℂ P x.val)
    rw [holomorphicCotangentCoordinates_apply d U (b + e) j _ hPU,
      holomorphicCotangentCoordinates_apply d U b j _ hPU,
      holomorphicCotangentCoordinates_apply d U e j _ hPU]
    rfl
  map_smul' r b := by
    apply Subtype.ext
    funext i x
    let j := s (φ ((c i).symm x.val))
    let P := d j ∘ φ ∘ (c i).symm
    have hj : φ ((c i).symm x.val) ∈ (d j).source := hs _
    have hPU : P x.val ∈ cotangentChartDomain d U j := by
      refine ⟨(d j).map_source hj, ?_⟩
      change (d j).symm (d j (φ ((c i).symm x.val))) ∈ U
      rw [(d j).left_inv hj]
      exact hU x.property.2
    change (holomorphicCotangentCoordinates d U (r • b) j (P x.val)).comp (fderiv ℂ P x.val) =
      r • (holomorphicCotangentCoordinates d U b j (P x.val)).comp (fderiv ℂ P x.val)
    rw [holomorphicCotangentCoordinates_apply d U (r • b) j _ hPU,
      holomorphicCotangentCoordinates_apply d U b j _ hPU]
    rfl

set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a fixed pair of source and target charts, pullback is
composition of the target cotangent coefficient with the chart derivative. -/
theorem holomorphicCotangentPullback_apply_chart
    (b : holomorphicCotangentSections d U) (i : I) (j : J) (x : V)
    (hx : x ∈ cotangentChartDomain c U' i)
    (hj : φ ((c i).symm x) ∈ (d j).source) :
    let P := d j ∘ φ ∘ (c i).symm
    holomorphicCotangentCoordinates c U'
      (holomorphicCotangentPullback hφ hCC hDD s hs hU b) i x =
        (holomorphicCotangentCoordinates d U b j (P x)).comp (fderiv ℂ P x) := by
  change holomorphicCotangentCoordinates c U'
    (holomorphicCotangentPullback hφ hCC hDD s hs hU b) i x = _
  rw [holomorphicCotangentCoordinates_apply c U' _ i x hx]
  exact holomorphicCotangentPullback_eq_of_target hφ hDD b i (s (φ ((c i).symm x))) j x
    hx.1 (hU hx.2) (hs _) hj

end

end Uniruledness.AbelianCover
