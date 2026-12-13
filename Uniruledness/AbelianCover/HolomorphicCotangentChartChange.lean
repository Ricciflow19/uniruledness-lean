import Uniruledness.AbelianCover.HolomorphicCotangentPresheaf
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Expressing a holomorphic cotangent section in an additional chart
-/

namespace Uniruledness.AbelianCover

open Filter Set TopologicalSpace
open scoped Topology

universe u

noncomputable section

variable {M V I : Type u} [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {c : I → OpenPartialHomeomorph M V}

variable (a : OpenPartialHomeomorph M V) (s : M → I)

/-- The portion of an additional chart lying in the open set of the section. -/
def holomorphicCotangentExtraChartDomain (U : Opens M) : Set V :=
  a.target ∩ a.symm ⁻¹' (U : Set M)

/-- Chart coefficients obtained by expressing the section in a chart
containing the point and then pulling it back to the additional chart. -/
def holomorphicCotangentExtraChartCoordinates (U : Opens M) (b : holomorphicCotangentSections c U)
    (x : V) : V →L[ℂ] ℂ :=
  let j := s (a.symm x)
  let P := a.symm.trans (c j)
  (holomorphicCotangentCoordinates c U b j (P x)).comp (fderiv ℂ (P : V → V) x)

variable
    (hCC : ∀ j k x, x ∈ ((c j).symm.trans (c k)).source →
      AnalyticAt ℂ ((c j).symm.trans (c k)) x)
    (hAC : ∀ j x, x ∈ (a.symm.trans (c j)).source → AnalyticAt ℂ (a.symm.trans (c j)) x)

include hCC hAC

set_option maxHeartbeats 9800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem holomorphicCotangentExtraChart_targetIndependence
    {U : Opens M} (b : holomorphicCotangentSections c U)
    (j k : I) (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain a U)
    (hj : a.symm x ∈ (c j).source) (hk : a.symm x ∈ (c k).source) :
    let P := a.symm.trans (c j)
    let Q := a.symm.trans (c k)
    (holomorphicCotangentCoordinates c U b j (P x)).comp (fderiv ℂ (P : V → V) x) =
      (holomorphicCotangentCoordinates c U b k (Q x)).comp (fderiv ℂ (Q : V → V) x) := by
  let P := a.symm.trans (c j)
  let Q := a.symm.trans (c k)
  let T := (c j).symm.trans (c k)
  have hP : x ∈ P.source := ⟨hx.1, hj⟩
  have hInv : (c j).symm (P x) = a.symm x := (c j).left_inv hj
  have hS : P x ∈ T.source := by
    change P x ∈ (c j).target ∧ (c j).symm (P x) ∈ (c k).source
    rw [hInv]
    exact ⟨(c j).map_source hj, hk⟩
  have hUj : P x ∈ cotangentChartDomain c U j := by
    refine ⟨(c j).map_source hj, ?_⟩
    change (c j).symm (P x) ∈ U
    rw [hInv]
    exact hx.2
  have hAt : T (P x) = Q x := congrArg (c k) hInv
  have hNear : (Q : V → V) =ᶠ[𝓝 x] (T : V → V) ∘ (P : V → V) := by
    filter_upwards [P.open_source.eventually_mem hP] with y hy
    change c k (a.symm y) = c k ((c j).symm (c j (a.symm y)))
    have hy' : a.symm y ∈ (c j).source := hy.2
    rw [(c j).left_inv hy']
  have hDeriv : fderiv ℂ (Q : V → V) x =
      (fderiv ℂ (T : V → V) (P x)).comp (fderiv ℂ (P : V → V) x) :=
    (hNear.fderiv_eq (𝕜 := ℂ)).trans (fderiv_comp x (hCC j k _ hS).differentiableAt
      (hAC j x hP).differentiableAt)
  have hForm := holomorphicCotangentCoordinates_chartChange c U b j k (P x) hUj hS.2
  change holomorphicCotangentCoordinates c U b j (P x) =
    (holomorphicCotangentCoordinates c U b k (T (P x))).comp (fderiv ℂ (T : V → V) (P x)) at hForm
  change (holomorphicCotangentCoordinates c U b j (P x)).comp (fderiv ℂ (P : V → V) x) =
    (holomorphicCotangentCoordinates c U b k (Q x)).comp (fderiv ℂ (Q : V → V) x)
  rw [hForm, hAt, hDeriv]
  rfl

variable (hs : ∀ p, p ∈ (c (s p)).source)

include hs

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The section can be written using any chart containing the point,
independently of the chart selection used to define the coordinates. -/
theorem holomorphicCotangentExtraChartCoordinates_eq
    {U : Opens M} (b : holomorphicCotangentSections c U)
    (j : I) (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain a U)
    (hj : a.symm x ∈ (c j).source) :
    let P := a.symm.trans (c j)
    holomorphicCotangentExtraChartCoordinates a s U b x =
      (holomorphicCotangentCoordinates c U b j (P x)).comp (fderiv ℂ (P : V → V) x) :=
  holomorphicCotangentExtraChart_targetIndependence a hCC hAC b (s (a.symm x)) j x hx (hs _) hj

variable [CompleteSpace V]

set_option maxHeartbeats 7700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The additional chart coefficients of a holomorphic cotangent
section are holomorphic. -/
theorem holomorphicCotangentExtraChartCoordinates_differentiableOn
    {U : Opens M} (b : holomorphicCotangentSections c U) :
    DifferentiableOn ℂ (holomorphicCotangentExtraChartCoordinates a s U b)
      (holomorphicCotangentExtraChartDomain a U) := by
  intro x hx
  let j := s (a.symm x)
  let P := a.symm.trans (c j)
  have hj : a.symm x ∈ (c j).source := hs _
  have hP : x ∈ P.source := ⟨hx.1, hj⟩
  have hInv : (c j).symm (P x) = a.symm x := (c j).left_inv hj
  have hD : P x ∈ cotangentChartDomain c U j := by
    refine ⟨(c j).map_source hj, ?_⟩
    change (c j).symm (P x) ∈ U
    rw [hInv]
    exact hx.2
  have hAna := hAC j x hP
  have hCoeff := ((holomorphicCotangentCoordinates_differentiableOn c U b j) (P x) hD).differentiableAt
    ((cotangentChartDomain_open c U j).mem_nhds hD)
  have hDiff := (hCoeff.comp x hAna.differentiableAt).clm_comp hAna.fderiv.differentiableAt
  apply DifferentiableAt.differentiableWithinAt
  apply hDiff.congr_of_eventuallyEq
  have hU : IsOpen (holomorphicCotangentExtraChartDomain a U) :=
    a.symm.continuousOn.isOpen_inter_preimage a.open_target U.isOpen
  filter_upwards [hU.eventually_mem hx, P.open_source.eventually_mem hP] with y hy hy'
  exact holomorphicCotangentExtraChartCoordinates_eq a s hCC hAC hs b j y hy hy'.2

end

end Uniruledness.AbelianCover
