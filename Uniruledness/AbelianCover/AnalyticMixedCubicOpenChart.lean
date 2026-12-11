import Uniruledness.AbelianCover.AnalyticMixedCubicCoordinates
import Uniruledness.AbelianCover.LocalInverseCharts

/-!
# Open charts of the mixed cubic solution sets
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped Topology

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ

/-- The cubic solutions with their subspace topology. -/
abbrev complexCubicSolutionSpace (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ) :=
  {p : V (I := I) × V (I := I) // cubicChartSolution d s p}

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed cubic solution set has an open coordinate chart at
each point where the vanishing equations are coordinate functions
and the other roots are nonzero. -/
theorem complexCubicSolutionSpace_has_openChart_with_baseProjection
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (B : Finset I) (e : OpenPartialHomeomorph (V (I := I)) (V (I := I)))
    (p : complexCubicSolutionSpace d s) (ha : p.val.1 ∈ e.source)
    (hd : AnalyticAt ℂ d p.val.1) (hs : ∀ i, AnalyticAt ℂ (s i) p.val.1)
    (he : ∀ i ∈ B, ∀ x, e x i = s i x) (hOff : ∀ i ∉ B, p.val.2 i ≠ 0) :
    ∃ chart : OpenPartialHomeomorph (complexCubicSolutionSpace d s) (V (I := I)),
      p ∈ chart.source ∧ ∀ᶠ v in 𝓝 (chart p),
        e (chart.symm v).val.1 = mixedCubicBaseCoordinates B v := by
  classical
  obtain ⟨q, decode, encode, hDQ, hEQ, hD, hE, hR, hL, hProjection⟩ :=
    cubicChartSolution_has_continuousLocalCoordinates_with_baseProjection d s B e p.val.1 p.val.2 ha hd hs he
      p.property hOff
  let f (r : complexCubicSolutionSpace d s) := encode r.val
  let g (v : V (I := I)) : complexCubicSolutionSpace d s :=
    if h : cubicChartSolution d s (decode v) then ⟨decode v, h⟩ else p
  have hF : f p = q := hEQ
  have hG : g q = p := by
    apply Subtype.ext
    simp only [g, dif_pos hR.self_of_nhds.1, hDQ]
  have hSub : Tendsto (Subtype.val : complexCubicSolutionSpace d s → V (I := I) × V (I := I))
      (𝓝 p) (𝓝 p.val) := continuous_subtype_val.continuousAt
  have hNearF : ∀ᶠ r in 𝓝 p, ContinuousAt f r ∧ g (f r) = r := by
    filter_upwards [hSub.eventually hE, hSub.eventually hL] with r hCont hInv
    have h := hInv r.property
    have hValid : cubicChartSolution d s (decode (encode r.val)) := by rw [h]; exact r.property
    refine ⟨hCont.comp continuous_subtype_val.continuousAt, Subtype.ext ?_⟩
    simp only [f, g, dif_pos hValid, h]
  obtain ⟨U, hU, hOpen, hq⟩ := mem_nhds_iff.mp (hD.and hR)
  have hVal (v : V (I := I)) (hv : v ∈ U) : (g v).val = decode v := by
    simp only [g, dif_pos (hU hv).2.1]
  have hNearG : ∀ᶠ v in 𝓝 q, ContinuousAt g v ∧ f (g v) = v := by
    filter_upwards [hOpen.eventually_mem hq] with v hv
    have hNear : (fun w => (g w).val) =ᶠ[𝓝 v] decode :=
      (hOpen.eventually_mem hv).mono fun w hw => hVal w hw
    have hc : ContinuousAt (fun w => (g w).val) v := (hU hv).1.congr_of_eventuallyEq hNear
    refine ⟨(tendsto_subtype_rng (f := g)).mpr hc, ?_⟩
    change encode ((g v).val) = v
    rw [hVal v hv]
    exact (hU hv).2.2
  obtain ⟨chart, hSource, _, hChart, hInv⟩ := openChart_of_eventually_inverse hF hG hNearF hNearG
  refine ⟨chart, hSource, ?_⟩
  rw [(congrFun hChart p).trans hF]
  filter_upwards [hProjection, hOpen.eventually_mem hq] with v hv hV
  rw [congrFun hInv v, hVal v hV]
  exact hv

/-- The mixed cubic solution set has an open chart centered at the given solution. -/
theorem complexCubicSolutionSpace_has_openChart
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (B : Finset I) (e : OpenPartialHomeomorph (V (I := I)) (V (I := I)))
    (p : complexCubicSolutionSpace d s) (ha : p.val.1 ∈ e.source)
    (hd : AnalyticAt ℂ d p.val.1) (hs : ∀ i, AnalyticAt ℂ (s i) p.val.1)
    (he : ∀ i ∈ B, ∀ x, e x i = s i x) (hOff : ∀ i ∉ B, p.val.2 i ≠ 0) :
    ∃ chart : OpenPartialHomeomorph (complexCubicSolutionSpace d s) (V (I := I)),
      p ∈ chart.source := by
  obtain ⟨chart, hSource, _⟩ := complexCubicSolutionSpace_has_openChart_with_baseProjection d s B e p ha hd hs he hOff
  exact ⟨chart, hSource⟩

end

end Uniruledness.AbelianCover
