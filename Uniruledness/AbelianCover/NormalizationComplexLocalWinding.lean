import Uniruledness.AbelianCover.NormalizationComplexUnramifiedConnected
import Uniruledness.AbelianCover.PuncturedComplexBallFundamentalGroup

/-!
# Winding coordinates in the actual normalized cubic charts
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev D := normalizationComplexProjection ⁻¹' toricComplexBranchComplement

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every complex point of the normalization has arbitrarily small
simply connected neighborhoods whose unramified parts have one integer
winding coordinate per ramified coordinate. -/
theorem normalizationComplexPoint_has_punctured_neighborhood_winding_equiv
    (q : normalizationComplexPoints) {O : Set normalizationComplexPoints} (hO : IsOpen O) (hqO : q ∈ O) :
    ∃ (U : Set normalizationComplexPoints) (B : Finset (Fin 3)),
      IsOpen U ∧ q ∈ U ∧ U ⊆ O ∧ IsSimplyConnected U ∧
      ∀ o : ↥(D ∩ U : Set normalizationComplexPoints),
        Nonempty (FundamentalGroup (D ∩ U : Set normalizationComplexPoints) o ≃*
        (B → Multiplicative ℤ)) := by
  obtain ⟨B, _, _, chart, r₀, hq, hr₀, hCenter, hBall₀⟩ := normalizationComplexPoint_has_cubic_coordinate_ball q
  let z := chart q
  have hZ : chart.symm z = q := chart.left_inv hq
  have hNear : ∀ᶠ v in 𝓝 z, chart.symm v ∈ O :=
    (chart.symm.continuousAt (chart.map_source hq)).eventually (hO.eventually_mem (hZ.symm ▸ hqO))
  obtain ⟨s, hs, hS⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let r := min r₀ s
  have hr : 0 < r := lt_min hr₀ hs
  let W := Metric.ball z r
  let T : Set V := W ∩ {v | ∀ j ∈ B, v j ≠ 0}
  let U := chart.symm '' W
  have hBall (v : V) (hv : v ∈ W) := hBall₀ v (Metric.ball_subset_ball (min_le_left _ _) hv)
  have hTarget : W ⊆ chart.target := fun v hv => (hBall v hv).1
  have hU : IsOpen U := chart.isOpen_image_symm_of_subset_target Metric.isOpen_ball hTarget
  have hSub : U ⊆ O := by
    rintro _ ⟨v, hv, rfl⟩
    exact hS v (Metric.ball_subset_ball (min_le_right _ _) hv)
  have hSimply : IsSimplyConnected U := by
    letI : ContractibleSpace W := (convex_ball z r).contractibleSpace ⟨z, Metric.mem_ball_self hr⟩
    let e := chart.symm.homeomorphOfImageSubsetSource (s := W) (t := U) hTarget rfl
    exact e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hT : D ∩ U = chart.symm '' T := by
    ext y
    constructor
    · rintro ⟨hy, v, hv, rfl⟩
      exact ⟨v, ⟨hv, (hBall v hv).2.2.mp hy⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hNZ⟩, rfl⟩
      exact ⟨(hBall v hv).2.2.mpr hNZ, ⟨v, hv, rfl⟩⟩
  let e : T ≃ₜ (D ∩ U : Set normalizationComplexPoints) :=
    chart.symm.homeomorphOfImageSubsetSource (fun _ h => hTarget h.1) hT.symm
  refine ⟨U, B, hU, ⟨z, Metric.mem_ball_self hr, hZ⟩, hSub, hSimply, ?_⟩
  intro o
  exact ⟨(fundamentalGroupHomeomorphEquiv e.symm o).trans
    (complexBallAvoidingCoordinates_fundamentalGroupEquiv B z hr hCenter (e.symm o))⟩

end

end Uniruledness.AbelianCover
