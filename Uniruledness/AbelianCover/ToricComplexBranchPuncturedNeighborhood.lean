import Mathlib.Analysis.Convex.Contractible
import Uniruledness.AbelianCover.LocalBranchComplementConnected
import Uniruledness.AbelianCover.PuncturedComplexBallFundamentalGroup
import Uniruledness.AbelianCover.ToricComplexBranchNormalCrossings

/-!
# Punctured neighborhoods of the toric complex branch divisors
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A sufficiently small normal-crossing neighborhood is simply connected,
and its punctured part is homeomorphic to a coordinate ball with the active
coordinate hyperplanes deleted. -/
theorem toricComplexPoint_has_normalCrossing_neighborhood_within
    (q : toricComplexPoints) {O : Set toricComplexPoints} (hO : IsOpen O) (hqO : q ∈ O) :
    ∃ U : Set toricComplexPoints, IsOpen U ∧ q ∈ U ∧ U ⊆ O ∧
      IsSimplyConnected U ∧ IsPathConnected (toricComplexBranchComplement ∩ U) ∧
      ∃ (B : Finset (Fin 3)) (t : V) (r : ℝ), 0 < r ∧ (∀ j ∈ B, t j = 0) ∧
        Nonempty (complexBallAvoidingCoordinates B t r ≃ₜ ↥(toricComplexBranchComplement ∩ U)) := by
  classical
  obtain ⟨a, z, e, π, B, ha, hZ, hz, _, _, hB, hChart⟩ :=
    toricComplexBranchDivisors_have_normalCrossings_coordinates q
  let t := e z
  let F (v : V) := a (e.symm v)
  let K : Set V := {v | ∀ j ∈ B, v j ≠ 0}
  have ht : t ∈ e.target := e.map_source hz
  have hFt : F t = q := (congrArg a (e.left_inv hz)).trans hZ
  have hCenter (j : Fin 3) (hj : j ∈ B) : t j = 0 :=
    ((hChart.self_of_nhds.2 j).mp (hZ.symm ▸ (hB j).mp hj)).2
  have hNear : ∀ᶠ v in 𝓝 t, v ∈ e.target ∧ F v ∈ O ∧
      (F v ∈ toricComplexBranchComplement ↔ v ∈ K) := by
    have hInv : ContinuousAt e.symm t := e.symm.continuousAt ht
    have hF : ContinuousAt F t := ha.continuous.continuousAt.comp hInv
    have hChar : ∀ᶠ v in 𝓝 t, a (e.symm v) ∉ toricComplexBranchDivisor (π 3) ∧
        ∀ j : Fin 3, a (e.symm v) ∈ toricComplexBranchDivisor (π j.castSucc) ↔
          j ∈ B ∧ e (e.symm v) j = 0 := by
      have hT : Tendsto e.symm (𝓝 t) (𝓝 z) := (e.left_inv hz) ▸ hInv
      exact hT.eventually hChart
    filter_upwards [e.open_target.eventually_mem ht, hF.eventually (hO.eventually_mem (hFt.symm ▸ hqO)), hChar]
      with v hv hV hC
    refine ⟨hv, hV, ?_⟩
    rw [toricComplexBranchComplement_iff_avoids_divisors]
    change (∀ j : Fin 4, F v ∉ toricComplexBranchDivisor j) ↔ ∀ j ∈ B, v j ≠ 0
    constructor
    · intro h j hj hZero
      apply h (π j.castSucc)
      apply (hC.2 j).mpr
      refine ⟨hj, ?_⟩
      rwa [e.right_inv hv]
    · intro h b hb
      by_cases hLast : b = π 3
      · exact hC.1 (hLast ▸ hb)
      · have hIndex : π.symm b ≠ Fin.last 3 := fun h' =>
          hLast ((π.apply_symm_apply b).symm.trans (congrArg π h'))
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hIndex
        have hJ : π j.castSucc = b := (congrArg π hj).trans (π.apply_symm_apply b)
        obtain ⟨hJb, hZero⟩ := (hC.2 j).mp (hJ.symm ▸ hb)
        exact h j hJb (by rwa [e.right_inv hv] at hZero)
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let W := Metric.ball t r
  let U := F '' W
  have hTarget : W ⊆ e.target := fun v hv => (hBall v hv).1
  have hU : IsOpen U := by
    change IsOpen ((a ∘ e.symm) '' W)
    rw [image_comp]
    exact ha.isOpenMap _ (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hTarget)
  have hIn : q ∈ U := ⟨t, Metric.mem_ball_self hr, hFt⟩
  have hSub : U ⊆ O := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hBall v hv).2.1
  have hSimply : IsSimplyConnected U := by
    letI : ContractibleSpace W := (convex_ball t r).contractibleSpace ⟨t, Metric.mem_ball_self hr⟩
    let home := e.symm.homeomorphOfImageSubsetSource (s := W) (t := e.symm '' W) hTarget rfl
    change IsSimplyConnected ((a ∘ e.symm) '' W)
    rw [image_comp]
    exact ha.isEmbedding.isSimplyConnected_image.mpr home.symm.toHomotopyEquiv.simplyConnectedSpace
  have hImage : toricComplexBranchComplement ∩ U = F '' (W ∩ K) := by
    ext y
    constructor
    · rintro ⟨hy, v, hv, rfl⟩
      exact ⟨v, ⟨hv, (hBall v hv).2.2.mp hy⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hK⟩, rfl⟩
      exact ⟨(hBall v hv).2.2.mpr hK, ⟨v, hv, rfl⟩⟩
  refine ⟨U, hU, hIn, hSub, hSimply, ?_, B, t, r, hr, hCenter, ?_⟩
  · rw [hImage]
    exact (complexBall_avoiding_coordinateHyperplanes_isPathConnected B t hr hCenter).image'
      (ha.continuous.comp_continuousOn (e.symm.continuousOn.mono fun v hv => hTarget hv.1))
  · let L := W ∩ K
    let eL := e.symm.homeomorphOfImageSubsetSource (s := L) (t := e.symm '' L)
      (fun v hv => hTarget hv.1) rfl
    let eA := ha.isEmbedding.homeomorphImage (e.symm '' L)
    have h : a '' (e.symm '' L) = toricComplexBranchComplement ∩ U := by
      rw [← image_comp, hImage]
      rfl
    exact ⟨(eL.trans eA).trans (Homeomorph.setCongr h)⟩

/-- Inside any open neighborhood of a toric point there is a simply
connected open neighborhood with a path-connected branch complement. -/
theorem toricComplexPoint_has_simplyConnected_punctured_neighborhood_within
    (q : toricComplexPoints) {O : Set toricComplexPoints} (hO : IsOpen O) (hqO : q ∈ O) :
    ∃ U : Set toricComplexPoints, IsOpen U ∧ q ∈ U ∧ U ⊆ O ∧
      IsSimplyConnected U ∧ IsPathConnected (toricComplexBranchComplement ∩ U) := by
  obtain ⟨U, hOpen, hq, hSub, hSimply, hConn, _⟩ :=
    toricComplexPoint_has_normalCrossing_neighborhood_within q hO hqO
  exact ⟨U, hOpen, hq, hSub, hSimply, hConn⟩

/-- Near any point of the normal-crossing branch divisor, all based
loops in the punctured neighborhood commute. -/
theorem toricComplexPoint_has_commutative_punctured_neighborhood_within
    (q : toricComplexPoints) {O : Set toricComplexPoints} (hO : IsOpen O) (hqO : q ∈ O) :
    ∃ U : Set toricComplexPoints, IsOpen U ∧ q ∈ U ∧ U ⊆ O ∧
      ∀ o : ↥(toricComplexBranchComplement ∩ U),
        ∀ g h : FundamentalGroup ↥(toricComplexBranchComplement ∩ U) o, Commute g h := by
  obtain ⟨U, hOpen, hq, hSub, _, _, B, t, r, hr, hZero, ⟨e⟩⟩ :=
    toricComplexPoint_has_normalCrossing_neighborhood_within q hO hqO
  refine ⟨U, hOpen, hq, hSub, fun o g h => ?_⟩
  let w := (fundamentalGroupHomeomorphEquiv e.symm o).trans
    (complexBallAvoidingCoordinates_fundamentalGroupEquiv B t hr hZero (e.symm o))
  apply w.injective
  rw [w.map_mul, w.map_mul, mul_comm]

end

end Uniruledness.AbelianCover
