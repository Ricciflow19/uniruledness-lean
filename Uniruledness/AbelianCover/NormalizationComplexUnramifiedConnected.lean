import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Uniruledness.AbelianCover.LocalBranchComplementConnected
import Uniruledness.AbelianCover.NormalizationComplexPathConnected
import Uniruledness.AbelianCover.NormalizationComplexUnramifiedCovering

/-!
# Path connectedness of the unramified part of the normalization
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev D := normalizationComplexProjection ⁻¹' toricComplexBranchComplement

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a small coordinate ball both the projection and the branch
complement have their mixed cubic descriptions. -/
theorem normalizationComplexPoint_has_cubic_coordinate_ball (q : normalizationComplexPoints) :
    ∃ (B : Finset (Fin 3)) (a : V → toricComplexPoints) (e : OpenPartialHomeomorph V V)
      (chart : OpenPartialHomeomorph normalizationComplexPoints V) (r : ℝ),
      q ∈ chart.source ∧ 0 < r ∧ (∀ j ∈ B, chart q j = 0) ∧
      ∀ v ∈ Metric.ball (chart q) r, v ∈ chart.target ∧
        normalizationComplexProjection (chart.symm v) = a (e.symm (mixedCubicBaseCoordinates B v)) ∧
        (chart.symm v ∈ D ↔ ∀ j ∈ B, v j ≠ 0) := by
  classical
  obtain ⟨i, C, a, E, t, _, hE, rfl, hProj, hA⟩ := normalizationComplexPoint_has_cubicChart q
  obtain ⟨B, e, g, ht, he₀, hB, he, hProjLocal⟩ :=
    C.complexPolynomialSolutions_has_openChart_with_active_equations t
  let z := g t
  let F (v : V) := E (g.symm v)
  let K : Set V := {v | ∀ j ∈ B, v j ≠ 0}
  let d (u : V) := MvPolynomial.aeval u (hBranchPolynomialSection ℂ i (C.perm 3))
  have hCenter (j : Fin 3) (hj : j ∈ B) : z j = 0 := by
    have h := congrFun hProjLocal.self_of_nhds j
    rw [g.left_inv ht, he j hj, (hB j).mp hj, mixedCubicBaseCoordinates, if_pos hj] at h
    by_contra hZ
    exact (pow_ne_zero 3 hZ) h.symm
  have hAway (j : Fin 3) (hj : j ∉ B) : t.val.2 j ≠ 0 := by
    intro h
    have hSol := (eq_div_iff t.property.2.1).mp (t.property.2.2 j)
    change t.val.2 j ^ 3 * d t.val.1 = MvPolynomial.aeval t.val.1
      (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) at hSol
    have hZero : MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) = 0 := by
      simpa only [h, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul] using hSol.symm
    exact hj ((hB j).mpr hZero)
  have hNonzero : ∀ᶠ v in 𝓝 z, ∀ j, j ∉ B → (g.symm v).val.2 j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ B
    · exact Eventually.of_forall (fun _ h => (h hj).elim)
    · have hC : ContinuousAt (fun v => (g.symm v).val.2 j) z :=
        ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).continuousAt.comp
          (g.symm.continuousAt (g.map_source ht))
      have hZ : (g.symm z).val.2 j ≠ 0 := by
        change (g.symm (g t)).val.2 j ≠ 0
        rw [g.left_inv ht]
        exact hAway j hj
      exact (hC.eventually (isOpen_compl_singleton.eventually_mem hZ)).mono fun _ h _ => h
  have hNormal : ∀ᶠ v in 𝓝 z, F v ∈ D ↔ v ∈ K := by
    filter_upwards [hProjLocal, hNonzero] with v hv hn
    let u := g.symm v
    change normalizationComplexProjection (E u) ∈ toricComplexBranchComplement ↔ v ∈ K
    rw [hProj, toricComplexBranchComplement_chart i a hA u.val.1]
    change (∀ b : Fin 4, MvPolynomial.aeval u.val.1 (hBranchPolynomialSection ℂ i b) ≠ 0) ↔ v ∈ K
    rw [C.complexPolynomialSolution_avoids_branches_iff u]
    have hRoots (j : Fin 3) (hj : j ∈ B) : u.val.2 j ≠ 0 ↔ v j ≠ 0 := by
      have hd : d u.val.1 ≠ 0 := u.property.2.1
      have hEq := (eq_div_iff hd).mp (u.property.2.2 j)
      have hPoly := congrFun hv j
      change e u.val.1 j = mixedCubicBaseCoordinates B v j at hPoly
      rw [he j hj, mixedCubicBaseCoordinates, if_pos hj] at hPoly
      have hPow : u.val.2 j ^ 3 * d u.val.1 = v j ^ 3 := hEq.trans hPoly
      constructor
      · intro h hZ
        have hP : u.val.2 j ^ 3 * d u.val.1 = 0 := by simpa [hZ] using hPow
        exact (pow_ne_zero 3 h) ((mul_eq_zero.mp hP).resolve_right hd)
      · intro h hZ
        have hP : v j ^ 3 = 0 := by simpa [hZ] using hPow.symm
        exact (pow_ne_zero 3 h) hP
    exact ⟨fun h j hj => (hRoots j hj).mp (h j), fun h j =>
      if hj : j ∈ B then (hRoots j hj).mpr (h j hj) else hn j hj⟩
  letI : Nonempty C.complexPolynomialSolutions := ⟨t⟩
  let A := hE.toOpenPartialHomeomorph E
  let chart := A.symm.trans g
  have hT : E t ∈ A.target := by
    rw [hE.toOpenPartialHomeomorph_target]
    exact mem_range_self t
  have hInv : A.symm (E t) = t := by rw [hE.toOpenPartialHomeomorph_left_inv E]
  have hSource : E t ∈ chart.source := by
    change E t ∈ A.symm.source ∩ A.symm ⁻¹' g.source
    refine ⟨hT, ?_⟩
    change A.symm (E t) ∈ g.source
    rwa [hInv]
  have hChart : chart (E t) = z := congrArg g hInv
  have hZ : z ∈ chart.target := hChart ▸ chart.map_source hSource
  have hNear : ∀ᶠ v in 𝓝 z, (g.symm v).val.1 ∈ e.source := by
    have hAt : (g.symm z).val.1 ∈ e.source := by
      change (g.symm (g t)).val.1 ∈ e.source
      rwa [g.left_inv ht]
    exact ((continuous_fst.comp continuous_subtype_val).continuousAt.comp
      (g.symm.continuousAt (g.map_source ht))).eventually (e.open_source.eventually_mem hAt)
  have hEvent : ∀ᶠ v in 𝓝 z, v ∈ chart.target ∧
      normalizationComplexProjection (chart.symm v) = a (e.symm (mixedCubicBaseCoordinates B v)) ∧
      (chart.symm v ∈ D ↔ ∀ j ∈ B, v j ≠ 0) := by
    filter_upwards [chart.open_target.eventually_mem hZ, hNormal, hProjLocal, hNear] with v hv hD heq hf
    refine ⟨hv, ?_, hD⟩
    change normalizationComplexProjection (E (g.symm v)) = a (e.symm (mixedCubicBaseCoordinates B v))
    rw [hProj, ← heq, e.left_inv hf]
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp hEvent
  refine ⟨B, a, e, chart, r, hSource, hr, ?_, ?_⟩
  · rw [hChart]
    exact hCenter
  · rw [hChart]
    exact hBall

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13500000 in
/-- Every complex point has a simply connected neighborhood in which
the unramified locus is a product of disks and punctured disks. -/
theorem normalizationComplexPoint_has_simplyConnected_cubic_neighborhood_within (q : normalizationComplexPoints)
    {O : Set normalizationComplexPoints} (hO : IsOpen O) (hqO : q ∈ O) :
    ∃ U : Set normalizationComplexPoints, IsOpen U ∧ q ∈ U ∧ U ⊆ O ∧
      IsSimplyConnected U ∧ IsPathConnected (D ∩ U) := by
  classical
  obtain ⟨B, _, _, chart, r₀, hq, hr₀, hCenter, hBall₀⟩ := normalizationComplexPoint_has_cubic_coordinate_ball q
  let z := chart q
  have hzZero (j : Fin 3) (hj : j ∈ B) : z j = 0 := hCenter j hj
  have hZmem : chart.symm z ∈ O := by
    change chart.symm (chart q) ∈ O
    rwa [chart.left_inv hq]
  have hNear : ∀ᶠ v in 𝓝 z, chart.symm v ∈ O :=
    (chart.symm.continuousAt (chart.map_source hq)).eventually (hO.eventually_mem hZmem)
  obtain ⟨s, hs, hS⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let r := min r₀ s
  have hr : 0 < r := lt_min hr₀ hs
  have hBall (v : V) (hv : v ∈ Metric.ball z r) :=
    hBall₀ v (Metric.ball_subset_ball (min_le_left _ _) hv)
  let F := chart.symm
  let W := Metric.ball z r
  let K : Set V := {v | ∀ j ∈ B, v j ≠ 0}
  let U := F '' W
  have hTarget : W ⊆ chart.target := fun v hv => (hBall v hv).1
  have hU : IsOpen U := chart.isOpen_image_symm_of_subset_target Metric.isOpen_ball hTarget
  have hMem : q ∈ U := ⟨z, Metric.mem_ball_self hr, chart.left_inv hq⟩
  have hOut : U ⊆ O := by
    rintro q' ⟨v, hv, rfl⟩
    exact hS v (Metric.ball_subset_ball (min_le_right _ _) hv)
  have hImage : D ∩ U = F '' (W ∩ K) := by
    ext y
    constructor
    · rintro ⟨hy, v, hv, rfl⟩
      exact ⟨v, ⟨hv, (hBall v hv).2.2.mp hy⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hK⟩, rfl⟩
      exact ⟨(hBall v hv).2.2.mpr hK, ⟨v, hv, rfl⟩⟩
  have hPath : IsPathConnected (W ∩ K) :=
    complexBall_avoiding_coordinateHyperplanes_isPathConnected B z hr hzZero
  have hSimplyW : IsSimplyConnected W := by
    letI : ContractibleSpace W := (convex_ball z r).contractibleSpace ⟨z, Metric.mem_ball_self hr⟩
    change SimplyConnectedSpace W
    infer_instance
  let home := chart.symm.homeomorphOfImageSubsetSource (s := W) (t := U) hTarget rfl
  have hSimplyU : IsSimplyConnected U := by
    letI := hSimplyW.simplyConnectedSpace
    exact home.symm.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨U, hU, hMem, hOut, hSimplyU, ?_⟩
  rw [hImage]
  exact hPath.image' (chart.symm.continuousOn.mono fun v hv => hTarget hv.1)

theorem normalizationComplexPoint_has_simplyConnected_cubic_neighborhood (q : normalizationComplexPoints) :
    ∃ U : Set normalizationComplexPoints, IsOpen U ∧ q ∈ U ∧
      IsSimplyConnected U ∧ IsPathConnected (D ∩ U) := by
  obtain ⟨U, hU, hq, _, hSimply, hD⟩ :=
    normalizationComplexPoint_has_simplyConnected_cubic_neighborhood_within q isOpen_univ (mem_univ q)
  exact ⟨U, hU, hq, hSimply, hD⟩

theorem normalizationComplexPoint_has_pathConnected_unramified_neighborhood (q : normalizationComplexPoints) :
    ∃ U : Set normalizationComplexPoints, IsOpen U ∧ q ∈ U ∧ IsPathConnected (D ∩ U) := by
  obtain ⟨U, hU, hQ, _, hD⟩ := normalizationComplexPoint_has_simplyConnected_cubic_neighborhood q
  exact ⟨U, hU, hQ, hD⟩

/-- The 27-sheeted ordinary covering has path-connected total space
over the branch complement. -/
theorem normalizationComplexUnramified_isPathConnected : IsPathConnected D := by
  letI := normalizationComplexPoints_pathConnected
  exact isPathConnected_of_dense_of_local_intersections D normalizationComplexUnramified_dense
    normalizationComplexPoint_has_pathConnected_unramified_neighborhood

/-- Inside any path-connected open set of the normalization its
unramified part is still path connected. -/
theorem normalizationComplexUnramified_inter_isPathConnected {U : Set normalizationComplexPoints}
    (hU : IsOpen U) (hConn : IsPathConnected U) : IsPathConnected (D ∩ U) := by
  apply isPathConnected_inter_of_dense_of_local_basis D normalizationComplexUnramified_dense _ hU hConn
  intro q O hO hq
  obtain ⟨W, hW, hqW, hWO, _, hP⟩ := normalizationComplexPoint_has_simplyConnected_cubic_neighborhood_within q hO hq
  exact ⟨W, hW, hqW, hWO, hP⟩

end

end Uniruledness.AbelianCover
