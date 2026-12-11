import Uniruledness.AbelianCover.CoveringCubicMeridian
import Uniruledness.AbelianCover.NormalizationComplexMonodromy

/-!
# Local meridians in the actual normalization covering
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev f := normalizationUnramifiedComplexProjection
private abbrev cov := normalizationUnramifiedComplexProjection_isCoveringMap

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Arbitrarily close to a point above the branch locus there is an
unramified starting point moved by the lift of a local meridian. -/
theorem normalizationComplexBranchPoint_has_local_meridian
    (q : normalizationComplexPoints) (U : Set normalizationComplexPoints)
    (hU : IsOpen U) (hqU : q ∈ U)
    (hq : normalizationComplexProjection q ∉ toricComplexBranchComplement) :
    ∃ x : NormalizationUnramifiedComplexPoints, x.val ∈ U ∧
      ∃ γ : Path (f x) (f x), cov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨x, rfl⟩ ≠ ⟨x, rfl⟩ := by
  classical
  obtain ⟨B, a, e, chart, r, hSrc, hr, hCenter, hBall⟩ := normalizationComplexPoint_has_cubic_coordinate_ball q
  let z := chart q
  have hzT : z ∈ chart.target := chart.map_source hSrc
  have hzQ : chart.symm z = q := chart.left_inv hSrc
  have hB : B.Nonempty := by
    by_contra hEmpty
    have hUnram := (hBall z (Metric.mem_ball_self hr)).2.2.mpr (fun j hj => (hEmpty ⟨j, hj⟩).elim)
    change normalizationComplexProjection (chart.symm z) ∈ toricComplexBranchComplement at hUnram
    rw [hzQ] at hUnram
    exact hq hUnram
  obtain ⟨j, hj⟩ := hB
  have hZmem : chart.symm z ∈ U := by rw [hzQ]; exact hqU
  have hNear : ∀ᶠ v in 𝓝 z, chart.symm v ∈ U :=
    (chart.symm.continuousAt hzT).eventually (hU.eventually_mem hZmem)
  obtain ⟨s, hs, hSmall⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hs
  let K := Metric.ball (0 : ℂ) ρ \ {0}
  let c : ℂ := (ρ / 2 : ℝ)
  have hHalf : 0 < ρ / 2 := half_pos hρ
  have hC₀ : c ≠ 0 := Complex.ofReal_ne_zero.mpr hHalf.ne'
  have hC : c ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHalf]
    linarith
  let w (k : Fin 3) := if k ∈ B then c else z k
  let φ (u : K) : V := Function.update w j u.val
  have hφBall (u : K) : φ u ∈ Metric.ball z ρ := by
    rw [ball_pi z hρ, mem_univ_pi]
    intro k
    by_cases hk : k = j
    · subst k
      simpa only [φ, Function.update_self, hCenter j hj] using u.property.1
    · by_cases hK : k ∈ B
      · simpa only [φ, Function.update_of_ne hk, w, if_pos hK, hCenter k hK] using hC
      · simpa only [φ, Function.update_of_ne hk, w, if_neg hK] using (Metric.mem_ball_self (x := z k) hρ)
  have hφR (u : K) : φ u ∈ Metric.ball z r := Metric.ball_subset_ball (min_le_left _ _) (hφBall u)
  have hφU (u : K) : chart.symm (φ u) ∈ U := hSmall _ (Metric.ball_subset_ball (min_le_right _ _) (hφBall u))
  have hUnram (u : K) : chart.symm (φ u) ∈ normalizationComplexProjection ⁻¹' toricComplexBranchComplement := by
    apply (hBall _ (hφR u)).2.2.mpr
    intro k hk
    by_cases h : k = j
    · subst k
      exact u.property.2
    · simpa only [φ, Function.update_of_ne h, w, if_pos hk] using hC₀
  have hφCont : Continuous φ := by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · subst k
      simpa only [φ, Function.update_self] using (continuous_subtype_val : Continuous (Subtype.val : K → ℂ))
    · simpa only [φ, Function.update_of_ne h] using (continuous_const : Continuous (fun _ : K => w k))
  let G : C(K, NormalizationUnramifiedComplexPoints) :=
    ⟨fun u => ⟨chart.symm (φ u), hUnram u⟩,
      (continuousOn_univ.mp (chart.symm.continuousOn.comp hφCont.continuousOn
        (fun u _ => (hBall _ (hφR u)).1))).subtype_mk _⟩
  have hG : Function.Injective G := by
    intro u v h
    have hEq := congrArg (fun y : NormalizationUnramifiedComplexPoints => chart y.val) h
    change chart (chart.symm (φ u)) = chart (chart.symm (φ v)) at hEq
    rw [chart.right_inv (hBall _ (hφR u)).1, chart.right_inv (hBall _ (hφR v)).1] at hEq
    exact Subtype.ext (by simpa only [φ, Function.update_self] using congrFun hEq j)
  have hCube (u v : K) (h : u.val ^ 3 = v.val ^ 3) : f (G u) = f (G v) := by
    have hMix : mixedCubicBaseCoordinates B (φ u) = mixedCubicBaseCoordinates B (φ v) := by
      funext k
      by_cases hk : k = j
      · subst k
        simpa only [mixedCubicBaseCoordinates, if_pos hj, φ, Function.update_self] using h
      · simp only [mixedCubicBaseCoordinates, φ, Function.update_of_ne hk]
    apply Subtype.ext
    change normalizationComplexProjection (chart.symm (φ u)) = normalizationComplexProjection (chart.symm (φ v))
    rw [(hBall _ (hφR u)).2.1, (hBall _ (hφR v)).2.1, hMix]
  let u : K := ⟨c, hC, hC₀⟩
  exact ⟨G u, hφU u, coveringMap_cubicMeridian_monodromy_ne_self cov G hG hCube u⟩

end

end Uniruledness.AbelianCover
