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
unramified point moved by the meridian. Its triple lift contracts in
the full normalization. -/
theorem normalizationComplexBranchPoint_has_contractible_triple_meridian_lift
    (q : normalizationComplexPoints) (U : Set normalizationComplexPoints)
    (hU : IsOpen U) (hqU : q ∈ U)
    (hq : normalizationComplexProjection q ∉ toricComplexBranchComplement) :
    ∃ x : NormalizationUnramifiedComplexPoints, x.val ∈ U ∧
      ∃ (γ : Path (f x) (f x)) (lifted : Path x x),
        cov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨x, rfl⟩ ≠ ⟨x, rfl⟩ ∧
        lifted.map cov.continuous = γ.trans (γ.trans γ) ∧
        (lifted.map continuous_subtype_val).Homotopic (Path.refl x.val) := by
  classical
  obtain ⟨B, a, e, chart, r, hSrc, hr, hCenter, hBall⟩ := normalizationComplexPoint_has_cubic_coordinate_ball q
  let z := chart q
  have hzZero (k : Fin 3) (hk : k ∈ B) : z k = 0 := hCenter k hk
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
  let L := Metric.ball (0 : ℂ) ρ
  let K := L \ {0}
  let c : ℂ := (ρ / 2 : ℝ)
  have hHalf : 0 < ρ / 2 := half_pos hρ
  have hC₀ : c ≠ 0 := Complex.ofReal_ne_zero.mpr hHalf.ne'
  have hC : c ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHalf]
    linarith
  let w (k : Fin 3) := if k ∈ B then c else z k
  let φ (u : ℂ) : V := Function.update w j u
  have hφBall (u : ℂ) (hu : u ∈ L) : φ u ∈ Metric.ball z ρ := by
    rw [ball_pi z hρ, mem_univ_pi]
    intro k
    by_cases hk : k = j
    · subst k
      simpa only [φ, Function.update_self, hzZero j hj] using hu
    · by_cases hK : k ∈ B
      · simpa only [φ, Function.update_of_ne hk, w, if_pos hK, hzZero k hK] using hC
      · simpa only [φ, Function.update_of_ne hk, w, if_neg hK] using (Metric.mem_ball_self (x := z k) hρ)
  have hφR (u : ℂ) (hu : u ∈ L) : φ u ∈ Metric.ball z r :=
    Metric.ball_subset_ball (min_le_left _ _) (hφBall u hu)
  have hφU (u : K) : chart.symm (φ u.val) ∈ U :=
    hSmall _ (Metric.ball_subset_ball (min_le_right _ _) (hφBall u.val u.property.1))
  have hUnram (u : K) : chart.symm (φ u.val) ∈ normalizationComplexProjection ⁻¹' toricComplexBranchComplement := by
    apply (hBall _ (hφR u.val u.property.1)).2.2.mpr
    intro k hk
    by_cases h : k = j
    · subst k
      simpa only [φ, Function.update_self, mem_singleton_iff] using u.property.2
    · simpa only [φ, Function.update_of_ne h, w, if_pos hk] using hC₀
  have hφCont : Continuous φ := by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · subst k
      have hId : Continuous (fun u : ℂ => u) := continuous_id
      simpa only [φ, Function.update_self] using hId
    · simpa only [φ, Function.update_of_ne h] using (continuous_const : Continuous (fun _ : ℂ => w k))
  let i : C(K, L) := ⟨fun u => ⟨u.val, u.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let G₀ : C(L, normalizationComplexPoints) :=
    ⟨fun u => chart.symm (φ u.val), continuousOn_univ.mp (chart.symm.continuousOn.comp
      (hφCont.comp continuous_subtype_val).continuousOn (fun u _ => (hBall _ (hφR u.val u.property)).1))⟩
  let G : C(K, NormalizationUnramifiedComplexPoints) :=
    ⟨fun u => ⟨G₀ (i u), hUnram u⟩, (G₀.continuous.comp i.continuous).subtype_mk _⟩
  have hG : Function.Injective G := by
    intro u v h
    have hEq := congrArg (fun y : NormalizationUnramifiedComplexPoints => chart y.val) h
    change chart (chart.symm (φ u.val)) = chart (chart.symm (φ v.val)) at hEq
    rw [chart.right_inv (hBall _ (hφR u.val u.property.1)).1,
      chart.right_inv (hBall _ (hφR v.val v.property.1)).1] at hEq
    exact Subtype.ext (by simpa only [φ, Function.update_self] using congrFun hEq j)
  have hCube (u v : K) (h : u.val ^ 3 = v.val ^ 3) : f (G u) = f (G v) := by
    have hMix : mixedCubicBaseCoordinates B (φ u.val) = mixedCubicBaseCoordinates B (φ v.val) := by
      funext k
      by_cases hk : k = j
      · subst k
        simpa only [mixedCubicBaseCoordinates, if_pos hj, φ, Function.update_self] using h
      · simp only [mixedCubicBaseCoordinates, φ, Function.update_of_ne hk]
    apply Subtype.ext
    change normalizationComplexProjection (chart.symm (φ u.val)) = normalizationComplexProjection (chart.symm (φ v.val))
    rw [(hBall _ (hφR u.val u.property.1)).2.1, (hBall _ (hφR v.val v.property.1)).2.1, hMix]
  let u : K := ⟨c, hC, hC₀⟩
  obtain ⟨γ, lifted, hProjection, hMove⟩ := coveringMap_cubicMeridian_has_triple_lift cov G hG hCube u
  refine ⟨G u, hφU u, γ, lifted.map G.continuous, hMove, ?_, ?_⟩
  · rwa [Path.map_map]
  · letI : ContractibleSpace L := (convex_ball (0 : ℂ) ρ).contractibleSpace ⟨c, hC⟩
    have hNull : (lifted.map i.continuous).Homotopic (Path.refl (i u)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have hMap : (lifted.map i.continuous).map G₀.continuous = (lifted.map G.continuous).map continuous_subtype_val := by
      ext t <;> rfl
    have hNull' := hNull.map G₀
    rw [hMap] at hNull'
    exact hNull'

/-- A local meridian acts as a three-cycle on a nearby unramified sheet. -/
theorem normalizationComplexBranchPoint_has_local_meridian_cycle
    (q : normalizationComplexPoints) (U : Set normalizationComplexPoints)
    (hU : IsOpen U) (hqU : q ∈ U)
    (hq : normalizationComplexProjection q ∉ toricComplexBranchComplement) :
    ∃ x : NormalizationUnramifiedComplexPoints, x.val ∈ U ∧
      ∃ γ : Path (f x) (f x), let δ := Path.Homotopic.Quotient.mk γ
        cov.monodromy δ ⟨x, rfl⟩ ≠ ⟨x, rfl⟩ ∧
        cov.monodromy (δ.trans (δ.trans δ)) ⟨x, rfl⟩ = ⟨x, rfl⟩ := by
  obtain ⟨x, hx, γ, lifted, hNe, hProj, _⟩ :=
    normalizationComplexBranchPoint_has_contractible_triple_meridian_lift q U hU hqU hq
  refine ⟨x, hx, γ, hNe, ?_⟩
  have h := cov.monodromy_map (Path.Homotopic.Quotient.mk lifted)
  rw [← Path.Homotopic.Quotient.mk_map, hProj, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans] at h
  exact h

end

end Uniruledness.AbelianCover
