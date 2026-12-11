import Mathlib.Topology.Homotopy.Lifting
import Uniruledness.AbelianCover.AnalyticCubicMeridian

/-!
# The monodromy of a cubically parametrized punctured disk
-/

namespace Uniruledness.AbelianCover

open Set Topology unitInterval

noncomputable section

private abbrev puncturedDisk (r : ℝ) := Metric.ball (0 : ℂ) r \ {0}

private def cubicMeridianInPuncturedDisk {r : ℝ} (u : puncturedDisk r) : C(I, puncturedDisk r) where
  toFun t := ⟨cubicMeridianLift u.val t.val, by
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right, cubicMeridianLift_norm] using u.property.1
    · exact mul_ne_zero u.property.2 (Complex.exp_ne_zero _)⟩
  continuous_toFun := ((cubicMeridianLift_continuous u.val).comp continuous_subtype_val).subtype_mk _

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A punctured-disk coordinate in which the projection factors through
the cube exhibits a base loop whose monodromy moves its starting sheet. -/
theorem coveringMap_cubicMeridian_monodromy_ne_self
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X} (cov : IsCoveringMap p)
    {r : ℝ} (G : C(puncturedDisk r, Y)) (hG : Function.Injective G)
    (hCube : ∀ u v : puncturedDisk r, u.val ^ 3 = v.val ^ 3 → p (G u) = p (G v))
    (u : puncturedDisk r) :
    ∃ γ : Path (p (G u)) (p (G u)),
      cov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨G u, rfl⟩ ≠ ⟨G u, rfl⟩ := by
  let L := cubicMeridianInPuncturedDisk u
  let Γ := G.comp L
  have hZero : L 0 = u := Subtype.ext (cubicMeridianLift_start u.val)
  have hEnd : Γ 1 ≠ Γ 0 := by
    intro hEq
    have h := congrArg Subtype.val (hG hEq)
    exact cubicMeridianLift_end_ne_start u.property.2 h
  have hEq : p (Γ 1) = p (Γ 0) := by
    apply hCube
    change cubicMeridianLift u.val 1 ^ 3 = cubicMeridianLift u.val 0 ^ 3
    rw [cubicMeridianLift_cube, cubicMeridianLoop_end, cubicMeridianLift_start]
  have hStart : Γ 0 = G u := congrArg G hZero
  let γ : Path (p (G u)) (p (G u)) :=
    ⟨⟨fun t => p (Γ t), cov.continuous.comp Γ.continuous⟩, congrArg p hStart, hEq.trans (congrArg p hStart)⟩
  refine ⟨γ, fun h => ?_⟩
  have hLift : (cov.monodromy (Path.Homotopic.Quotient.mk γ) (⟨G u, rfl⟩ : p ⁻¹' {p (G u)}) : Y) = Γ 1 :=
    cov.monodromy_eq_apply_one (Γ := Γ) rfl hStart
  exact hEnd (hLift.symm.trans ((congrArg Subtype.val h).trans hStart.symm))

end

end Uniruledness.AbelianCover
