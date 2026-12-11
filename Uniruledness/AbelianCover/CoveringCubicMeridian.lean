import Mathlib.Topology.Homotopy.Lifting
import Uniruledness.AbelianCover.AnalyticCubicMeridian

/-!
# The monodromy of a cubically parametrized punctured disk
-/

namespace Uniruledness.AbelianCover

open Set Topology unitInterval

noncomputable section

private abbrev puncturedDisk (r : ℝ) := Metric.ball (0 : ℂ) r \ {0}

private def cubicMeridianOrbit {r : ℝ} (u : puncturedDisk r) : C(ℝ, puncturedDisk r) where
  toFun t := ⟨cubicMeridianLift u.val t, by
    refine ⟨?_, ?_⟩
    · simpa only [Metric.mem_ball, dist_zero_right, cubicMeridianLift_norm] using u.property.1
    · exact mul_ne_zero u.property.2 (Complex.exp_ne_zero _)⟩
  continuous_toFun := (cubicMeridianLift_continuous u.val).subtype_mk _

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A punctured-disk coordinate in which the projection factors through
the cube gives a three-cycle of the starting sheet under local monodromy. -/
theorem coveringMap_cubicMeridian_monodromy_cycle
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X} (cov : IsCoveringMap p)
    {r : ℝ} (G : C(puncturedDisk r, Y)) (hG : Function.Injective G)
    (hCube : ∀ u v : puncturedDisk r, u.val ^ 3 = v.val ^ 3 → p (G u) = p (G v))
    (u : puncturedDisk r) :
    ∃ γ : Path (p (G u)) (p (G u)),
      let δ := Path.Homotopic.Quotient.mk γ
      cov.monodromy δ ⟨G u, rfl⟩ ≠ ⟨G u, rfl⟩ ∧
      cov.monodromy (δ.trans (δ.trans δ)) ⟨G u, rfl⟩ = ⟨G u, rfl⟩ := by
  let L := cubicMeridianOrbit u
  let F := G.comp L
  have hZero : F 0 = G u := congrArg G (Subtype.ext (cubicMeridianLift_start u.val))
  have hPeriodic (t : ℝ) (k : ℕ) : p (F (t + k)) = p (F t) :=
    hCube _ _ (cubicMeridianLift_cube_add_nat u.val t k)
  let x (k : ℕ) : p ⁻¹' {p (G u)} := ⟨F k, by
    have h := (hPeriodic 0 k).trans (congrArg p hZero)
    rwa [zero_add] at h⟩
  let Γ (k : ℕ) : C(I, Y) :=
    ⟨fun t => F (t.val + k), F.continuous.comp (continuous_subtype_val.add continuous_const)⟩
  have hStart (k : ℕ) : Γ k 0 = (x k).val := by
    change F (0 + k) = F k
    rw [zero_add]
  have hEnd (k : ℕ) : Γ k 1 = (x (k + 1)).val := by
    change F (1 + (k : ℝ)) = F (((k + 1 : ℕ) : ℝ))
    congr 1
    push_cast
    ring
  let γ : Path (p (G u)) (p (G u)) :=
    ⟨⟨fun t => p (Γ 0 t), cov.continuous.comp (Γ 0).continuous⟩,
      (congrArg p (hStart 0)).trans (x 0).property, (congrArg p (hEnd 0)).trans (x 1).property⟩
  let δ := Path.Homotopic.Quotient.mk γ
  have hProjection (k : ℕ) : p ∘ Γ k = γ := by
    funext t
    change p (F (t.val + k)) = p (F (t.val + ((0 : ℕ) : ℝ)))
    simpa only [Nat.cast_zero, add_zero] using hPeriodic t.val k
  have hStep (k : ℕ) : cov.monodromy δ (x k) = x (k + 1) :=
    Subtype.ext ((cov.monodromy_eq_apply_one (γ := γ) (Γ := Γ k) (hProjection k) (hStart k)).trans (hEnd k))
  have hx₀ : x 0 = ⟨G u, rfl⟩ := Subtype.ext (by simpa only [x, Nat.cast_zero] using hZero)
  have hx₃ : x 3 = x 0 := by
    apply Subtype.ext
    rw [show (x 0).val = G u from congrArg Subtype.val hx₀]
    exact congrArg G (Subtype.ext (cubicMeridianLift_three u.val))
  have hx₁ : x 1 ≠ x 0 := by
    intro h
    have hRoots := congrArg Subtype.val (hG (congrArg Subtype.val h))
    exact cubicMeridianLift_end_ne_start u.property.2 hRoots
  refine ⟨γ, ?_⟩
  change cov.monodromy δ ⟨G u, rfl⟩ ≠ ⟨G u, rfl⟩ ∧
    cov.monodromy (δ.trans (δ.trans δ)) ⟨G u, rfl⟩ = ⟨G u, rfl⟩
  rw [← hx₀]
  constructor
  · rw [hStep 0]
    exact hx₁
  · rw [cov.monodromy_trans_apply, cov.monodromy_trans_apply, hStep 0, hStep 1, hStep 2]
    exact hx₃

theorem coveringMap_cubicMeridian_monodromy_ne_self
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X} (cov : IsCoveringMap p)
    {r : ℝ} (G : C(puncturedDisk r, Y)) (hG : Function.Injective G)
    (hCube : ∀ u v : puncturedDisk r, u.val ^ 3 = v.val ^ 3 → p (G u) = p (G v))
    (u : puncturedDisk r) :
    ∃ γ : Path (p (G u)) (p (G u)),
      cov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨G u, rfl⟩ ≠ ⟨G u, rfl⟩ := by
  obtain ⟨γ, h, _⟩ := coveringMap_cubicMeridian_monodromy_cycle cov G hG hCube u
  exact ⟨γ, h⟩

end

end Uniruledness.AbelianCover
