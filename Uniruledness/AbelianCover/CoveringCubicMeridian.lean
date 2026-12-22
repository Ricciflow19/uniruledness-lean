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

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cube of a local meridian is represented by the projection of
a closed loop in the punctured root disk. -/
theorem coveringMap_cubicMeridian_has_triple_lift
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X} (cov : IsCoveringMap p)
    {r : ℝ} (G : C(puncturedDisk r, Y)) (hG : Function.Injective G)
    (hCube : ∀ u v : puncturedDisk r, u.val ^ 3 = v.val ^ 3 → p (G u) = p (G v))
    (u : puncturedDisk r) :
    ∃ (γ : Path (p (G u)) (p (G u))) (lifted : Path u u),
      lifted.map (cov.continuous.comp G.continuous) = γ.trans (γ.trans γ) ∧
      cov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨G u, rfl⟩ ≠ ⟨G u, rfl⟩ := by
  let L := cubicMeridianOrbit u
  have hL₀ : L 0 = u := Subtype.ext (cubicMeridianLift_start u.val)
  have hL₃ : L 3 = u := Subtype.ext (cubicMeridianLift_three u.val)
  let F : C(puncturedDisk r, X) := ⟨p ∘ G, cov.continuous.comp G.continuous⟩
  have hPeriodic (t : ℝ) (k : ℕ) : F (L (t + k)) = F (L t) :=
    hCube _ _ (cubicMeridianLift_cube_add_nat u.val t k)
  have hBase (k : ℕ) : F (L k) = F u := by
    have h := (hPeriodic 0 k).trans (congrArg F hL₀)
    rwa [zero_add] at h
  let S (k : ℕ) : Path (L k) (L (k + 1 : ℕ)) :=
    ⟨⟨fun t => L (t.val + k), L.continuous.comp (continuous_subtype_val.add continuous_const)⟩,
      by change L (0 + (k : ℝ)) = L k; rw [zero_add],
      by
        change L (1 + (k : ℝ)) = L (((k + 1 : ℕ) : ℝ))
        congr 1
        push_cast
        ring⟩
  let γ : Path (F u) (F u) := ((S 0).map F.continuous).cast (hBase 0).symm (hBase 1).symm
  have hArc (k : ℕ) : ((S k).map F.continuous).cast (hBase k).symm (hBase (k + 1)).symm = γ := by
    ext t
    change F (L (t.val + k)) = F (L (t.val + ((0 : ℕ) : ℝ)))
    simpa only [Nat.cast_zero, add_zero] using hPeriodic t.val k
  let T := (S 0).trans ((S 1).trans (S 2))
  let lifted : Path u u := T.cast hL₀.symm hL₃.symm
  have hMap : lifted.map F.continuous =
      (T.map F.continuous).cast (hBase 0).symm (hBase 3).symm := by
    ext t
    rfl
  have hTriple : lifted.map F.continuous = γ.trans (γ.trans γ) := by
    rw [hMap]
    change (((S 0).trans ((S 1).trans (S 2))).map F.continuous).cast (hBase 0).symm (hBase 3).symm = _
    rw [Path.map_trans, Path.map_trans, Path.cast_trans _ _ _ (hBase 1).symm _,
      Path.cast_trans _ _ _ (hBase 2).symm _, hArc 0, hArc 1, hArc 2]
  refine ⟨γ, lifted, hTriple, fun h => ?_⟩
  let Γ := (S 0).map G.continuous
  have hStart : Γ 0 = G u := by
    change G (L (0 + ((0 : ℕ) : ℝ))) = G u
    rw [Nat.cast_zero, zero_add, hL₀]
  have hLift : (cov.monodromy (Path.Homotopic.Quotient.mk γ) (⟨G u, rfl⟩ : p ⁻¹' {p (G u)}) : Y) = Γ 1 :=
    cov.monodromy_eq_apply_one (Γ := Γ.toContinuousMap) rfl hStart
  have hFix : G (L 1) = G (L 0) := by
    have h' := hLift.symm.trans (congrArg Subtype.val h)
    change G (L (1 + ((0 : ℕ) : ℝ))) = G u at h'
    rw [Nat.cast_zero, add_zero] at h'
    exact h'.trans (congrArg G hL₀.symm)
  exact cubicMeridianLift_end_ne_start u.property.2 (congrArg Subtype.val (hG hFix))

end

end Uniruledness.AbelianCover
