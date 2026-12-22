import Uniruledness.AbelianCover.CoordinatePuncturedLaurent
import Uniruledness.AbelianCover.HolomorphicCoordinateDivision
import Uniruledness.AbelianCover.ParametricLaurentCoefficient

/-!
# Division on a neighbourhood of a coordinate hyperplane
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

private theorem differentiable_updateJoint {n : ℕ} (i : Fin n) :
    Differentiable ℂ (fun p : V n × ℂ => Function.update p.1 i p.2) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact differentiable_snd
  · simp only [Function.update_of_ne h]
    have hProj : Differentiable ℂ (fun x : V n => x j) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).differentiable
    exact hProj.comp (differentiable_fst : Differentiable ℂ (Prod.fst : V n × ℂ → V n))

set_option maxHeartbeats 7700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Vanishing along a coordinate hyperplane gives a holomorphic
quotient by that coordinate on a neighbourhood of each of its points. -/
theorem exists_local_holomorphic_coordinate_division {n : ℕ} (i : Fin n)
    {U : Set (V n)} (hU : IsOpen U) {f : V n → ℂ} (hf : DifferentiableOn ℂ f U)
    (hZero : ∀ y ∈ U, y i = 0 → f y = 0)
    {x : V n} (hx : x ∈ U) (hx₀ : x i = 0) :
    ∃ (W : Set (V n)) (g : V n → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      DifferentiableOn ℂ g W ∧ EqOn f (fun y => y i * g y) W := by
  obtain ⟨δ, hδ, hSub⟩ := Metric.isOpen_iff.mp hU x hx
  let R := δ / 2
  have hR : 0 < R := half_pos hδ
  have hRδ : R < δ := half_lt_self hδ
  let B := ball x R
  let u (p : V n × ℂ) := f (Function.update p.1 i p.2)
  have hMap : MapsTo (fun p : V n × ℂ => Function.update p.1 i p.2) (B ×ˢ ball 0 δ) U := by
    intro p hp
    apply hSub
    rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hδ]
    have hp₁ : ∀ j, ‖p.1 j - x j‖ < R := (pi_norm_lt_iff hR).mp (by
      change ‖p.1 - x‖ < R
      exact mem_ball_iff_norm.mp hp.1)
    intro j
    change ‖Function.update p.1 i p.2 j - x j‖ < δ
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, hx₀, sub_zero] using mem_ball_zero_iff.mp hp.2
    · rw [Function.update_of_ne hj]
      exact (hp₁ j).trans hRδ
  have hu : DifferentiableOn ℂ u (B ×ˢ ball 0 δ) :=
    hf.comp (differentiable_updateJoint i).differentiableOn hMap
  have hDom : B ×ˢ closedBall (0 : ℂ) R ⊆ B ×ˢ ball 0 δ :=
    Set.prod_mono Subset.rfl (closedBall_subset_ball hRδ)
  have hSmooth : ContDiffOn ℝ 1 u (B ×ˢ closedBall 0 R) :=
    ((contDiffOn_real_of_complexDifferentiableOn_prod_coordinate (isOpen_ball.prod isOpen_ball) hu).of_le
      (by simp)).mono hDom
  obtain ⟨g, hg, hFact⟩ := exists_holomorphic_coordinate_quotient isOpen_ball hR (hu.mono hDom) hSmooth
  let j (y : V n) := (y, y i)
  have hj : MapsTo j B (B ×ˢ ball 0 R) := by
    intro y hy
    refine ⟨hy, mem_ball_zero_iff.mpr ?_⟩
    have hy₀ := (pi_norm_lt_iff hR).mp (mem_ball_iff_norm.mp hy) i
    simpa only [Pi.sub_apply, hx₀, sub_zero] using hy₀
  refine ⟨B, g ∘ j, isOpen_ball, mem_ball_self hR, (ball_subset_ball hRδ.le).trans hSub,
    hg.comp (differentiable_id.prodMk (differentiable_apply i)).differentiableOn hj, ?_⟩
  intro y hy
  have h := hFact (j y) (hj hy)
  change y i * g (j y) = f (Function.update y i (y i)) - f (Function.update y i 0) at h
  have hz : f (Function.update y i 0) = 0 :=
    hZero _ (hMap (show (y, (0 : ℂ)) ∈ B ×ˢ ball 0 δ from ⟨hy, mem_ball_self hδ⟩)) (Function.update_self ..)
  rwa [Function.update_eq_self, hz, sub_zero, eq_comm] at h

end

end Uniruledness.AbelianCover
