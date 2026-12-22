import Uniruledness.AbelianCover.ComplexCauchyRiemann
import Uniruledness.AbelianCover.ComplexCoordinateSeries
import Uniruledness.AbelianCover.LocalOneOneCurvaturePotential
import Uniruledness.AbelianCover.RadialTaylorCoefficient

/-!
# Global solvability of the first Dolbeault equation on complex affine space
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

private def exhaustRadius (k : ℕ) : ℝ := (k : ℝ) + 2

private theorem exhaustRadius_mono : Monotone exhaustRadius := by
  intro i j h
  have hR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr h
  unfold exhaustRadius
  linarith

private theorem exhaustRadius_pos (k : ℕ) : 0 < exhaustRadius k := by
  unfold exhaustRadius
  positivity

private theorem exists_mem_exhaustion {n : ℕ} (x : V n) :
    ∃ k : ℕ, x ∈ ball 0 ((k : ℝ) + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact ⟨k, mem_ball_zero_iff.mpr (hk.trans (by linarith))⟩

private theorem sum_range_differences {E : Type*} [AddCommGroup E] (u p : ℕ → E) (N : ℕ) :
    u 0 + (∑ j ∈ Finset.range N, (u (j + 1) - u j - p j)) =
      u N - ∑ j ∈ Finset.range N, p j := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
      abel

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every smooth closed Dolbeault one-form on complex affine space
admits a global smooth potential. On concentric balls we solve locally
and correct the differences by entire functions with summable errors. -/
theorem exists_dolbeaultPotential_entire {n : ℕ}
    (a : SmoothDolbeaultOneData (univ : Set (V n))) :
    ∃ u : V n → ℂ, ContDiff ℝ ∞ u ∧
      ∀ x v, antiHolomorphicFunctionDifferential u v x = a.coeff x v := by
  classical
  have hLocal (k : ℕ) := exists_dolbeaultPotentialOnBall (exhaustRadius_pos k)
    (show exhaustRadius k < exhaustRadius k + 1 by linarith)
    (a.mono (subset_univ _))
  choose w hW hAD using hLocal
  have hwSol (k : ℕ) (x : V n) (hx : x ∈ ball 0 (exhaustRadius k)) (v : V n) :
      antiHolomorphicFunctionDifferential (w k) v x = a.coeff x v := hAD k x hx v
  let d (k : ℕ) : V n → ℂ := w (k + 1) - w k
  have hd (k : ℕ) : DifferentiableOn ℂ (d k) (ball 0 (exhaustRadius k)) := by
    intro x hx
    have hx' := ball_subset_ball (exhaustRadius_mono (Nat.le_succ k)) hx
    have h₁ := ((hW (k + 1)).contDiffAt (isOpen_ball.mem_nhds hx')).differentiableAt (by simp)
    have h₀ := ((hW k).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    apply (differentiableAt_complex_of_antiHolomorphicFunctionDifferential_eq_zero (h₁.sub h₀) ?_).differentiableWithinAt
    intro v
    change antiHolomorphicFunctionDifferential (fun y => w (k + 1) y - w k y) v x = 0
    rw [antiHolomorphicFunctionDifferential_sub h₁ h₀, hwSol (k + 1) x hx', hwSol k x hx, sub_self]
  let ε (k : ℕ) := (1 / 2 : ℝ) ^ k
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεSum : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hApprox (k : ℕ) := exists_entire_approximation_on_closedBall
    (show 0 < (k : ℝ) + 1 by positivity)
    (show (k : ℝ) + 1 < exhaustRadius k by unfold exhaustRadius; linarith)
    (hd k) (hε k)
  choose p hP hBound using hApprox
  let e (k : ℕ) := d k - p k
  have hSmall {N j : ℕ} {x : V n} (hx : x ∈ ball 0 ((N : ℝ) + 1)) :
      ‖e (j + N) x‖ ≤ ε (j + N) := by
    have hN : (N : ℝ) ≤ ((j + N : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left N j)
    have hR : (N : ℝ) + 1 ≤ ((j + N : ℕ) : ℝ) + 1 := by linarith
    exact (hBound (j + N) x ((ball_subset_closedBall.trans (closedBall_subset_closedBall hR)) hx)).le
  have hTailSummable (N : ℕ) (x : V n) (hx : x ∈ ball 0 ((N : ℝ) + 1)) :
      Summable (fun j => e (j + N) x) := by
    apply Summable.of_norm
    exact ((summable_nat_add_iff N).mpr hεSum).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => hSmall hx)
  let u (x : V n) := w 0 x + ∑' k, e k x
  have hLoc (N : ℕ) :
      DifferentiableOn ℂ (fun x => ∑' j, e (j + N) x) (ball 0 ((N : ℝ) + 1)) := by
    apply differentiableOn_tsum_of_local_norm_bound isOpen_ball
    · intro j
      refine ((hd (j + N)).sub (hP (j + N)).differentiableOn).mono (ball_subset_ball ?_)
      unfold exhaustRadius
      have hN : (N : ℝ) ≤ ((j + N : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left N j)
      linarith
    · intro x hx
      obtain ⟨ρ, hρ, hρSub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
      exact ⟨ρ, hρ, hρSub, fun j => ε (j + N), (summable_nat_add_iff N).mpr hεSum,
        fun _ _ hy => hSmall (hρSub hy)⟩
  have hAt (x : V n) :
      ContDiffAt ℝ ∞ u x ∧ ∀ v, antiHolomorphicFunctionDifferential u v x = a.coeff x v := by
    obtain ⟨N, hx⟩ := exists_mem_exhaustion x
    let B := ball (0 : V n) ((N : ℝ) + 1)
    let F (y : V n) := w N y - ∑ j ∈ Finset.range N, p j y + ∑' j, e (j + N) y
    have hEq : EqOn u F B := by
      intro y hy
      have hs : Summable (fun j => e j y) :=
        (summable_nat_add_iff (f := fun j => e j y) N).mp (hTailSummable N y hy)
      change w 0 y + (∑' j, e j y) = F y
      rw [← hs.sum_add_tsum_nat_add N, ← add_assoc]
      exact congrArg (fun c => c + ∑' j, e (j + N) y)
        (sum_range_differences (fun k => w k y) (fun k => p k y) N)
    have hNear : u =ᶠ[𝓝 x] F := (isOpen_ball.eventually_mem hx).mono hEq
    have hSub : B ⊆ ball 0 (exhaustRadius N) :=
      ball_subset_ball (by change (N : ℝ) + 1 ≤ (N : ℝ) + 2; linarith)
    have hWLoc := (hW N).contDiffAt (isOpen_ball.mem_nhds (hSub hx))
    have hPoly : Differentiable ℂ (fun y => ∑ j ∈ Finset.range N, p j y) :=
      Differentiable.fun_sum (fun j _ => hP j)
    have hRest : DifferentiableOn ℂ
        (fun y => -(∑ j ∈ Finset.range N, p j y) + ∑' j, e (j + N) y) B :=
      hPoly.neg.differentiableOn.add (hLoc N)
    have hRestSmooth := (contDiffOn_real_of_complexDifferentiableOn isOpen_ball hRest).contDiffAt
      (isOpen_ball.mem_nhds hx)
    have hF : F = w N + (fun y => -(∑ j ∈ Finset.range N, p j y) + ∑' j, e (j + N) y) := by
      funext y
      simp only [F, Pi.add_apply, sub_eq_add_neg, add_assoc]
    have hFSmooth : ContDiffAt ℝ ∞ F x := by
      rw [hF]
      exact hWLoc.add hRestSmooth
    refine ⟨hFSmooth.congr_of_eventuallyEq hNear, ?_⟩
    intro v
    have hDiffEq : antiHolomorphicFunctionDifferential u v x =
        antiHolomorphicFunctionDifferential F v x := by
      unfold antiHolomorphicFunctionDifferential
      rw [hNear.fderiv_eq]
    rw [hDiffEq]
    have hS := (hRest x hx).differentiableAt (isOpen_ball.mem_nhds hx)
    rw [hF, antiHolomorphicFunctionDifferential_add (hWLoc.differentiableAt (by simp))
      (hS.restrictScalars ℝ), antiHolomorphicFunctionDifferential_eq_zero_of_differentiableAt hS,
      add_zero, hwSol N x (hSub hx)]
  exact ⟨u, contDiff_iff_contDiffAt.mpr (fun x => (hAt x).1), fun x => (hAt x).2⟩

end

end Uniruledness.AbelianCover
