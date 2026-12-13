import Uniruledness.AbelianCover.CubicCauchyKernel

/-!
# Holomorphic descent through a branched cubic coordinate
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set
open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The contour formula for the descended coefficient of a cubic
character of weight `a`. -/
def cubicCauchyDescent (a : Fin 3) (f : ℂ → E) (R : ℝ) (v : ℂ) : E :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, R), (z ^ (2 - (a : ℕ)) * (z ^ 3 - v)⁻¹) • f z

set_option maxHeartbeats 6200000 in
/-- A holomorphic function transforming by weight `a` on the cubic
orbits recovers from the descended coefficient by multiplying by the
corresponding coordinate power, including at the branch point. -/
theorem cubicCauchyDescent_factor {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : Fin 3)
    {f : ℂ → E} {R : ℝ} (hf : DifferentiableOn ℂ f (closedBall 0 R))
    {w : ℂ} (hw : w ∈ ball 0 R)
    (hWeight : ∀ j : Fin 3, f (ξ ^ (j : ℕ) * w) = ξ ^ ((j : ℕ) * (a : ℕ)) • f w) :
    w ^ (a : ℕ) • cubicCauchyDescent a f R (w ^ 3) = f w := by
  let c : ℂ := 2 * Real.pi * I
  let t (j : Fin 3) := ξ ^ (j : ℕ) * w
  let χ (j : Fin 3) := ξ ^ ((j : ℕ) * (3 - (a : ℕ)))
  let k (z : ℂ) := z ^ (2 - (a : ℕ)) * (z ^ 3 - w ^ 3)⁻¹
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp hw)
  have hξNorm := norm_eq_one_of_pow_eq_one hξ.pow_eq_one (by decide)
  have htNorm (j : Fin 3) : ‖t j‖ = ‖w‖ := by
    simp only [t, norm_mul, norm_pow, hξNorm, one_pow, one_mul]
  have ht (j : Fin 3) : t j ∈ ball 0 R := by
    simpa only [mem_ball_iff_norm, sub_zero, htNorm] using hw
  have hNe (z : ℂ) (hz : z ∈ sphere 0 R) : z ^ 3 ≠ w ^ 3 := by
    intro he
    have h := congrArg norm he
    rw [norm_pow, norm_pow] at h
    have hn := (pow_left_inj₀ (norm_nonneg z) (norm_nonneg w) (by decide)).mp h
    exact (mem_ball.mp hw).ne (by simpa only [dist_zero_right, hn] using mem_sphere.mp hz)
  have hIntegrand (z : ℂ) (hz : z ∈ sphere 0 R) :
      ((3 : ℂ) * w ^ (a : ℕ)) • (k z • f z) =
        ∑ j : Fin 3, χ j • ((z - t j)⁻¹ • f z) := by
    rw [smul_smul, ← cubicCauchyKernel_average hξ a (hNe z hz), Finset.sum_smul]
    simp only [t, χ, smul_smul]
  have hIntegrable (j : Fin 3) :
      CircleIntegrable (fun z => χ j • ((z - t j)⁻¹ • f z)) 0 R := by
    apply ContinuousOn.circleIntegrable hR.le
    have hc : ContinuousOn (fun z : ℂ => (z - t j)⁻¹) (sphere 0 R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => by
        intro h
        have he : z = t j := sub_eq_zero.mp h
        exact (mem_ball.mp (ht j)).ne (he ▸ mem_sphere.mp hz)
    exact (hc.smul (hf.continuousOn.mono sphere_subset_closedBall)).const_smul _
  have hIntegral :
      ((3 : ℂ) * w ^ (a : ℕ)) • (∮ z in C(0, R), k z • f z) =
        ∑ j : Fin 3, χ j • (∮ z in C(0, R), (z - t j)⁻¹ • f z) := by
    rw [← circleIntegral.integral_smul, circleIntegral.integral_congr hR.le hIntegrand,
      circleIntegral.integral_fun_sum (fun j _ => hIntegrable j)]
    simp_rw [circleIntegral.integral_smul]
  have hTerm (j : Fin 3) : χ j • f (t j) = f w := by
    change χ j • f (ξ ^ (j : ℕ) * w) = f w
    rw [hWeight, smul_smul]
    have ha : (a : ℕ) ≤ 3 := by omega
    change (ξ ^ ((j : ℕ) * (3 - (a : ℕ))) * ξ ^ ((j : ℕ) * (a : ℕ))) • f w = f w
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel ha, Nat.mul_comm (j : ℕ) 3,
      pow_mul, hξ.pow_eq_one, one_pow, one_smul]
  have hThree : (3 : ℂ) • (w ^ (a : ℕ) • cubicCauchyDescent a f R (w ^ 3)) =
      (3 : ℂ) • f w := by
    change (3 : ℂ) • (w ^ (a : ℕ) • (c⁻¹ • (∮ z in C(0, R), k z • f z))) = _
    rw [smul_smul, smul_comm _ c⁻¹, hIntegral, Finset.smul_sum]
    simp_rw [smul_comm c⁻¹ (χ _)]
    have hCauchy (j : Fin 3) :
        c⁻¹ • (∮ z in C(0, R), (z - t j)⁻¹ • f z) = f (t j) :=
      (hf.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
        (ht j)
    simp_rw [hCauchy, hTerm]
    norm_num
    exact (Nat.cast_smul_eq_nsmul ℂ 3 (f w)).symm
  exact smul_right_injective (M := E) (by norm_num : (3 : ℂ) ≠ 0) hThree

end

end Uniruledness.AbelianCover
