import Uniruledness.AbelianCover.ComplexParametricCircleIntegral
import Uniruledness.AbelianCover.CubicCauchyDescent

/-!
# Joint holomorphicity of coefficients descended through a cubic branch
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 5100000 in
/-- The coefficient given by the weighted cubic Cauchy kernel is
holomorphic jointly in the cubic coordinate and the other parameters. -/
theorem cubicCauchyDescent_differentiableOn
    (a : Fin 3) {B : Set H} (hB : IsOpen B) {R : ℝ} (hR : 0 < R)
    {f : H × ℂ → E} (hf : DifferentiableOn ℂ f (B ×ˢ closedBall 0 R))
    (hfSmooth : ContDiffOn ℝ 1 f (B ×ˢ closedBall 0 R)) :
    DifferentiableOn ℂ (fun p : H × ℂ => cubicCauchyDescent a (fun z => f (p.1, z)) R p.2)
      (B ×ˢ ball 0 (R ^ 3)) := by
  let W : Set ℂ := ball 0 (R ^ 3)
  let k (v z : ℂ) := z ^ (2 - (a : ℕ)) * (z ^ 3 - v)⁻¹
  let F (q : H × ℂ) (z : ℂ) := k q.2 z • f (q.1, z)
  have hNe {v z : ℂ} (hv : v ∈ W) (hz : z ∈ sphere 0 R) : z ^ 3 - v ≠ 0 := by
    intro he
    have hv' : ‖v‖ < R ^ 3 := by simpa only [W, mem_ball_iff_norm, sub_zero] using hv
    have hz' : ‖z‖ = R := by simpa only [sub_zero] using mem_sphere_iff_norm.mp hz
    have h := congrArg norm (sub_eq_zero.mp he)
    rw [norm_pow, hz'] at h
    exact hv'.ne h.symm
  have hKSmooth : ContDiffOn ℝ 1 k.uncurry (W ×ˢ sphere 0 R) := by
    intro q hq
    have hInv : ContDiffAt ℝ 1 (Inv.inv : ℂ → ℂ) _ :=
      ((analyticAt_inv (𝕜 := ℂ) (hNe hq.1 hq.2)).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (contDiff_snd.pow _).contDiffWithinAt.mul
      (hInv.comp_contDiffWithinAt q ((contDiff_snd.pow 3).sub contDiff_fst).contDiffWithinAt)
  have hSmooth : ContDiffOn ℝ 1 F.uncurry ((B ×ˢ W) ×ˢ sphere 0 R) := by
    have hFirst : ContDiff ℝ 1 (fun q : (H × ℂ) × ℂ => (q.1.1, q.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    have hSecond : ContDiff ℝ 1 (fun q : (H × ℂ) × ℂ => (q.1.2, q.2)) :=
      (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
    have hMapFirst : MapsTo (fun q : (H × ℂ) × ℂ => (q.1.1, q.2))
        ((B ×ˢ W) ×ˢ sphere 0 R) (B ×ˢ closedBall 0 R) :=
      fun _ hq => ⟨hq.1.1, sphere_subset_closedBall hq.2⟩
    have hMapSecond : MapsTo (fun q : (H × ℂ) × ℂ => (q.1.2, q.2))
        ((B ×ˢ W) ×ˢ sphere 0 R) (W ×ˢ sphere 0 R) :=
      fun _ hq => ⟨hq.1.2, hq.2⟩
    exact (hKSmooth.comp hSecond.contDiffOn hMapSecond).smul
      (hfSmooth.comp hFirst.contDiffOn hMapFirst)
  have hDiff (z : ℂ) (hz : z ∈ sphere 0 R) :
      DifferentiableOn ℂ (fun q => F q z) (B ×ˢ W) := by
    have hf' : DifferentiableOn ℂ (fun q : H × ℂ => f (q.1, z)) (B ×ˢ W) :=
      hf.comp ((differentiable_fst.prodMk (differentiable_const z)).differentiableOn)
        (fun _ hq => ⟨hq.1, sphere_subset_closedBall hz⟩)
    apply DifferentiableOn.smul _ hf'
    intro q hq
    have hInv := (analyticAt_inv (𝕜 := ℂ) (hNe hq.2 hz)).differentiableAt
    exact ((hInv.comp q ((differentiableAt_const (z ^ 3)).sub differentiableAt_snd)).const_mul
      (z ^ (2 - (a : ℕ)))).differentiableWithinAt
  intro p hp
  exact ((differentiableAt_complex_parametric_circleIntegral (hB.prod isOpen_ball) hp hR.le
    (fun _ hz => hz) hSmooth hDiff).const_smul _).differentiableWithinAt

end

end Uniruledness.AbelianCover
