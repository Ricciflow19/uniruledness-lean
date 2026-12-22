import Uniruledness.AbelianCover.ParametricPuncturedLaurent

/-!
# Holomorphic division by one coordinate, with parameters
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A holomorphic family minus its value at the zero coordinate is
divisible by that coordinate with a jointly holomorphic quotient. -/
theorem exists_holomorphic_coordinate_quotient {B : Set H} (hB : IsOpen B)
    {R : ℝ} (hR : 0 < R) {f : H × ℂ → E}
    (hf : DifferentiableOn ℂ f (B ×ˢ closedBall 0 R))
    (hfSmooth : ContDiffOn ℝ 1 f (B ×ˢ closedBall 0 R)) :
    ∃ g : H × ℂ → E, DifferentiableOn ℂ g (B ×ˢ ball 0 R) ∧
      ∀ p ∈ B ×ˢ ball 0 R, p.2 • g p = f p - f (p.1, 0) := by
  let k (w z : ℂ) := z⁻¹ * (z - w)⁻¹
  let c : ℂ := 2 * Real.pi * I
  let g (p : H × ℂ) := c⁻¹ • ∮ z in C(0, R), k p.2 z • f (p.1, z)
  have hn {z : ℂ} (hz : z ∈ sphere 0 R) : z ≠ 0 := by
    intro he
    subst z
    have h : (0 : ℝ) = R := by simpa using mem_sphere_iff_norm.mp hz
    exact hR.ne' h.symm
  have hNe {w z : ℂ} (hw : w ∈ ball 0 R) (hz : z ∈ sphere 0 R) : z - w ≠ 0 := by
    intro he
    have hLt := mem_ball.mp hw
    rw [← sub_eq_zero.mp he, mem_sphere.mp hz] at hLt
    exact (lt_irrefl R) hLt
  have hKSmooth : ContDiffOn ℝ 1 k.uncurry (ball 0 R ×ˢ sphere 0 R) := by
    intro q hq
    have hInv₁ : ContDiffAt ℝ 1 (Inv.inv : ℂ → ℂ) q.2 :=
      ((analyticAt_inv (𝕜 := ℂ) (hn hq.2)).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hInv₂ : ContDiffAt ℝ 1 (Inv.inv : ℂ → ℂ) (q.2 - q.1) :=
      ((analyticAt_inv (𝕜 := ℂ) (hNe hq.1 hq.2)).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (hInv₁.comp_contDiffWithinAt q contDiff_snd.contDiffWithinAt).mul
      (hInv₂.comp_contDiffWithinAt q (contDiff_snd.sub contDiff_fst).contDiffWithinAt)
  have hK (z : ℂ) (hz : z ∈ sphere 0 R) :
      DifferentiableOn ℂ (fun w => k w z) (ball 0 R) := by
    intro w hw
    have h := (analyticAt_inv (𝕜 := ℂ) (hNe hw hz)).differentiableAt
    exact ((h.comp w ((differentiableAt_const z).sub differentiableAt_id)).const_mul z⁻¹).differentiableWithinAt
  refine ⟨g, ?_, ?_⟩
  · intro p hp
    exact (differentiableAt_laurentContourTransform_of_circle_subset hB isOpen_ball hp hf hfSmooth hR
      sphere_subset_closedBall hKSmooth hK).differentiableWithinAt
  · intro p hp
    let h (z : ℂ) := f (p.1, z)
    have hD : DifferentiableOn ℂ h (closedBall 0 R) :=
      hf.comp ((differentiable_const p.1).prodMk differentiable_id).differentiableOn
        (fun _ hz => ⟨hp.1, hz⟩)
    have hC := (hD.mono closure_ball_subset_closedBall).diffContOnCl
    have hp₀ : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
    have h₁ : c⁻¹ • (∮ z in C(0, R), (z - p.2)⁻¹ • h z) = h p.2 :=
      hC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hp.2
    have h₀ : c⁻¹ • (∮ z in C(0, R), z⁻¹ • h z) = h 0 := by
      simpa only [sub_zero] using hC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hp₀
    have hInt (w : ℂ) (hw : w ∈ ball 0 R) :
        CircleIntegrable (fun z => (z - w)⁻¹ • h z) 0 R := by
      apply ContinuousOn.circleIntegrable hR.le
      exact ((continuous_id.sub continuous_const).continuousOn.inv₀ (fun _ hz => hNe hw hz)).smul
        (hD.continuousOn.mono sphere_subset_closedBall)
    have hInt₀ : CircleIntegrable (fun z => z⁻¹ • h z) 0 R := by
      simpa only [sub_zero] using hInt 0 hp₀
    have hKernel (z : ℂ) (hz : z ∈ sphere 0 R) :
        p.2 * k p.2 z = (z - p.2)⁻¹ - z⁻¹ := by
      dsimp [k]
      field_simp [hn hz, hNe hp.2 hz]
      ring
    change p.2 • (c⁻¹ • ∮ z in C(0, R), k p.2 z • h z) = h p.2 - h 0
    rw [smul_comm p.2 c⁻¹, ← circleIntegral.integral_smul]
    have hEq : (∮ z in C(0, R), p.2 • k p.2 z • h z) =
        (∮ z in C(0, R), (z - p.2)⁻¹ • h z - z⁻¹ • h z) := by
      apply circleIntegral.integral_congr hR.le
      intro z hz
      change p.2 • (k p.2 z • h z) = (z - p.2)⁻¹ • h z - z⁻¹ • h z
      rw [smul_smul, hKernel z hz, sub_smul]
    rw [hEq, circleIntegral.integral_sub (hInt p.2 hp.2) hInt₀, smul_sub, h₁, h₀]

end

end Uniruledness.AbelianCover
