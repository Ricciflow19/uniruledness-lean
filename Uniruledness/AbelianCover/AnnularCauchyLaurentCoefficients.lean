import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The annular Cauchy formula and Laurent coefficient integrals
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric Set
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem circleIntegral_sub_inv_eq_zero_of_outside
    {c w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hw : w ∉ closedBall c r) :
    (∮ z in C(c, r), (z - w)⁻¹) = 0 := by
  have hNe (z : ℂ) (hz : z ∈ closedBall c r) : z - w ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw)
  apply circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
  · exact (continuousOn_id.sub continuousOn_const).inv₀ hNe
  · intro z hz
    exact (differentiableAt_id.sub_const w).inv (hNe z (ball_subset_closedBall hz.1))

set_option maxHeartbeats 4900000 in
/-- The Cauchy formula on an annulus is the difference of the outer
and inner Cauchy integrals. -/
theorem annularCauchyIntegral_formula {f : ℂ → E} {c w : ℂ} {r R : ℝ}
    (hr : 0 < r) (hwInner : r < dist w c) (hwOuter : w ∈ ball c R)
    (hf : ∀ z ∈ closedBall c R \ ball c r, DifferentiableAt ℂ f z) :
    (∮ z in C(c, R), (z - w)⁻¹ • f z) - (∮ z in C(c, r), (z - w)⁻¹ • f z) =
      (2 * Real.pi * I : ℂ) • f w := by
  have hwR := mem_ball.mp hwOuter
  have hrR := hwInner.trans hwR
  let A := closedBall c R \ ball c r
  let G := dslope f w
  have hwA : w ∈ A := ⟨ball_subset_closedBall hwOuter, fun h => hwInner.asymm (mem_ball.mp h)⟩
  have hAopen : IsOpen (ball c R \ closedBall c r) := isOpen_ball.sdiff isClosed_closedBall
  have hwNear : A ∈ 𝓝 w :=
    mem_of_superset (hAopen.mem_nhds ⟨hwOuter, fun h => hwInner.not_ge (mem_closedBall.mp h)⟩)
      (fun _ h => ⟨ball_subset_closedBall h.1, fun h' => h.2 (ball_subset_closedBall h')⟩)
  have hfCont : ContinuousOn f A := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hGCont : ContinuousOn G A :=
    (continuousOn_dslope hwNear).mpr ⟨hfCont, hf w hwA⟩
  have hGDiff : ∀ z ∈ (ball c R \ closedBall c r) \ ({w} : Set ℂ), DifferentiableAt ℂ G z := by
    intro z hz
    apply (differentiableAt_dslope_of_ne (ne_of_mem_of_not_mem (mem_singleton w) hz.2).symm).mpr
    exact hf z ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
  have hAnnular : (∮ z in C(c, R), G z) = ∮ z in C(c, r), G z :=
    circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR.le
      (countable_singleton w) hGCont hGDiff
  have hRewrite {t : ℝ} (ht : 0 ≤ t) (hSphere : sphere c t ⊆ A) (hne : ∀ z ∈ sphere c t, z ≠ w) :
      (∮ z in C(c, t), G z) =
        (∮ z in C(c, t), (z - w)⁻¹ • f z) -
          (∮ z in C(c, t), (z - w)⁻¹ • f w) := by
    have hKernel : ContinuousOn (fun z => (z - w)⁻¹) (sphere c t) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.mpr (hne z hz)
    have h1 : CircleIntegrable (fun z => (z - w)⁻¹ • f z) c t :=
      (hKernel.smul (hfCont.mono hSphere)).circleIntegrable ht
    have h2 : CircleIntegrable (fun z => (z - w)⁻¹ • f w) c t :=
      (hKernel.smul continuousOn_const).circleIntegrable ht
    rw [← circleIntegral.integral_sub h1 h2]
    apply circleIntegral.integral_congr ht
    intro z hz
    simp only [G, dslope_of_ne f (hne z hz), slope_def_module, smul_sub]
  have hS₁ : sphere c R ⊆ A := by
    intro z hz
    refine ⟨sphere_subset_closedBall hz, ?_⟩
    intro h
    have hDist := mem_ball.mp h
    rw [mem_sphere.mp hz] at hDist
    exact hrR.asymm hDist
  have hS₂ : sphere c r ⊆ A := by
    intro z hz
    exact ⟨closedBall_subset_closedBall hrR.le (sphere_subset_closedBall hz), fun h =>
      (mem_ball.mp h).ne (mem_sphere.mp hz)⟩
  have hne₁ (z : ℂ) (hz : z ∈ sphere c R) : z ≠ w :=
    ne_of_mem_of_not_mem hz (ne_of_lt hwR)
  have hne₂ (z : ℂ) (hz : z ∈ sphere c r) : z ≠ w :=
    ne_of_mem_of_not_mem (sphere_subset_closedBall hz)
      (fun h => hwInner.not_ge (mem_closedBall.mp h))
  rw [hRewrite (hr.le.trans hrR.le) hS₁ hne₁, hRewrite hr.le hS₂ hne₂,
    circleIntegral.integral_smul_const, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_inv_of_mem_ball hwOuter,
    circleIntegral_sub_inv_eq_zero_of_outside hr.le (fun h => hwInner.not_ge (mem_closedBall.mp h)),
    zero_smul, sub_zero] at hAnnular
  exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mp hAnnular |>.trans (add_comm _ _))

/-- The Laurent coefficient of a function computed on a circle
centered at zero. -/
def annularLaurentCoefficient (f : ℂ → E) (r : ℝ) (n : ℤ) : E :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), z ^ (-n - 1) • f z

omit [CompleteSpace E] in
/-- Laurent coefficients do not depend on the integration radius
within an annulus where the function is holomorphic. -/
theorem annularLaurentCoefficient_eq_of_differentiable {f : ℂ → E} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hf : ∀ z ∈ closedBall 0 R \ ball 0 r, DifferentiableAt ℂ f z) (n : ℤ) :
    annularLaurentCoefficient f R n = annularLaurentCoefficient f r n := by
  let G := fun z => z ^ (-n - 1) • f z
  have hG (z : ℂ) (hz : z ∈ closedBall 0 R \ ball 0 r) : DifferentiableAt ℂ G z := by
    have hne : z ≠ 0 := fun h => hz.2 (h ▸ mem_ball_self hr)
    exact ((hasDerivAt_zpow (-n - 1) z (Or.inl hne)).differentiableAt).smul (hf z hz)
  have h := circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := (0 : ℂ))
    (f := G) hr hrR Set.countable_empty
    (fun z hz => (hG z hz).continuousAt.continuousWithinAt)
    (fun z hz => hG z ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩)
  exact congrArg (fun v : E => (2 * Real.pi * I : ℂ)⁻¹ • v) h

end

end Uniruledness.AbelianCover
