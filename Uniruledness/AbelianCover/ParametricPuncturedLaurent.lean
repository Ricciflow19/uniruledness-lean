import Uniruledness.AbelianCover.ComplexParametricCircleIntegral
import Uniruledness.AbelianCover.PuncturedLaurentCircle

/-!
# Laurent projections preserve joint holomorphic dependence
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric Set

noncomputable section

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def puncturedPlane : Set ℂ := {z | z ≠ 0}

set_option maxHeartbeats 5200000 in
/-- A Laurent contour transform is holomorphic in its parameters when
the integration circle lies in the domain of the family. -/
theorem differentiableAt_laurentContourTransform_of_circle_subset
    {B : Set H} {W S : Set ℂ} (hB : IsOpen B) (hW : IsOpen W) {p : H × ℂ}
    (hp : p ∈ B ×ˢ W) {f : H × ℂ → E}
    (hf : DifferentiableOn ℂ f (B ×ˢ S))
    (hfSmooth : ContDiffOn ℝ 1 f (B ×ˢ S))
    {r : ℝ} (hr : 0 < r) (hCircle : sphere 0 r ⊆ S) {k : ℂ → ℂ → ℂ}
    (hkSmooth : ContDiffOn ℝ 1 k.uncurry (W ×ˢ sphere 0 r))
    (hk : ∀ z ∈ sphere (0 : ℂ) r, DifferentiableOn ℂ (fun w => k w z) W) :
    DifferentiableAt ℂ (fun q : H × ℂ =>
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), k q.2 z • f (q.1, z)) p := by
  let F (q : H × ℂ) (z : ℂ) := k q.2 z • f (q.1, z)
  have hSmooth : ContDiffOn ℝ 1 F.uncurry ((B ×ˢ W) ×ˢ sphere 0 r) := by
    have hFirst : ContDiff ℝ 1 (fun q : (H × ℂ) × ℂ => (q.1.1, q.2)) :=
      (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
    have hSecond : ContDiff ℝ 1 (fun q : (H × ℂ) × ℂ => (q.1.2, q.2)) :=
      (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
    have hMapFirst : MapsTo (fun q : (H × ℂ) × ℂ => (q.1.1, q.2))
        ((B ×ˢ W) ×ˢ sphere 0 r) (B ×ˢ S) :=
      fun _ hq => ⟨hq.1.1, hCircle hq.2⟩
    have hMapSecond : MapsTo (fun q : (H × ℂ) × ℂ => (q.1.2, q.2))
        ((B ×ˢ W) ×ˢ sphere 0 r) (W ×ˢ sphere 0 r) :=
      fun _ hq => ⟨hq.1.2, hq.2⟩
    exact (hkSmooth.comp hSecond.contDiffOn hMapSecond).smul
      (hfSmooth.comp hFirst.contDiffOn hMapFirst)
  have hDiff (z : ℂ) (hz : z ∈ sphere 0 r) :
      DifferentiableOn ℂ (fun q => F q z) (B ×ˢ W) := by
    intro q hq
    have hk' := (hk z hz q.2 hq.2).differentiableAt (hW.mem_nhds hq.2)
    have hf' : DifferentiableOn ℂ (fun y : H × ℂ => f (y.1, z)) (B ×ˢ W) :=
      hf.comp ((differentiable_fst.prodMk (differentiable_const z)).differentiableOn)
        (fun _ hy => ⟨hy.1, hCircle hz⟩)
    exact (hk'.comp q differentiableAt_snd).differentiableWithinAt.smul (hf' q hq)
  exact (differentiableAt_complex_parametric_circleIntegral (hB.prod hW) hp hr.le
    (fun _ h => h) hSmooth hDiff).const_smul _

private theorem differentiableAt_laurentContourTransform
    {B : Set H} {W : Set ℂ} (hB : IsOpen B) (hW : IsOpen W) {p : H × ℂ}
    (hp : p ∈ B ×ˢ W) {f : H × ℂ → E}
    (hf : DifferentiableOn ℂ f (B ×ˢ puncturedPlane))
    (hfSmooth : ContDiffOn ℝ 1 f (B ×ˢ puncturedPlane))
    {r : ℝ} (hr : 0 < r) {k : ℂ → ℂ → ℂ}
    (hkSmooth : ContDiffOn ℝ 1 k.uncurry (W ×ˢ sphere 0 r))
    (hk : ∀ z ∈ sphere (0 : ℂ) r, DifferentiableOn ℂ (fun w => k w z) W) :
    DifferentiableAt ℂ (fun q : H × ℂ =>
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), k q.2 z • f (q.1, z)) p := by
  refine differentiableAt_laurentContourTransform_of_circle_subset hB hW hp hf hfSmooth hr ?_ hkSmooth hk
  intro z hz he
  subst z
  have hEq : (0 : ℝ) = r := by simpa using mem_sphere_iff_norm.mp hz
  exact hr.ne' hEq.symm

set_option maxHeartbeats 4600000 in
/-- The nonnegative Laurent projection is jointly holomorphic in the
original coordinate and all holomorphic parameters. -/
theorem parametricPuncturedLaurentPositive_differentiableOn
    {B : Set H} (hB : IsOpen B) {f : H × ℂ → E}
    (hf : DifferentiableOn ℂ f (B ×ˢ {z : ℂ | z ≠ 0}))
    (hfSmooth : ContDiffOn ℝ 1 f (B ×ˢ {z : ℂ | z ≠ 0})) :
    DifferentiableOn ℂ (fun p : H × ℂ => puncturedLaurentPositive (fun z => f (p.1, z)) p.2)
      (B ×ˢ univ) := by
  intro p hp
  let R := ‖p.2‖ + 1
  let W := ball (0 : ℂ) R
  let k (w z : ℂ) := (z - w)⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  have hpW : p.2 ∈ W := by
    simpa only [W, mem_ball_iff_norm, sub_zero, R] using lt_add_of_pos_right ‖p.2‖ zero_lt_one
  have hNe {w z : ℂ} (hw : w ∈ W) (hz : z ∈ sphere 0 R) : z - w ≠ 0 := by
    intro he
    have hLt := mem_ball.mp hw
    rw [← sub_eq_zero.mp he, mem_sphere.mp hz] at hLt
    exact (lt_irrefl R) hLt
  have hK1 : ContDiffOn ℝ 1 k.uncurry (W ×ˢ sphere 0 R) := by
    intro q hq
    have hInv : ContDiffAt ℝ 1 (Inv.inv : ℂ → ℂ) _ :=
      ((analyticAt_inv (𝕜 := ℂ) (hNe hq.1 hq.2)).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact hInv.comp_contDiffWithinAt q (contDiff_snd.sub contDiff_fst).contDiffWithinAt
  have hK2 (z : ℂ) (hz : z ∈ sphere 0 R) : DifferentiableOn ℂ (fun w => k w z) W := by
    intro w hw
    have h := (analyticAt_inv (𝕜 := ℂ) (hNe hw hz)).differentiableAt
    exact (h.comp w ((differentiableAt_const z).sub differentiableAt_id)).differentiableWithinAt
  have hAt := differentiableAt_laurentContourTransform hB isOpen_ball ⟨hp.1, hpW⟩ hf hfSmooth hR hK1 hK2
  apply DifferentiableAt.differentiableWithinAt
  apply hAt.congr_of_eventuallyEq
  filter_upwards [(hB.prod isOpen_ball).mem_nhds (show p ∈ B ×ˢ W from ⟨hp.1, hpW⟩)] with q hq
  have hOpen : IsOpen (B ×ˢ puncturedPlane) :=
    hB.prod (isClosed_singleton (X := ℂ) (x := 0)).isOpen_compl
  have hSlice (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (fun t => f (q.1, t)) z :=
    ((hf (q.1, z) ⟨hq.1, hz⟩).differentiableAt (hOpen.mem_nhds ⟨hq.1, hz⟩)).comp z
      ((differentiableAt_const q.1).prodMk differentiableAt_id)
  exact (puncturedLaurentPositive_eq_circleIntegral hSlice
    (by simpa only [W, mem_ball_iff_norm, sub_zero] using hq.2))

set_option maxHeartbeats 4900000 in
/-- The negative Laurent projection is jointly holomorphic in its
inverse coordinate and all holomorphic parameters. -/
theorem parametricPuncturedLaurentNegative_differentiableOn
    {B : Set H} (hB : IsOpen B) {f : H × ℂ → E}
    (hf : DifferentiableOn ℂ f (B ×ˢ {z : ℂ | z ≠ 0}))
    (hfSmooth : ContDiffOn ℝ 1 f (B ×ˢ {z : ℂ | z ≠ 0})) :
    DifferentiableOn ℂ (fun p : H × ℂ => puncturedLaurentNegative (fun z => f (p.1, z)) p.2)
      (B ×ˢ univ) := by
  intro p hp
  let r := (‖p.2‖ + 1)⁻¹
  let W : Set ℂ := {w | r * ‖w‖ < 1}
  let k (w z : ℂ) := -(w * (z * w - 1)⁻¹)
  have hr : 0 < r := by dsimp [r]; positivity
  have hW : IsOpen W := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hpW : p.2 ∈ W := by
    change (‖p.2‖ + 1)⁻¹ * ‖p.2‖ < 1
    rw [mul_comm, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  have hNe {w z : ℂ} (hw : w ∈ W) (hz : z ∈ sphere 0 r) : z * w - 1 ≠ 0 := by
    intro he
    have hNorm : ‖z‖ = r := by simpa only [sub_zero] using mem_sphere_iff_norm.mp hz
    have hEq := congrArg norm (sub_eq_zero.mp he)
    rw [norm_mul, hNorm, norm_one] at hEq
    exact hw.ne hEq
  have hK1 : ContDiffOn ℝ 1 k.uncurry (W ×ˢ sphere 0 r) := by
    intro q hq
    have hInv : ContDiffAt ℝ 1 (Inv.inv : ℂ → ℂ) _ :=
      ((analyticAt_inv (𝕜 := ℂ) (hNe hq.1 hq.2)).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (contDiff_fst.contDiffWithinAt.mul (hInv.comp_contDiffWithinAt q
      ((contDiff_snd.mul contDiff_fst).sub contDiff_const).contDiffWithinAt)).neg
  have hK2 (z : ℂ) (hz : z ∈ sphere 0 r) : DifferentiableOn ℂ (fun w => k w z) W := by
    intro w hw
    have hInv := (analyticAt_inv (𝕜 := ℂ) (hNe hw hz)).differentiableAt
    have hSub : DifferentiableAt ℂ (fun v : ℂ => z * v - 1) w := by fun_prop
    exact (differentiableAt_id.mul (hInv.comp w hSub)).neg.differentiableWithinAt
  have hAt := differentiableAt_laurentContourTransform hB hW ⟨hp.1, hpW⟩ hf hfSmooth hr hK1 hK2
  apply DifferentiableAt.differentiableWithinAt
  apply hAt.congr_of_eventuallyEq
  filter_upwards [(hB.prod hW).mem_nhds (show p ∈ B ×ˢ W from ⟨hp.1, hpW⟩)] with q hq
  have hOpen : IsOpen (B ×ˢ puncturedPlane) :=
    hB.prod (isClosed_singleton (X := ℂ) (x := 0)).isOpen_compl
  have hSlice (z : ℂ) (hz : z ≠ 0) : DifferentiableAt ℂ (fun t => f (q.1, t)) z :=
    ((hf (q.1, z) ⟨hq.1, hz⟩).differentiableAt (hOpen.mem_nhds ⟨hq.1, hz⟩)).comp z
      ((differentiableAt_const q.1).prodMk differentiableAt_id)
  exact puncturedLaurentNegative_eq_circleIntegral hSlice hr hq.2

end

end Uniruledness.AbelianCover
