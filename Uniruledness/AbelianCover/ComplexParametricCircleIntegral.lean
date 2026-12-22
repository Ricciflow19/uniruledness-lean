import Mathlib.Analysis.Complex.CauchyIntegral
import Uniruledness.AbelianCover.ComplexParametricIntervalIntegral

/-!
# Holomorphic dependence of circle integrals
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 4400000 in
/-- A circle integral of a jointly real smooth integrand is
holomorphic in every parameter on which the integrand depends holomorphically. -/
theorem differentiableAt_complex_parametric_circleIntegral
    {F : H → ℂ → E} {U : Set H} (hU : IsOpen U) {x : H} (hx : x ∈ U)
    {V : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hV : sphere c r ⊆ V)
    (hSmooth : ContDiffOn ℝ 1 F.uncurry (U ×ˢ V))
    (hDiff : ∀ z ∈ sphere c r, DifferentiableOn ℂ (fun y => F y z) U) :
    DifferentiableAt ℂ (fun y => ∮ z in C(c, r), F y z) x := by
  let arc := circleMap c r
  let G (y : H) (t : ℝ) := deriv arc t • F y (arc t)
  have hArc (t : ℝ) : arc t ∈ sphere c r := circleMap_mem_sphere _ hr _
  have hMap : MapsTo (fun p : H × ℝ => (p.1, arc p.2)) (U ×ˢ (univ : Set ℝ)) (U ×ˢ V) :=
    fun p hp => ⟨hp.1, hV (hArc p.2)⟩
  have hA : ContDiff ℝ 1 (fun p : H × ℝ => (p.1, arc p.2)) :=
    contDiff_fst.prodMk ((contDiff_circleMap _ _).comp contDiff_snd)
  have hDensity : ContDiff ℝ 1 (fun p : H × ℝ => deriv arc p.2) := by
    simp only [arc, deriv_circleMap]
    exact ((contDiff_circleMap 0 r).comp contDiff_snd).mul contDiff_const
  have hG : ContDiffOn ℝ 1 G.uncurry (U ×ˢ (univ : Set ℝ)) :=
    hDensity.contDiffOn.smul (hSmooth.comp hA.contDiffOn hMap)
  have hGD (t : ℝ) : DifferentiableOn ℂ (fun y => G y t) U :=
    (hDiff _ (hArc t)).const_smul _
  simpa only [G, arc, circleIntegral] using
    differentiableAt_complex_parametric_intervalIntegral hU hx Real.two_pi_pos.le hG
      (fun t _ => hGD t)

end

end Uniruledness.AbelianCover
