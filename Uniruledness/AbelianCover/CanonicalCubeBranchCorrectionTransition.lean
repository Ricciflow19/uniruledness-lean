import Uniruledness.AbelianCover.HolomorphicBranchJacobianFactor

/-!
# Compatibility of holomorphic branch corrections on chart overlaps
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ

private theorem branchCorrection_overlap_algebra {p q t w u v k a b : ℂ} (hb : b ≠ 0)
    (hD : q * t = w * p) (hp : p ^ 3 = u * a ^ 2) (hq : q ^ 3 = v * b ^ 2)
    (hB : a = k ^ 4 * b) :
    v * t ^ 3 = w ^ 3 * k ^ 8 * u := by
  have hCube := congrArg (fun v : ℂ => v ^ 3) hD
  simp only [mul_pow] at hCube
  rw [hp, hq, hB, mul_pow, ← pow_mul] at hCube
  norm_num at hCube
  apply mul_right_cancel₀ (pow_ne_zero 2 hb)
  linear_combination hCube

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local branch correction factors obey the canonical cube
transition across ramification points by continuity from the
unramified points of the overlap. -/
theorem canonicalCubeBranchCorrection_overlap
    {P Q T S : V → V} {u v k b₁ b₂ : V → ℂ} {D : Set V} {x : V}
    (hD : x ∈ closure D)
    (hP : AnalyticAt ℂ P x) (hQ : AnalyticAt ℂ Q (T x))
    (hT : AnalyticAt ℂ T x) (hS : AnalyticAt ℂ S (P x))
    (hu : ContinuousAt u x) (hv : ContinuousAt v (T x)) (hk : ContinuousAt k x)
    (hMap : Q ∘ T =ᶠ[𝓝 x] S ∘ P)
    (h₁ : ∀ᶠ y in 𝓝[D] x, (complexChartTransitionMatrix P y).det ^ 3 = u y * b₁ y ^ 2)
    (h₂ : ∀ᶠ y in 𝓝[D] x, (complexChartTransitionMatrix Q (T y)).det ^ 3 = v (T y) * b₂ y ^ 2)
    (hB : ∀ᶠ y in 𝓝[D] x, b₁ y = k y ^ 4 * b₂ y ∧ b₂ y ≠ 0) :
    v (T x) * (complexChartTransitionMatrix T x).det ^ 3 =
      (complexChartTransitionMatrix S (P x)).det ^ 3 * k x ^ 8 * u x := by
  haveI : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp hD
  let f (y : V) := v (T y) * (complexChartTransitionMatrix T y).det ^ 3
  let g (y : V) := (complexChartTransitionMatrix S (P y)).det ^ 3 * k y ^ 8 * u y
  have hDetT := (complexChartTransitionMatrix_det_analyticAt hT).continuousAt
  have hDetS := (complexChartTransitionMatrix_det_analyticAt hS).continuousAt
  have hf : ContinuousAt f x := (hv.comp hT.continuousAt).mul (hDetT.pow 3)
  have hg : ContinuousAt g x := (((hDetS.comp hP.continuousAt).pow 3).mul (hk.pow 8)).mul hu
  have hChain : ∀ᶠ y in 𝓝 x, (complexChartTransitionMatrix Q (T y)).det *
      (complexChartTransitionMatrix T y).det = (complexChartTransitionMatrix S (P y)).det *
        (complexChartTransitionMatrix P y).det := by
    filter_upwards [hMap.fderiv (𝕜 := ℂ), hT.eventually_analyticAt, hP.eventually_analyticAt,
      hT.continuousAt.eventually hQ.eventually_analyticAt, hP.continuousAt.eventually hS.eventually_analyticAt]
      with y hEq hTy hPy hQy hSy
    rw [← complexChartTransitionMatrix_det_comp hQy.differentiableAt hTy.differentiableAt,
      ← complexChartTransitionMatrix_det_comp hSy.differentiableAt hPy.differentiableAt,
      complexChartTransitionMatrix_det_eq_fderiv_det, complexChartTransitionMatrix_det_eq_fderiv_det, hEq]
  have hNear : f =ᶠ[𝓝[D] x] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hChain, h₁, h₂, hB] with y hDy h1y h2y hBy
    exact branchCorrection_overlap_algebra hBy.2 hDy h1y h2y hBy.1
  exact tendsto_nhds_unique_of_eventuallyEq hf.continuousWithinAt hg.continuousWithinAt hNear

/-- The cleared transition identity is the change-of-frame identity
for the canonical cube and the branch-corrected base cocycle. -/
theorem canonicalCubeBranchCorrection_changeFrame {t s k u v : ℂ}
    (ht : t ≠ 0) (hs : s ≠ 0) (hk : k ≠ 0)
    (h : v * t ^ 3 = s ^ 3 * k ^ 8 * u) :
    t⁻¹ ^ 3 * u = v * (s⁻¹ ^ 3 * k⁻¹ ^ 8) := by
  field_simp [ht, hs, hk]
  linear_combination -h

end

end Uniruledness.AbelianCover
