import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Uniruledness.AbelianCover.PlaneCauchyTransformWithParameter

/-!
# A local solution in one coordinate preserving holomorphic parameters
-/

namespace Uniruledness.AbelianCover

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedSpace ℂ P] [IsScalarTower ℝ ℂ P]

theorem antiDifferential_left_slice {f : P × ℂ → ℂ} {p : P} {z : ℂ}
    (hf : DifferentiableAt ℝ f (p, z)) (v : P) :
    antiHolomorphicFunctionDifferential (fun w => f (w, z)) v p =
      antiHolomorphicFunctionDifferential f (v, 0) (p, z) := by
  have h := (hf.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p z)).fderiv
  change fderiv ℝ (fun w => f (w, z)) p = _ at h
  unfold antiHolomorphicFunctionDifferential
  change fderiv ℝ (fun w => f (w, z)) p v + I * fderiv ℝ (fun w => f (w, z)) p (I • v) = _
  rw [h]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Prod.smul_mk]

theorem antiDifferential_right_slice {f : P × ℂ → ℂ} {p : P} {z : ℂ}
    (hf : DifferentiableAt ℝ f (p, z)) :
    antiHolomorphicFunctionDifferential (fun w => f (p, w)) 1 z =
      antiHolomorphicFunctionDifferential f (0, 1) (p, z) := by
  have h := (hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) p z)).fderiv
  change fderiv ℝ (fun w => f (p, w)) z = _ at h
  unfold antiHolomorphicFunctionDifferential
  change fderiv ℝ (fun w => f (p, w)) z 1 + I * fderiv ℝ (fun w => f (p, w)) z (I • (1 : ℂ)) = _
  rw [h]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Prod.smul_mk]

private theorem antiDifferential_const_mul {f : P → ℂ} {p : P}
    (hf : DifferentiableAt ℝ f p) (v : P) (a : ℂ) :
    antiHolomorphicFunctionDifferential (fun w => a * f w) v p =
      a * antiHolomorphicFunctionDifferential f v p := by
  have h : fderiv ℝ (fun w => a * f w) p = a • fderiv ℝ f p :=
    (hf.hasFDerivAt.const_smul a).fderiv
  unfold antiHolomorphicFunctionDifferential
  rw [h]
  simp only [smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compactly supported smooth cutoff solves the Dolbeault equation
on its unit locus in the plane variable. The solution preserves
antiholomorphic derivative vanishing in the other variables. -/
theorem exists_localPlaneDolbeaultSolution_of_cutoff {s : Set P} (hs : IsOpen s)
    {U V K : Set ℂ} (hV : IsOpen V) (hK : IsCompact K) (hKR : K ⊆ V)
    (b : ℂ → ℝ) (hB : ContDiff ℝ ∞ b)
    (hBone : ∀ z ∈ U, b z = 1) (hBzero : ∀ z ∉ K, b z = 0)
    {a : P × ℂ → ℂ} (ha : ContDiffOn ℝ ∞ a (s ×ˢ V)) :
    ∃ u : P × ℂ → ℂ,
      ContDiffOn ℝ ∞ u (s ×ˢ univ) ∧
      (∀ q ∈ s ×ˢ U, antiHolomorphicFunctionDifferential u (0, 1) q = a q) ∧
      (∀ v : P,
        (∀ q ∈ s ×ˢ V, antiHolomorphicFunctionDifferential a (v, 0) q = 0) →
          ∀ q ∈ s ×ˢ univ, antiHolomorphicFunctionDifferential u (v, 0) q = 0) := by
  let g (p : P) (z : ℂ) := (b z : ℂ) * a (p, z)
  let u := planeCauchyTransformFamily g
  have hSupp (p : P) (z : ℂ) (_ : p ∈ s) (hz : z ∉ K) : g p z = 0 := by
    simp [g, hBzero z hz]
  have hg : ContDiffOn ℝ ∞ (Function.uncurry g) (s ×ˢ univ) := by
    intro q hq
    apply ContDiffAt.contDiffWithinAt
    by_cases h : q.2 ∈ V
    · have hq' : q ∈ s ×ˢ V := ⟨hq.1, h⟩
      have hB : ContDiff ℝ ∞ (fun q : P × ℂ => (b q.2 : ℂ)) :=
        ofRealCLM.contDiff.comp (hB.comp contDiff_snd)
      exact hB.contDiffAt.mul (ha.contDiffAt ((hs.prod hV).mem_nhds hq'))
    · have hqK : q.2 ∉ K := fun h' => h (hKR h')
      have hNear : ∀ᶠ y : P × ℂ in 𝓝 q, y.2 ∉ K :=
        continuous_snd.continuousAt.eventually ((hK.isClosed.isOpen_compl).eventually_mem hqK)
      have hG : Function.uncurry g =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
        filter_upwards [hNear] with y hy
        simp [Function.uncurry, g, hBzero y.2 hy]
      exact contDiffAt_const.congr_of_eventuallyEq hG
  have hu := planeCauchyTransformFamily_contDiffOn hs hK hSupp hg
  have hg₁ : ContDiffOn ℝ 1 (Function.uncurry g) (s ×ˢ univ) := hg.of_le (by simp)
  refine ⟨u, hu, ?_, ?_⟩
  · intro q hq
    have hq' : q ∈ s ×ˢ (univ : Set ℂ) := ⟨hq.1, mem_univ _⟩
    have hDiff := (hu.contDiffAt ((hs.prod isOpen_univ).mem_nhds hq')).differentiableAt (by simp)
    rw [← antiDifferential_right_slice hDiff,
      antiHolomorphicFunctionDifferential_planeCauchyTransformFamily hK hSupp hg₁ hq.1]
    have hB : b q.2 = 1 := hBone _ hq.2
    simp [g, hB]
  · intro v hv q hq
    have hG (p : P) (z : ℂ) (hp : p ∈ s) :
        antiHolomorphicFunctionDifferential (Function.uncurry g) (v, 0) (p, z) = 0 := by
      have hIn : (p, z) ∈ s ×ˢ (univ : Set ℂ) := ⟨hp, mem_univ z⟩
      have hDiffG := (hg.contDiffAt ((hs.prod isOpen_univ).mem_nhds hIn)).differentiableAt (by simp)
      rw [← antiDifferential_left_slice hDiffG]
      by_cases hz : z ∈ V
      · have hInR : (p, z) ∈ s ×ˢ V := ⟨hp, hz⟩
        have hDiffA := (ha.contDiffAt ((hs.prod hV).mem_nhds hInR)).differentiableAt (by simp)
        have hf : DifferentiableAt ℝ (fun w => a (w, z)) p :=
          (hDiffA.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p z)).differentiableAt
        change antiHolomorphicFunctionDifferential (fun w => (b z : ℂ) * a (w, z)) v p = 0
        rw [antiDifferential_const_mul hf, antiDifferential_left_slice hDiffA, hv (p, z) ⟨hp, hz⟩, mul_zero]
      · have hB := hBzero z fun hk => hz (hKR hk)
        simp only [Function.uncurry, g, hB, ofReal_zero, zero_mul]
        unfold antiHolomorphicFunctionDifferential
        have hD : fderiv ℝ (fun _ : P => (0 : ℂ)) p = 0 := fderiv_const_apply 0
        rw [hD, zero_apply, zero_apply, mul_zero, add_zero]
    rw [planeCauchyTransformFamily_antiHolomorphicParameter hs hK hSupp hg₁ hq.1]
    have hFun : (fun w => antiHolomorphicFunctionDifferential (Function.uncurry g) (v, 0) (q.1, w)) =
        (0 : ℂ → ℂ) := funext fun w => hG _ _ hq.1
    rw [hFun]
    simp [planeCauchyTransform, convolution_zero]

/-- A smooth datum on a product with a disk has a local solution in
the disk variable, preserving holomorphic parameter directions. -/
theorem exists_localPlaneDolbeaultSolution {s : Set P} (hs : IsOpen s) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {a : P × ℂ → ℂ} (ha : ContDiffOn ℝ ∞ a (s ×ˢ ball 0 R)) :
    ∃ u : P × ℂ → ℂ,
      ContDiffOn ℝ ∞ u (s ×ˢ univ) ∧
      (∀ q ∈ s ×ˢ ball 0 r, antiHolomorphicFunctionDifferential u (0, 1) q = a q) ∧
      (∀ v : P,
        (∀ q ∈ s ×ˢ ball 0 R, antiHolomorphicFunctionDifferential a (v, 0) q = 0) →
          ∀ q ∈ s ×ˢ univ, antiHolomorphicFunctionDifferential u (v, 0) q = 0) := by
  let b : ContDiffBump (0 : ℂ) := ⟨r, (r + R) / 2, hr, by linarith⟩
  exact exists_localPlaneDolbeaultSolution_of_cutoff hs isOpen_ball (isCompact_closedBall 0 b.rOut)
    (closedBall_subset_ball (show b.rOut < R by dsimp [b]; linarith))
    b b.contDiff (fun z hz => b.one_of_mem_closedBall (ball_subset_closedBall hz))
    (fun z hz => b.zero_of_le_dist (le_of_lt (lt_of_not_ge hz))) ha

end

end Uniruledness.AbelianCover
