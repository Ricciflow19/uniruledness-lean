import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Algebra.Support

/-!
# Smooth metrics for holomorphic line cocycles
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {X E I J : Type*} [TopologicalSpace X] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- A smooth partition subordinate to finitely many charts gives a
positive smooth Hermitian density for a holomorphic line cocycle over
all charts, by summing the local squared frame norms with its weights. -/
theorem exists_hermitianLineDensity_of_partition
    (c : I → OpenPartialHomeomorph X E) (s : J → I) (p : J → X → ℝ) (g : I → I → E → ℂ)
    (hpPos : ∀ j x, 0 ≤ p j x) (hpOne : ∀ x, ∑ j, p j x = 1)
    (hpSupp : ∀ j, tsupport (p j) ⊆ (c (s j)).source)
    (hpSmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => p j ((c i).symm x)) (c i).target)
    (hgAnalytic : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g i j) x)
    (hgNonzero : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g i j x ≠ 0)
    (hgComp : ∀ i j k x, x ∈ (c i).source → x ∈ (c j).source → x ∈ (c k).source →
      g i k (c i x) = g j k (c j x) * g i j (c i x)) :
    ∃ q : I → E → ℝ, (∀ i, ContDiffOn ℝ ∞ (q i) (c i).target) ∧
      (∀ i x, x ∈ (c i).target → 0 < q i x) ∧
      ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
        q i (c i x) = q j (c j x) * Complex.normSq (g i j (c i x)) := by
  classical
  let q (i : I) (y : E) := ∑ j, p j ((c i).symm y) * Complex.normSq (g i (s j) y)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    unfold q
    apply ContDiffOn.sum
    intro j _
    refine (c i).open_target.contDiffOn_iff.mpr fun y hy => ?_
    by_cases hs : (c i).symm y ∈ tsupport (p j)
    · have hY : y ∈ ((c i).symm.trans (c (s j))).source := by
        change y ∈ (c i).target ∧ (c i).symm y ∈ (c (s j)).source
        exact ⟨hy, hpSupp j hs⟩
      have hgR : ContDiffAt ℝ ∞ (g i (s j)) y := (hgAnalytic i (s j) y hY).contDiffAt.restrict_scalars ℝ
      have hRe : ContDiffAt ℝ ∞ (fun w => (g i (s j) w).re) y :=
        Complex.reCLM.contDiff.contDiffAt.comp y hgR
      have hIm : ContDiffAt ℝ ∞ (fun w => (g i (s j) w).im) y :=
        Complex.imCLM.contDiff.contDiffAt.comp y hgR
      have hNorm : ContDiffAt ℝ ∞ (fun w => Complex.normSq (g i (s j) w)) y :=
        (hRe.mul hRe).add (hIm.mul hIm)
      exact ((hpSmooth i j).contDiffAt ((c i).open_target.mem_nhds hy)).mul hNorm
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hInv := (c i).symm.continuousAt hy
      filter_upwards [hInv.eventually (notMem_tsupport_iff_eventuallyEq.mp hs)] with w hw
      change p j ((c i).symm w) = 0 at hw
      simp only [hw, zero_mul]
  · intro i y hy
    have hWeight : ∃ j, 0 < p j ((c i).symm y) := by
      by_contra! hAll
      have hZero j := le_antisymm (hAll j) (hpPos j ((c i).symm y))
      simpa only [hZero, Finset.sum_const_zero, zero_ne_one] using hpOne ((c i).symm y)
    obtain ⟨j, hj⟩ := hWeight
    have hY : y ∈ ((c i).symm.trans (c (s j))).source := by
      change y ∈ (c i).target ∧ (c i).symm y ∈ (c (s j)).source
      exact ⟨hy, hpSupp j (subset_tsupport (p j) (ne_of_gt hj))⟩
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hpPos k _) (Complex.normSq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos hj (Complex.normSq_pos.mpr (hgNonzero i (s j) y hY))⟩
  · intro i j x hi hj
    simp only [q, (c i).left_inv hi, (c j).left_inv hj, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : p k x = 0
    · simp [h]
    · rw [hgComp i j (s k) x hi hj (hpSupp k (subset_tsupport (p k) h)), map_mul, mul_assoc]

end

end Uniruledness.AbelianCover
