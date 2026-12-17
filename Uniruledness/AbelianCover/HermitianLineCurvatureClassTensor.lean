import Uniruledness.AbelianCover.HermitianLineDeRhamClass

/-!
# Tensor products of real curvature classes of holomorphic lines
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- Multiplication of positive Hermitian densities gives the tensor product metric. -/
def ChartHermitianLineMetric.tensor {c : I → OpenPartialHomeomorph M E} {g h : I → I → E → ℂ}
    (m : ChartHermitianLineMetric c g) (n : ChartHermitianLineMetric c h) :
    ChartHermitianLineMetric c (fun i j x => g i j x * h i j x) where
  density i x := m.density i x * n.density i x
  smooth i := (m.smooth i).mul (n.smooth i)
  positive i x hx := mul_pos (m.positive i x hx) (n.positive i x hx)
  transition i j x hi hj := by
    rw [m.transition i j x hi hj, n.transition i j x hi hj, map_mul, mul_mul_mul_comm]

/-- Raising a line metric to a natural power raises its transition to
the same power. -/
def ChartHermitianLineMetric.natPower {c : I → OpenPartialHomeomorph M E} {g : I → I → E → ℂ}
    (m : ChartHermitianLineMetric c g) (k : ℕ) :
    ChartHermitianLineMetric c (fun i j x => g i j x ^ k) where
  density i x := m.density i x ^ k
  smooth i := (m.smooth i).pow k
  positive i x hx := pow_pos (m.positive i x hx) k
  transition i j x hi hj := by
    rw [m.transition i j x hi hj, mul_pow, map_pow]

variable [CompleteSpace E]

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real curvature class of a tensor product equals the sum of
the real curvature classes of its two factors. -/
theorem chartHermitianLineMetric_curvatureClass_tensor
    (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) {g h : I → I → E → ℂ}
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hA : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hg : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g i j) x)
    (hg₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g i j x ≠ 0)
    (hh : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (h i j) x)
    (hh₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, h i j x ≠ 0)
    (m : ChartHermitianLineMetric c g) (n : ChartHermitianLineMetric c h) :
    (Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A (fun i j x => g i j x * h i j x) hT hA
      (fun i j x hx => (hg i j x hx).mul (hh i j x hx))
      (fun i j x hx => mul_ne_zero (hg₀ i j x hx) (hh₀ i j x hx)) (m.tensor n)) : AtlasDeRhamTwo c A) =
      Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m) +
        Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A h hT hA hh hh₀ n) := by
  let R₁ := chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m
  let R₂ := chartHermitianLineMetricCurvature c A h hT hA hh hh₀ n
  let R := chartHermitianLineMetricCurvature c A (fun i j x => g i j x * h i j x) hT hA
    (fun i j x hx => (hg i j x hx).mul (hh i j x hx))
    (fun i j x hx => mul_ne_zero (hg₀ i j x hx) (hh₀ i j x hx)) (m.tensor n)
  change (Submodule.Quotient.mk R : AtlasDeRhamTwo c A) = Submodule.Quotient.mk (R₁ + R₂)
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  have hU := (c i).open_target.mem_nhds hx
  have h₁ := ((m.smooth i).contDiffAt hU).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have h₂ := ((n.smooth i).contDiffAt hU).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  change hermitianLineCurvature (fun y => m.density i y * n.density i y) x -
      (hermitianLineCurvature (m.density i) x + hermitianLineCurvature (n.density i) x) =
    extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hermitianLineCurvature_mul h₁ h₂ (m.positive i x hx) (n.positive i x hx), sub_self]
  rw [chartForm_extDeriv_zero]

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The curvature class of a tensor power is the exponent times the
curvature class of the line. -/
theorem chartHermitianLineMetric_curvatureClass_natPower
    (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) {g : I → I → E → ℂ}
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hA : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hg : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g i j) x)
    (hg₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g i j x ≠ 0)
    (m : ChartHermitianLineMetric c g) (k : ℕ) :
    (Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A (fun i j x => g i j x ^ k) hT hA
      (fun i j x hx => (hg i j x hx).pow k) (fun i j x hx => pow_ne_zero k (hg₀ i j x hx))
      (m.natPower k)) : AtlasDeRhamTwo c A) =
      (k : ℝ) • Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m) := by
  let R₀ := chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m
  let R := chartHermitianLineMetricCurvature c A (fun i j x => g i j x ^ k) hT hA
    (fun i j x hx => (hg i j x hx).pow k) (fun i j x hx => pow_ne_zero k (hg₀ i j x hx)) (m.natPower k)
  change (Submodule.Quotient.mk R : AtlasDeRhamTwo c A) = Submodule.Quotient.mk ((k : ℝ) • R₀)
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  have hm := ((m.smooth i).contDiffAt ((c i).open_target.mem_nhds hx)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hPower : hermitianLineCurvature (fun y => m.density i y ^ k) x =
      (k : ℝ) • hermitianLineCurvature (m.density i) x := by
    simpa only [zpow_natCast, Int.cast_natCast] using hermitianLineCurvature_zpow hm (m.positive i x hx) (k : ℤ)
  change hermitianLineCurvature (fun y => m.density i y ^ k) x -
      (k : ℝ) • hermitianLineCurvature (m.density i) x = extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hPower, sub_self, chartForm_extDeriv_zero]

end

end Uniruledness.AbelianCover
