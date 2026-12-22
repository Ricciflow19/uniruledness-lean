import Uniruledness.AbelianCover.HermitianLineDeRhamClass

/-!
# Change of holomorphic frames for real curvature classes
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {M E I : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

variable {c : I → OpenPartialHomeomorph M E} {g h : I → I → E → ℂ} {f : I → E → ℂ}

/-- Transfer a Hermitian metric using holomorphic frame factors whose
squared norms agree with the transitions. -/
def ChartHermitianLineMetric.changeFrameNormSq
    (m : ChartHermitianLineMetric c g)
    (hf : ∀ i, ∀ x ∈ (c i).target, AnalyticAt ℂ (f i) x)
    (hf₀ : ∀ i, ∀ x ∈ (c i).target, f i x ≠ 0)
    (hFrame : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      Complex.normSq (g i j (c i x) * f i (c i x)) =
        Complex.normSq (f j (c j x) * h i j (c i x))) :
    ChartHermitianLineMetric c h where
  density i x := m.density i x * Complex.normSq (f i x)
  smooth i := by
    refine (m.smooth i).mul ?_
    have hF : ContDiffOn ℝ ∞ (f i) (c i).target := by
      intro x hx
      have hAt : ContDiffAt ℂ ∞ (f i) x := (hf i x hx).contDiffAt
      exact (hAt.restrict_scalars ℝ).contDiffWithinAt
    have hRe : ContDiffOn ℝ ∞ (fun x => (f i x).re) (c i).target :=
      Complex.reCLM.contDiff.comp_contDiffOn hF
    have hIm : ContDiffOn ℝ ∞ (fun x => (f i x).im) (c i).target :=
      Complex.imCLM.contDiff.comp_contDiffOn hF
    exact (hRe.mul hRe).add (hIm.mul hIm)
  positive i x hx := mul_pos (m.positive i x hx) (Complex.normSq_pos.mpr (hf₀ i x hx))
  transition i j x hi hj := by
    rw [m.transition i j x hi hj, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
      hFrame i j x hi hj]

/-- Transfer a Hermitian metric to holomorphically rescaled frames. -/
def ChartHermitianLineMetric.changeFrame
    (m : ChartHermitianLineMetric c g)
    (hf : ∀ i, ∀ x ∈ (c i).target, AnalyticAt ℂ (f i) x)
    (hf₀ : ∀ i, ∀ x ∈ (c i).target, f i x ≠ 0)
    (hFrame : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      g i j (c i x) * f i (c i x) = f j (c j x) * h i j (c i x)) :
    ChartHermitianLineMetric c h :=
  m.changeFrameNormSq hf hf₀ fun i j x hi hj => congrArg Complex.normSq (hFrame i j x hi hj)

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Holomorphic frame factors that identify the transition norms
identify the real curvature classes. -/
theorem chartHermitianLineMetric_curvatureClass_eq_of_changeFrameNormSq
    (A : I → I → E → E →L[ℂ] E)
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hA : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hg : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g i j) x)
    (hg₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g i j x ≠ 0)
    (hh : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (h i j) x)
    (hh₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, h i j x ≠ 0)
    (hf : ∀ i, ∀ x ∈ (c i).target, AnalyticAt ℂ (f i) x)
    (hf₀ : ∀ i, ∀ x ∈ (c i).target, f i x ≠ 0)
    (hFrame : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      Complex.normSq (g i j (c i x) * f i (c i x)) =
        Complex.normSq (f j (c j x) * h i j (c i x)))
    (m : ChartHermitianLineMetric c g) (n : ChartHermitianLineMetric c h) :
    (Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A h hT hA hh hh₀ n) : AtlasDeRhamTwo c A) =
      Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m) := by
  refine (chartHermitianLineMetric_curvatureClass_eq c A h hT hA hh hh₀ n
    (m.changeFrameNormSq hf hf₀ hFrame)).trans ?_
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  have hm := ((m.smooth i).contDiffAt ((c i).open_target.mem_nhds hx)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hCurv : hermitianLineCurvature (fun y => m.density i y * Complex.normSq (f i y)) x =
      hermitianLineCurvature (m.density i) x :=
    hermitianCurvature_eq_of_holomorphic_frame_change hm (m.positive i x hx) (hf i x hx) (hf₀ i x hx)
  change hermitianLineCurvature (fun y => m.density i y * Complex.normSq (f i y)) x -
    hermitianLineCurvature (m.density i) x = extDeriv (0 : E → E [⋀^Fin 1]→L[ℝ] ℝ) x
  rw [hCurv, sub_self, chartForm_extDeriv_zero]

/-- Isomorphic holomorphic line cocycles have the same real curvature
class in the atlas de Rham quotient. -/
theorem chartHermitianLineMetric_curvatureClass_eq_of_changeFrame
    (A : I → I → E → E →L[ℂ] E)
    (hT : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (hA : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x)
    (hg : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (g i j) x)
    (hg₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, g i j x ≠ 0)
    (hh : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ (h i j) x)
    (hh₀ : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, h i j x ≠ 0)
    (hf : ∀ i, ∀ x ∈ (c i).target, AnalyticAt ℂ (f i) x)
    (hf₀ : ∀ i, ∀ x ∈ (c i).target, f i x ≠ 0)
    (hFrame : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      g i j (c i x) * f i (c i x) = f j (c j x) * h i j (c i x))
    (m : ChartHermitianLineMetric c g) (n : ChartHermitianLineMetric c h) :
    (Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A h hT hA hh hh₀ n) : AtlasDeRhamTwo c A) =
      Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A g hT hA hg hg₀ m) :=
  chartHermitianLineMetric_curvatureClass_eq_of_changeFrameNormSq A hT hA hg hg₀ hh hh₀ hf hf₀
    (fun i j x hi hj => congrArg Complex.normSq (hFrame i j x hi hj)) m n

end

end Uniruledness.AbelianCover
