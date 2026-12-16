import Uniruledness.AbelianCover.RealLinearManifoldModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! A coordinate chart centered at a chosen interior point, with
Euclidean norm coordinates suitable for a round sphere. -/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff Manifold

noncomputable section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "V" => (Fin n → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin n)

private def modelEquiv : V ≃L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

/-- Translate the preferred chart so that the selected point
has coordinate zero, then use Euclidean norm coordinates. -/
def centeredEuclideanManifoldChart (p : M) : OpenPartialHomeomorph M E :=
  let c := chartAt V p
  let T := (Homeomorph.addRight (-c p)).trans modelEquiv.toHomeomorph
  c.trans T.toOpenPartialHomeomorph

theorem centeredEuclideanManifoldChart_source (p : M) :
    (centeredEuclideanManifoldChart (n := n) p).source = (chartAt V p).source := by
  simp [centeredEuclideanManifoldChart]

theorem centeredEuclideanManifoldChart_mem_source (p : M) :
    p ∈ (centeredEuclideanManifoldChart (n := n) p).source :=
  by
  rw [centeredEuclideanManifoldChart_source]
  exact mem_chart_source V p

@[simp]
theorem centeredEuclideanManifoldChart_apply (p : M) :
    centeredEuclideanManifoldChart (n := n) p p = 0 := by
  change modelEquiv (chartAt V p p + -chartAt V p p) = 0
  rw [add_neg_cancel, map_zero]

variable [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]

theorem centeredEuclideanManifoldChart_contMDiffOn (p : M) :
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (centeredEuclideanManifoldChart (n := n) p)
      (centeredEuclideanManifoldChart (n := n) p).source := by
  rw [centeredEuclideanManifoldChart_source]
  change ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞
    (fun x => modelEquiv (chartAt V p x + -chartAt V p p)) (chartAt V p).source
  have hc : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V p) (chartAt V p).source :=
    contMDiffOn_chart
  have hL : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (modelEquiv (n := n)) :=
    modelEquiv.contDiff.contMDiff
  exact hL.comp_contMDiffOn (hc.add contMDiffOn_const)

theorem centeredEuclideanManifoldChart_symm_contMDiffOn (p : M) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (centeredEuclideanManifoldChart (n := n) p).symm
      (centeredEuclideanManifoldChart (n := n) p).target := by
  let c := chartAt V p
  let T := (Homeomorph.addRight (-c p)).trans modelEquiv.toHomeomorph
  have hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ T.symm := by
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun x => modelEquiv.symm x - -c p)
    exact contMDiff_iff_contDiff.mpr (modelEquiv.symm.contDiff.sub contDiff_const)
  apply contMDiffOn_chart_symm.comp hT.contMDiffOn
  intro y hy
  change y ∈ (T.toOpenPartialHomeomorph.symm.trans c.symm).source at hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  exact hy.2

end

end Uniruledness.AbelianCover
