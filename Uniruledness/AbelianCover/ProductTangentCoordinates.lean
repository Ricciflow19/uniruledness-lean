import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tangent coordinate changes on products of real manifolds
-/

namespace Uniruledness.AbelianCover

open Set
open scoped Manifold ContDiff

noncomputable section

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) 1 M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold (𝓘(ℝ, F)) 1 N]

private theorem realTangentCoordChange_hasFDerivAt {x y p : M}
    (hx : p ∈ (chartAt E x).source) (hy : p ∈ (chartAt E y).source) :
    HasFDerivAt (extChartAt (𝓘(ℝ, E)) y ∘ (extChartAt (𝓘(ℝ, E)) x).symm)
      (tangentCoordChange (𝓘(ℝ, E)) x y p) (extChartAt (𝓘(ℝ, E)) x p) := by
  let I := 𝓘(ℝ, E)
  have hx' : p ∈ (extChartAt I x).source := by simpa only [extChartAt_source] using hx
  have hy' : p ∈ (extChartAt I y).source := by simpa only [extChartAt_source] using hy
  have hp : extChartAt I x p ∈ ((extChartAt I x).symm.trans (extChartAt I y)).source := by
    change extChartAt I x p ∈ (extChartAt I x).target ∧
      (extChartAt I x).symm (extChartAt I x p) ∈ (extChartAt I y).source
    exact ⟨(extChartAt I x).map_source hx', by rwa [(extChartAt I x).left_inv hx']⟩
  have h := contDiffWithinAt_ext_coord_change (n := 1) y x hp
  have h' : ContDiffAt ℝ 1 (extChartAt I y ∘ (extChartAt I x).symm) (extChartAt I x p) := by
    simpa only [I.range_eq_univ, contDiffWithinAt_univ] using h
  rw [tangentCoordChange_def, (𝓘(ℝ, E)).range_eq_univ, fderivWithin_univ]
  exact h'.differentiableAt_one.hasFDerivAt

/-- In the product atlas, a tangent coordinate change is block
diagonal with the two factor coordinate changes. -/
theorem realProductTangentCoordChange_eq_prodMap (x y p : M × N)
    (hx₁ : p.1 ∈ (chartAt E x.1).source) (hy₁ : p.1 ∈ (chartAt E y.1).source)
    (hx₂ : p.2 ∈ (chartAt F x.2).source) (hy₂ : p.2 ∈ (chartAt F y.2).source) :
    tangentCoordChange ((𝓘(ℝ, E)).prod (𝓘(ℝ, F))) x y p =
      (tangentCoordChange (𝓘(ℝ, E)) x.1 y.1 p.1).prodMap
        (tangentCoordChange (𝓘(ℝ, F)) x.2 y.2 p.2) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let f : E → E := extChartAt I y.1 ∘ (extChartAt I x.1).symm
  let g : F → F := extChartAt J y.2 ∘ (extChartAt J x.2).symm
  have h₁ := realTangentCoordChange_hasFDerivAt hx₁ hy₁
  have h₂ := realTangentCoordChange_hasFDerivAt hx₂ hy₂
  have h := HasFDerivAt.prodMap (extChartAt I x.1 p.1, extChartAt J x.2 p.2) h₁ h₂
  rw [tangentCoordChange_def, (I.prod J).range_eq_univ, fderivWithin_univ]
  change fderiv ℝ (Prod.map f g) (extChartAt I x.1 p.1, extChartAt J x.2 p.2) = _
  exact h.fderiv

end

end Uniruledness.AbelianCover
