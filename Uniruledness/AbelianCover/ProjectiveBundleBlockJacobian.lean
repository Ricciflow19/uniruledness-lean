import Uniruledness.AbelianCover.RealProjectiveThreeOrientation

/-!
# Block-triangular Jacobians in local bundle coordinates
-/

namespace Uniruledness.AbelianCover

open Set Filter Function Module Topology
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Block triangular determinant formula for a bundle-coordinate
derivative whose base projection depends only on the base coordinates. -/
theorem projectiveBundleBlockLinear_det (A : E →L[ℝ] E) (B : E × F →L[ℝ] F) :
    ((A.comp (ContinuousLinearMap.fst ℝ E F)).prod B).toLinearMap.det =
      A.toLinearMap.det * (B.comp (ContinuousLinearMap.inr ℝ E F)).toLinearMap.det := by
  classical
  let b := Module.Free.chooseBasis ℝ E
  let c := Module.Free.chooseBasis ℝ F
  let T := (B.comp (ContinuousLinearMap.inr ℝ E F)).toLinearMap
  let C := Matrix.of fun i j => c.repr (B (b j, 0)) i
  let D := (A.comp (ContinuousLinearMap.fst ℝ E F)).prod B
  have hM : LinearMap.toMatrix (b.prod c) (b.prod c) D.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b A.toLinearMap) 0 C (LinearMap.toMatrix c c T) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, Matrix.fromBlocks, C, T, D, Module.Basis.prod_apply, Finsupp.single_apply]
  change D.toLinearMap.det = A.toLinearMap.det * T.det
  rw [← LinearMap.det_toMatrix (b.prod c), hM, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

set_option maxHeartbeats 7000000 in
/-- The Jacobian of a triangular coordinate map factors into the base
Jacobian within the base model and the ordinary fiber Jacobian. -/
theorem projectiveBundleBlockJacobian
    (g : E → E) (f : E × F → F) (S : Set E) (x : E) (y : F)
    (hS : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hg : ContDiffWithinAt ℝ ∞ g S x) (hf : ContDiffWithinAt ℝ ∞ f (S ×ˢ (univ : Set F)) (x, y)) :
    (fderivWithin ℝ (fun p : E × F => (g p.1, f p)) (S ×ˢ (univ : Set F)) (x, y)).toLinearMap.det =
      (fderivWithin ℝ g S x).toLinearMap.det * (fderiv ℝ (fun v : F => f (x, v)) y).toLinearMap.det := by
  let A := fderivWithin ℝ g S x
  let B := fderivWithin ℝ f (S ×ˢ (univ : Set F)) (x, y)
  have hDg : HasFDerivWithinAt g A S x := (hg.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hDf : HasFDerivWithinAt f B (S ×ˢ (univ : Set F)) (x, y) :=
    (hf.differentiableWithinAt (by simp)).hasFDerivWithinAt
  let D := (A.comp (ContinuousLinearMap.fst ℝ E F)).prod B
  have hMaps : MapsTo (ContinuousLinearMap.fst ℝ E F) (S ×ˢ (univ : Set F)) S := fun p hp => hp.1
  have hDer : HasFDerivWithinAt (fun p : E × F => (g p.1, f p)) D (S ×ˢ (univ : Set F)) (x, y) :=
    (hDg.comp (x, y) (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.hasFDerivWithinAt
      hMaps).prodMk hDf
  have hUnique : UniqueDiffWithinAt ℝ (S ×ˢ (univ : Set F)) (x, y) :=
    (hS.prod uniqueDiffOn_univ) _ ⟨hx, mem_univ _⟩
  have hIncl : HasFDerivAt (fun v : F => (x, v)) (ContinuousLinearMap.inr ℝ E F) y :=
    (hasFDerivAt_const (c := x) y).prodMk (hasFDerivAt_id y)
  have hFib := hDf.comp y hIncl.hasFDerivWithinAt (fun v _ => ⟨hx, mem_univ v⟩ :
    MapsTo (fun v : F => (x, v)) univ (S ×ˢ (univ : Set F)))
  have hFibAt : HasFDerivAt (fun v : F => f (x, v)) (B.comp (ContinuousLinearMap.inr ℝ E F)) y :=
    hasFDerivWithinAt_univ.mp hFib
  rw [hDer.fderivWithin hUnique, hFibAt.fderiv]
  exact projectiveBundleBlockLinear_det A B

end

end Uniruledness.AbelianCover
