import Uniruledness.AbelianCover.ComplexSquareInvolutionQuotient
import Uniruledness.AbelianCover.NormedLocalDiffeomorph

/-!
# Smooth local inverses of complex squaring away from the origin
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

/-- Away from the origin, complex squaring has a genuine smooth local
inverse as a map of ordinary real two-spaces. -/
theorem complexSquare_exists_openLocalDiffeomorph (z : ℂ) (hz : z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ (e : ℂ → ℂ) = (fun x => x ^ 2) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hNZ : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
  let Lc : ℂ ≃L[ℂ] ℂ := (LinearEquiv.smulOfNeZero ℂ ℂ (2 * z) hNZ).toContinuousLinearEquiv
  let L := Lc.restrictScalars ℝ
  have hD := (hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ
  have hDer : HasFDerivAt (fun x : ℂ => x ^ 2) (L : ℂ →L[ℝ] ℂ) z := by
    apply hD.congr_fderiv
    ext w
    change w * ((2 : ℂ) * z ^ (2 - 1)) = (2 * z) * w
    norm_num
    ring
  exact exists_normed_openLocalDiffeomorph (fun x : ℂ => x ^ 2) z L
    (Eventually.of_forall fun _ => complexSquare_contDiff.contDiffAt) hDer

end

end Uniruledness.AbelianCover
