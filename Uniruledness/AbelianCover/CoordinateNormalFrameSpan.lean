import Uniruledness.AbelianCover.CoordinateNormalExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic

/-! An orthonormal normal frame and an immersion give the tubular derivative. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped InnerProductSpace

noncomputable section

variable {I P N : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

/-- The base derivative and the orthonormal normal frame span the
ambient tangent space when their dimensions add to its dimension. -/
theorem exists_coordinateNormalFrame_linearEquiv (g : Matrix I I ℝ)
    (S : P →L[ℝ] (I → ℝ)) (ν : N →L[ℝ] (I → ℝ)) (hS : Function.Injective S)
    (hNormal : ∀ v w, ν v ⬝ᵥ (g *ᵥ ν w) = ⟪v, w⟫_ℝ)
    (hOrth : ∀ v u, ν v ⬝ᵥ (g *ᵥ S u) = 0)
    (hDim : Module.finrank ℝ P + Module.finrank ℝ N = Fintype.card I) :
    ∃ L : (P × N) ≃L[ℝ] (I → ℝ), ∀ u : P × N, L u = S u.1 + ν u.2 := by
  let A := S.coprod ν
  have hApply (u : P × N) : A u = S u.1 + ν u.2 := rfl
  have hInj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).2
    intro u hu
    have h := congrArg (fun w => ν u.2 ⬝ᵥ (g *ᵥ w)) hu
    rw [hApply, Matrix.mulVec_add, dotProduct_add, hOrth, hNormal, zero_add, Matrix.mulVec_zero, dotProduct_zero] at h
    have h2 : u.2 = 0 := inner_self_eq_zero.mp h
    have h1 : S u.1 = 0 := by simpa only [hApply, h2, map_zero, add_zero] using hu
    exact Prod.ext (hS (h1.trans (map_zero S).symm)) h2
  have hRank : Module.finrank ℝ (P × N) = Module.finrank ℝ (I → ℝ) := by
    simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using hDim
  let L := (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hInj hRank).toContinuousLinearEquiv
  exact ⟨L, hApply⟩

end

end Uniruledness.AbelianCover
