import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Real coordinate metrics as continuous bilinear forms. -/

namespace Uniruledness.AbelianCover

open Bornology Matrix Metric Set
open scoped ContDiff

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ

/-- The continuous bilinear form whose coefficients are given by a real
matrix in the coordinate basis. -/
def coordinateMetricBilinearForm (g : Matrix I I ℝ) : V (I := I) →L[ℝ] V (I := I) →L[ℝ] ℝ :=
  ∑ i, ∑ j, g i j • (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj j)

omit [DecidableEq I] in
theorem coordinateMetricBilinearForm_apply (g : Matrix I I ℝ) (u w : V (I := I)) :
    coordinateMetricBilinearForm g u w = u ⬝ᵥ (g *ᵥ w) := by
  simp only [coordinateMetricBilinearForm, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem coordinateMetricBilinearForm_single (g : Matrix I I ℝ) (i j : I) :
    coordinateMetricBilinearForm g (Pi.single i 1) (Pi.single j 1) = g i j := by
  rw [coordinateMetricBilinearForm_apply, single_one_dotProduct, Matrix.mulVec, dotProduct_single_one]

omit [DecidableEq I] in
theorem coordinateMetricBilinearForm_contDiffAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω}
    (g : X → Matrix I I ℝ) (x : X) (hg : ∀ i j, ContDiffAt ℝ n (fun y => g y i j) x) :
    ContDiffAt ℝ n (fun y => coordinateMetricBilinearForm (g y)) x := by
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  let H : ℝ →L[ℝ] (V (I := I) →L[ℝ] V (I := I) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj j))
  have hH : ContDiff ℝ n (H : ℝ → V (I := I) →L[ℝ] V (I := I) →L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ) (F := V (I := I) →L[ℝ] V (I := I) →L[ℝ] ℝ) H
  exact hH.contDiffAt.comp x (hg i j)

/-- A positive continuous quadratic form on a finite-dimensional real
space has a bounded open unit sublevel. -/
theorem isVonNBounded_of_positiveBilinearForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] E →L[ℝ] ℝ) (hQ : ∀ x : E, x ≠ 0 → 0 < Q x x) :
    IsVonNBounded ℝ {x : E | Q x x < 1} := by
  let K := sphere (0 : E) 1
  let f (x : E) := Q x x
  have hf : Continuous f := Q.continuous.clm_apply continuous_id
  have hLower : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ f x := by
    by_cases hNe : K.Nonempty
    · have hK : IsCompact K := isCompact_sphere _ _
      obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn hNe hf.continuousOn
      have hxNorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      have hx₀ : x ≠ 0 := fun h => by simp [h] at hxNorm
      exact ⟨f x, hQ x hx₀, fun y hy => hMin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hNe ⟨x, hx⟩).elim⟩
  obtain ⟨c, hc, hLower⟩ := hLower
  apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
  refine ⟨max 1 c⁻¹, fun x hx => ?_⟩
  by_cases hNorm : ‖x‖ ≤ 1
  · exact hNorm.trans (le_max_left _ _)
  have hxNorm : 0 < ‖x‖ := zero_lt_one.trans (lt_of_not_ge hNorm)
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ K := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxNorm), inv_mul_cancel₀ hxNorm.ne']
  have hScale : f y = ‖x‖⁻¹ ^ 2 * f x := by
    simp [y, f, pow_two, mul_assoc]
  have hBnd : c * ‖x‖ ^ 2 ≤ f x := by
    have h := hLower y hy
    rw [hScale, inv_pow] at h
    have h' : c ≤ f x / ‖x‖ ^ 2 := by simpa only [div_eq_mul_inv, mul_comm] using h
    exact (le_div_iff₀ (sq_pos_of_pos hxNorm)).mp h'
  have hSq : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith [lt_of_not_ge hNorm]
  have hNormC : ‖x‖ * c ≤ 1 := by
    have h' := (mul_le_mul_of_nonneg_left hSq hc.le).trans hBnd
    exact (by simpa only [mul_comm] using h' : ‖x‖ * c ≤ f x).trans (le_of_lt hx)
  exact ((le_div_iff₀ hc).mpr hNormC).trans (by simpa only [one_div] using le_max_right (1 : ℝ) c⁻¹)

end

end Uniruledness.AbelianCover
