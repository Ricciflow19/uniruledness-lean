import Uniruledness.AbelianCover.AnalyticCubicDifferential
import Uniruledness.AbelianCover.ToricAnalyticBranchResidueUniqueness

/-!
# Holomorphic extension of character-weighted cubic logarithmic forms
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A positive character weight cancels the apparent logarithmic pole
in the pullback to a cubic root coordinate. -/
theorem exists_holomorphic_weighted_cubicDLog
    (W : Set V) (hW : IsOpen W) (j : Fin 3) (a : ℕ) (ha : 0 < a)
    (β m φ u : V → ℂ)
    (hm : ∀ x ∈ W, AnalyticAt ℂ m x ∧ m x ≠ 0)
    (hu : DifferentiableOn ℂ u W)
    (hβ : EqOn β (fun x => m x * x j ^ 3) W)
    (hφ : EqOn φ (fun x => x j ^ a * u x) W) :
    ∃ g : V → Ω, DifferentiableOn ℂ g W ∧
      ∀ x ∈ W, β x ≠ 0 → g x = (φ x / β x) • fderiv ℂ β x := by
  let D : V →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let g := fun x => (x j ^ a * u x / m x) • fderiv ℂ m x +
    (3 * x j ^ (a - 1) * u x) • D
  have hmD : DifferentiableOn ℂ (fderiv ℂ m) W :=
    fun x hx => (hm x hx).1.fderiv.differentiableAt.differentiableWithinAt
  have hPow (n : ℕ) : DifferentiableOn ℂ (fun x : V => x j ^ n) W :=
    D.differentiable.differentiableOn.pow n
  refine ⟨g, ?_, fun x hx hNZ => ?_⟩
  · apply DifferentiableOn.fun_add
    · have hmInv : DifferentiableOn ℂ (fun x => (m x)⁻¹) W :=
        fun x hx => ((hm x hx).1.inv (hm x hx).2).differentiableAt.differentiableWithinAt
      simpa only [div_eq_mul_inv] using (((hPow a).fun_mul hu).fun_mul hmInv).fun_smul hmD
    · have hp := (differentiableOn_const (c := (3 : ℂ))).fun_mul (hPow (a - 1))
      exact (hp.fun_mul hu).smul_const D
  · have hX : x j ≠ 0 := by
      intro h
      exact hNZ ((hβ hx).trans (by simp [h]))
    have hm₀ : m x ≠ 0 := (hm x hx).2
    have hNear : β =ᶠ[𝓝 x] (fun y => m y * y j ^ 3) := (hW.eventually_mem hx).mono (fun _ hy => hβ hy)
    have hDiff := (hm x hx).1.differentiableAt
    have hD : fderiv ℂ (fun y : V => y j ^ 3) x = (3 * x j ^ 2) • D := by
      have hP := (D.hasFDerivAt (x := x)).pow 3
      simpa [D, nsmul_eq_mul] using hP.fderiv
    have he : fderiv ℂ β x = m x • ((3 * x j ^ 2) • D) + x j ^ 3 • fderiv ℂ m x := by
      have hMu := fderiv_mul hDiff ((D.differentiable.differentiableAt (x := x)).pow 3)
      change fderiv ℂ (fun y => m y * y j ^ 3) x =
        m x • fderiv ℂ (fun y => y j ^ 3) x + x j ^ 3 • fderiv ℂ m x at hMu
      rw [← hNear.fderiv_eq, hD] at hMu
      exact hMu
    rw [hφ hx, hβ hx, he]
    apply ContinuousLinearMap.ext
    intro v
    simp only [g, smul_apply, add_apply, smul_eq_mul]
    have hA : a = (a - 1) + 1 := by omega
    have hAX := congrArg (fun n : ℕ => x j ^ n) hA
    rw [pow_succ] at hAX
    simp only [hAX]
    field_simp [hX, hm₀]
    ring

end

end Uniruledness.AbelianCover
