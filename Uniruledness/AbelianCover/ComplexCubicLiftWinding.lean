import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UnitInterval

/-!
# Endpoint of a lifted cube root from an argument increment
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

private theorem continuous_cubeRootOfUnity_constant (u : C(I, ℂ)) (hu : ∀ t, u t ^ 3 = 1) :
    u 1 = u 0 := by
  let p : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C 1
  have hp : p ≠ 0 := by
    intro h
    have hz := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [p] at hz
  have hFinite : (range u).Finite := (Polynomial.finite_setOfPred_isRoot hp).subset (by
    rintro _ ⟨t, rfl⟩
    change p.eval (u t) = 0
    simp [p, hu t])
  let A : Set I := u ⁻¹' {u 0}
  have hClosed : IsClosed A := isClosed_singleton.preimage u.continuous
  have hCompl : Aᶜ = u ⁻¹' (range u \ {u 0}) := by ext t; simp [A]
  have hOpen : IsOpen A := by
    apply isClosed_compl_iff.mp
    rw [hCompl]
    exact ((hFinite.sdiff _).isClosed).preimage u.continuous
  have hA : A = univ := (show IsClopen A from ⟨hClosed, hOpen⟩).eq_univ ⟨0, by simp [A]⟩
  have hOne : (1 : I) ∈ A := hA.symm ▸ mem_univ _
  exact mem_singleton_iff.mp hOne

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A lifted cube root changes by the exponential of one third of
the argument increment of the underlying nonzero loop. -/
theorem complexCubicLift_endpoint_eq_of_angle {f u : C(I, ℂ)} (F : C(I, ℝ))
    (hf : f 1 = f 0) (hNZ : ∀ t, f t ≠ 0) (hCube : ∀ t, u t ^ 3 = f t)
    (hAngle : ∀ t, Complex.exp ((F t : ℂ) * Complex.I) = f t / (‖f t‖ : ℂ)) :
    u 1 = u 0 * Complex.exp ((((F 1 - F 0) / 3 : ℝ) : ℂ) * Complex.I) := by
  have hu (t : I) : u t ≠ 0 := by intro h; exact hNZ t (by rw [← hCube t, h]; norm_num)
  have hn (t : I) : (‖u t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (hu t)).ne'
  let v : C(I, ℂ) := ⟨fun t => u t / (‖u t‖ : ℂ), u.continuous.div
    (Complex.continuous_ofReal.comp u.continuous.norm) hn⟩
  let ξ : C(I, ℂ) := ⟨fun t => v t * Complex.exp (((-F t / 3 : ℝ) : ℂ) * Complex.I), by
    apply v.continuous.mul
    fun_prop⟩
  have hVCube (t : I) : v t ^ 3 = Complex.exp ((F t : ℂ) * Complex.I) := by
    have hNorm : (‖u t‖ : ℂ) ^ 3 = (‖f t‖ : ℂ) := by
      rw [← Complex.ofReal_pow, ← norm_pow, hCube]
    change (u t / (‖u t‖ : ℂ)) ^ 3 = _
    rw [div_pow, hNorm, hCube, hAngle]
  have hξ (t : I) : ξ t ^ 3 = 1 := by
    have hE : Complex.exp (((-F t / 3 : ℝ) : ℂ) * Complex.I) ^ 3 =
        Complex.exp (-((F t : ℂ) * Complex.I)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    change (v t * Complex.exp (((-F t / 3 : ℝ) : ℂ) * Complex.I)) ^ 3 = 1
    rw [mul_pow, hVCube, hE, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hSame := continuous_cubeRootOfUnity_constant ξ hξ
  change v 1 * Complex.exp (((-F 1 / 3 : ℝ) : ℂ) * Complex.I) =
    v 0 * Complex.exp (((-F 0 / 3 : ℝ) : ℂ) * Complex.I) at hSame
  have hCancel : Complex.exp (((-F 1 / 3 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((F 1 / 3 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    rw [show ((-F 1 / 3 : ℝ) : ℂ) * Complex.I + ((F 1 / 3 : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring]
    exact Complex.exp_zero
  have hJoin : Complex.exp (((-F 0 / 3 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((F 1 / 3 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((F 1 - F 0) / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hv : v 1 = v 0 * Complex.exp ((((F 1 - F 0) / 3 : ℝ) : ℂ) * Complex.I) := by
    have h := congrArg (fun w : ℂ => w * Complex.exp (((F 1 / 3 : ℝ) : ℂ) * Complex.I)) hSame
    simpa only [mul_assoc, hCancel, mul_one, hJoin] using h
  have hNormCube : ‖u 1‖ ^ 3 = ‖u 0‖ ^ 3 := by rw [← norm_pow, ← norm_pow, hCube, hCube, hf]
  have hNorm : ‖u 1‖ = ‖u 0‖ := by
    have hPos : 0 < ‖u 1‖ ^ 2 + ‖u 1‖ * ‖u 0‖ + ‖u 0‖ ^ 2 := by
      have h₀ := norm_pos_iff.mpr (hu 0)
      have h₁ := norm_pos_iff.mpr (hu 1)
      positivity
    have hProd : (‖u 1‖ - ‖u 0‖) * (‖u 1‖ ^ 2 + ‖u 1‖ * ‖u 0‖ + ‖u 0‖ ^ 2) = 0 := by
      linear_combination hNormCube
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hPos.ne')
  change u 1 / (‖u 1‖ : ℂ) = u 0 / (‖u 0‖ : ℂ) *
    Complex.exp ((((F 1 - F 0) / 3 : ℝ) : ℂ) * Complex.I) at hv
  rw [hNorm] at hv
  have h := congrArg (fun w : ℂ => w * (‖u 0‖ : ℂ)) hv
  rw [div_mul_cancel₀ _ (hn 0)] at h
  calc
    _ = _ := h
    _ = _ := by field_simp [hn 0] <;> ring

end

end Uniruledness.AbelianCover
