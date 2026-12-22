import Mathlib.Analysis.Complex.Norm
import Uniruledness.AbelianCover.ToricLaurentCoefficients

/-!
# Reconstruction from the three-variable Laurent coefficients
-/

namespace Uniruledness.AbelianCover

open Complex Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev puncturedTorus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The value of a torus monomial at an ordinary complex point. -/
def toricLaurentMonomial (z : V) (m : Ray) : ℂ :=
  z 0 ^ m.x * z 1 ^ m.y * z 2 ^ m.z

private def reversedRayEquiv : ℤ × (ℤ × ℤ) ≃ Ray where
  toFun p := ⟨p.2.2, p.2.1, p.1⟩
  invFun m := (m.z, m.y, m.x)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem erase₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
private theorem erase₁ : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide

set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Laurent expansion of a holomorphic function on the ordinary
complex torus converges absolutely to its value at every point. -/
theorem toricLaurentExpansion_hasSum {f : V → E} (hf : DifferentiableOn ℂ f puncturedTorus)
    {z : V} (hz : z ∈ puncturedTorus) :
    HasSum (fun m : Ray => toricLaurentMonomial z m • toricLaurentCoefficient f m) (f z) := by
  let F (m : Ray) := toricLaurentMonomial z m • toricLaurentCoefficient f m
  have hz₀ (i : Fin 3) : z i ≠ 0 := hz i (Finset.mem_univ i)
  have hNormPos (i : Fin 3) : 0 < ‖z i‖ := norm_pos_iff.mpr (hz₀ i)
  have hNorm : Summable (fun m => ‖F m‖) := by
    simpa only [F, norm_smul, toricLaurentMonomial, toricLaurentRadiusWeight, norm_mul, Complex.norm_zpow,
      mul_comm] using (toricLaurentCoefficient_normallySummable hf) (fun i => ‖z i‖) hNormPos
  have hF : Summable F := hNorm.of_norm
  have hProd : HasSum (fun p : ℤ × (ℤ × ℤ) => F ⟨p.2.2, p.2.1, p.1⟩) (∑' m, F m) :=
    (reversedRayEquiv.hasSum_iff).mpr hF.hasSum
  let f₂ (k : ℤ) := toricCoordinateLaurentStep 2 1 k f
  let f₁ (k j : ℤ) := toricCoordinateLaurentStep 1 1 j (f₂ k)
  have hD₂ (k : ℤ) : DifferentiableOn ℂ (f₂ k) (puncturedCoordinates {0, 1}) := by
    simpa only [f₂, erase₂] using toricCoordinateLaurentStep_differentiableOn hf 2 zero_lt_one k
  have hD₁ (k j : ℤ) : DifferentiableOn ℂ (f₁ k j) (puncturedCoordinates {0}) := by
    simpa only [f₁, erase₁] using toricCoordinateLaurentStep_differentiableOn (hD₂ k) 1 zero_lt_one j
  have hzErased (J : Finset (Fin 3)) : z ∈ puncturedCoordinates J := fun i _ => hz₀ i
  have hInner (k j : ℤ) :
      HasSum (fun i : ℤ => F ⟨i, j, k⟩) ((z 1 ^ j * z 2 ^ k) • f₁ k j z) := by
    have h := (toricCoordinateLaurentStep_hasSum (hD₁ k j) 0 (hzErased _) (hz₀ 0)).const_smul
      (z 1 ^ j * z 2 ^ k)
    change HasSum (fun i : ℤ => (z 1 ^ j * z 2 ^ k) •
      (z 0 ^ i • toricCoordinateLaurentStep 0 1 i (f₁ k j) z)) _ at h
    have hTerm (i : ℤ) : (z 1 ^ j * z 2 ^ k) •
        (z 0 ^ i • toricCoordinateLaurentStep 0 1 i (f₁ k j) z) = F ⟨i, j, k⟩ := by
      have hA : toricCoordinateLaurentStep 0 1 i (f₁ k j) z = toricLaurentCoefficient f ⟨i, j, k⟩ := by
        unfold f₁ f₂ toricLaurentCoefficient
        exact toricLaurentCoefficientAtRadii_anypoint f (fun _ => 1)
          (fun _ => zero_le_one) ⟨i, j, k⟩ z
      rw [hA, smul_smul]
      unfold F toricLaurentMonomial
      rw [show (z 1 ^ j * z 2 ^ k) * z 0 ^ i = z 0 ^ i * z 1 ^ j * z 2 ^ k by ring]
    simpa only [hTerm] using h
  have hFiber (k : ℤ) :
      HasSum (fun p : ℤ × ℤ => F ⟨p.2, p.1, k⟩) (z 2 ^ k • f₂ k z) := by
    have hS : Summable (fun p : ℤ × ℤ => F ⟨p.2, p.1, k⟩) :=
      hProd.summable.comp_injective (i := fun p : ℤ × ℤ => (k, p))
        (fun _ _ h => congrArg Prod.snd h)
    have hP := hS.hasSum.prod_fiberwise (hInner k)
    have hM := (toricCoordinateLaurentStep_hasSum (hD₂ k) 1 (hzErased _) (hz₀ 1)).const_smul
      (z 2 ^ k)
    have hM' : HasSum (fun j => (z 1 ^ j * z 2 ^ k) • f₁ k j z) (z 2 ^ k • f₂ k z) := by
      simpa only [Pi.smul_apply, smul_smul, mul_comm (z 2 ^ k), f₁] using hM
    exact (hP.unique hM') ▸ hS.hasSum
  have hOuter := toricCoordinateLaurentStep_hasSum hf 2 (hzErased _) (hz₀ 2)
  have hEq : (∑' m, F m) = f z := (hProd.prod_fiberwise hFiber).unique hOuter
  exact hEq ▸ hF.hasSum

end

end Uniruledness.AbelianCover
