import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Kernel comparison after complexifying a real vector space
-/

namespace Uniruledness.AbelianCover

open Complex TensorProduct
open scoped TensorProduct

noncomputable section

variable {W Q H : Type*}
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup H] [Module ℝ H] [Module ℂ H] [IsScalarTower ℝ ℂ H]

/-- Every element of a complexification is a real vector plus (i)
times another real vector. -/
theorem complexTensor_exists_real_imag (x : ℂ ⊗[ℝ] W) :
    ∃ u v : W, x = (1 : ℂ) ⊗ₜ[ℝ] u + I ⊗ₜ[ℝ] v := by
  induction x using TensorProduct.inductionOn with
  | tmul z w =>
      refine ⟨z.re • w, z.im • w, ?_⟩
      have hz : z.re • (1 : ℂ) + z.im • I = z := by
        simpa only [Complex.real_smul, mul_one] using Complex.re_add_im z
      calc
        z ⊗ₜ[ℝ] w = (z.re • (1 : ℂ) + z.im • I) ⊗ₜ[ℝ] w :=
          congrArg (fun a : ℂ => a ⊗ₜ[ℝ] w) hz.symm
        _ = _ := by rw [add_tmul, smul_tmul, smul_tmul]
  | add x y hx hy =>
      obtain ⟨u, v, rfl⟩ := hx
      obtain ⟨a, b, rfl⟩ := hy
      refine ⟨u + a, v + b, ?_⟩
      simp only [tmul_add]
      abel

/-- The complex-linear extension of a real-linear map with a complex
target. -/
def complexComparisonExtension (f : W →ₗ[ℝ] H) : ℂ ⊗[ℝ] W →ₗ[ℂ] H :=
  AlgebraTensorModule.lift ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight f)

@[simp]
theorem complexComparisonExtension_tmul (f : W →ₗ[ℝ] H) (z : ℂ) (w : W) :
    complexComparisonExtension f (z ⊗ₜ[ℝ] w) = z • f w :=
  rfl

/-- If a complex relation in the comparison annihilates both real
components in a quotient, the comparison's image surjects onto the
complexified quotient. -/
theorem exists_complexification_image_surjection (f : W →ₗ[ℝ] H) (g : W →ₗ[ℝ] Q)
    (hg : Function.Surjective g)
    (hPair : ∀ u v, f u + I • f v = 0 → g u = 0 ∧ g v = 0) :
    ∃ k : (complexComparisonExtension f).range →ₗ[ℂ] (ℂ ⊗[ℝ] Q), Function.Surjective k := by
  let F := complexComparisonExtension f
  let G := AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) g
  have hKer : F.ker ≤ G.ker := by
    intro x hx
    obtain ⟨u, v, rfl⟩ := complexTensor_exists_real_imag x
    have hF : f u + I • f v = 0 := by
      simpa only [F, LinearMap.mem_ker, map_add, complexComparisonExtension_tmul, one_smul] using hx
    obtain ⟨hu, hv⟩ := hPair u v hF
    simp [G, LinearMap.mem_ker, hu, hv]
  let k := (Submodule.liftQ F.ker G hKer).comp F.quotKerEquivRange.symm.toLinearMap
  refine ⟨k, ?_⟩
  have hG : Function.Surjective G := by
    exact TensorProduct.map_surjective (g := (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) (g' := g) Function.surjective_id hg
  intro y
  obtain ⟨x, rfl⟩ := hG y
  refine ⟨F.rangeRestrict x, ?_⟩
  have hxF : F.quotKerEquivRange.symm (F.rangeRestrict x) = F.ker.mkQ x :=
    F.quotKerEquivRange_symm_apply_image x (F.rangeRestrict x).property
  exact congrArg (Submodule.liftQ F.ker G hKer) hxF

end

end Uniruledness.AbelianCover
