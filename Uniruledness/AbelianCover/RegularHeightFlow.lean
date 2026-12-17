import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! The evolution of a regular height along its unit lift. -/

namespace Uniruledness.AbelianCover

open Set
open scoped Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- An integral curve of a unit-height vector field advances the
height by exactly its elapsed time, including at interval endpoints. -/
theorem unitHeight_eq_add_along_integralCurve (f : M → ℝ)
    (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f) (W : ∀ y : M, TangentSpace 𝓘(ℝ, E) y)
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ W (Icc a b))
    (hW : ∀ t ∈ Icc a b, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) (W (γ t)) = (1 : ℝ)) :
    ∀ t ∈ Icc a b, f (γ t) = f (γ a) + (t - a) := by
  let g (s : ℝ) := f (γ a) + (s - a)
  have hF (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt (f ∘ γ) 1 (Icc a b) s := by
    let D : TangentSpace 𝓘(ℝ, E) (γ s) →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ s)
    have hMf := HasMFDerivAt.comp_hasMFDerivWithinAt s (hf (γ s)).hasMFDerivAt (hγ s hs)
    have hF' : HasFDerivWithinAt (f ∘ γ) (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ s)))) (Icc a b) s :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hMf
    have h := hF'.hasDerivWithinAt
    have h1 : (1 : ℝ →L[ℝ] ℝ).smulRight (W (γ s)) 1 = W (γ s) := by
      rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    change HasDerivWithinAt (f ∘ γ) (D ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ s)) 1)) (Icc a b) s at h
    have hW' : D (W (γ s)) = 1 := hW s hs
    rwa [h1, hW'] at h
  have hG (s : ℝ) : HasDerivAt g 1 s :=
    ((hasDerivAt_id s).sub_const a).const_add (f (γ a))
  have hValue : (f ∘ γ) a = g a := by simp [g]
  apply eq_of_derivWithin_eq
    (fun s hs => (hF s hs).differentiableWithinAt)
    (fun s _ => (hG s).differentiableAt.differentiableWithinAt) _ hValue
  intro s hs
  have hs' : s ∈ Icc a b := mem_Icc_of_Ico hs
  have hUnique := uniqueDiffOn_Icc hab s hs'
  exact ((hF s hs').derivWithin hUnique).trans ((hG s).hasDerivWithinAt.derivWithin hUnique).symm

end Uniruledness.AbelianCover
