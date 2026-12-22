import Uniruledness.AbelianCover.MixedCubicBaseLogCovector
import Uniruledness.AbelianCover.NormalizationCotangentQuotientPullback

/-!
# Identifying the descended covector in an adapted base chart
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ

/-- Compare the pullback of the unramified quotient with the actual
mixed cubic coefficient formula. The character monomial cancels
and only the holomorphic frame unit remains. -/
theorem mixedCubicBaseLogCovector_eq_quotient
    (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (x z g : V)
    (P L : V → V) (hP : DifferentiableAt ℂ P x) (hL : DifferentiableAt ℂ L z)
    (hz : P x = z) (hProjection : L ∘ P =ᶠ[𝓝 x] mixedCubicBaseCoordinates B)
    (hSurj : Function.Surjective (fderiv ℂ P x))
    (hx : ∀ j ∈ B, x j ≠ 0) (u : ℂ) (hu : u ≠ 0)
    (ω η : Ω)
    (hω : ∀ i, ω (Pi.single i 1) =
      (∏ j ∈ B, x j ^ (cubicCotangentCoefficientWeight a i j : ℕ)) * g i)
    (hη : ω = ((∏ j ∈ B, x j ^ (a j : ℕ)) * u) • η.comp (fderiv ℂ P x)) :
    η = u⁻¹ • (mixedCubicBaseLogCovector B a (L z) g).comp (fderiv ℂ L z) := by
  have hAt : L z = mixedCubicBaseCoordinates B x :=
    (congrArg L hz).symm.trans hProjection.eq_of_nhds
  have hChain : fderiv ℂ (mixedCubicBaseCoordinates B) x = (fderiv ℂ L z).comp (fderiv ℂ P x) := by
    rw [← hProjection.fderiv_eq (𝕜 := ℂ), fderiv_comp x (hz.symm ▸ hL) hP, hz]
  have he := mixedCubicCotangent_eq_smul_baseLogCovector B a x g ω hx hω
  rw [← hAt, hChain, hη] at he
  let μ := ∏ j ∈ B, x j ^ (a j : ℕ)
  have hμ : μ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj => pow_ne_zero _ (hx j hj))
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w, hw⟩ := hSurj v
  have hv := congrArg (fun L : Ω => L w) he
  change (μ * u) * η (fderiv ℂ P x w) =
    μ * mixedCubicBaseLogCovector B a (L z) g (fderiv ℂ L z (fderiv ℂ P x w)) at hv
  rw [hw, mul_assoc] at hv
  have h := mul_left_cancel₀ hμ hv
  change η v = u⁻¹ * mixedCubicBaseLogCovector B a (L z) g (fderiv ℂ L z v)
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

end

end Uniruledness.AbelianCover
