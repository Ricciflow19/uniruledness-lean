import Uniruledness.AbelianCover.TorpedoConformalScalarCurvature

/-!
# The exact cylindrical end of the radial cap
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev V := I → ℝ

/-- Polar coordinates with logarithmic radial variable. -/
def logarithmicPolarMap (z : ℝ × V (I := I)) : V (I := I) := Real.exp z.1 • z.2

omit [DecidableEq I] in
/-- The differential splits into the angular and logarithmic radial vectors. -/
theorem logarithmicPolarMap_fderiv (t : ℝ) (ξ u : V (I := I)) (a : ℝ) :
    fderiv ℝ logarithmicPolarMap (t, ξ) (a, u) = Real.exp t • (u + a • ξ) := by
  let X := ContinuousLinearMap.fst ℝ ℝ (V (I := I))
  let Y := ContinuousLinearMap.snd ℝ ℝ (V (I := I))
  let q : ℝ × V (I := I) → ℝ := fun z => Real.exp z.1
  have hQ : HasFDerivAt q (Real.exp t • X) (t, ξ) := by
    change HasFDerivAt (Real.exp ∘ X) (Real.exp (X (t, ξ)) • X) (t, ξ)
    exact (Real.hasDerivAt_exp _).comp_hasFDerivAt (t, ξ) X.hasFDerivAt
  have h := (hQ.smul Y.hasFDerivAt).fderiv
  change fderiv ℝ logarithmicPolarMap (t, ξ) =
    Real.exp t • Y + (Real.exp t • X).smulRight ξ at h
  rw [h]
  change Real.exp t • u + (Real.exp t * a) • ξ = _
  rw [smul_add, smul_smul]

omit [DecidableEq I] in
private theorem quadraticRadius_logarithmicPolar (t : ℝ) (ξ : V (I := I)) (hξ : ξ ⬝ᵥ ξ = 1) :
    quadraticRadialDenominator 0 (logarithmicPolarMap (t, ξ)) = (Real.exp t)^2 := by
  have hSum : (∑ i, (ξ i)^2) = 1 := by simpa [dotProduct, pow_two] using hξ
  simp only [quadraticRadialDenominator, logarithmicPolarMap, zero_add, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, hSum, mul_one]

/-- Outside the cap, the pullback metric on the radial and angular
directions is a constant multiple of the round cylindrical metric. -/
theorem torpedoConformalMetric_logarithmicPolar_end :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ξ : V (I := I)), 0 < t → ξ ⬝ᵥ ξ = 1 →
      ∀ (a b : ℝ) (u v : V (I := I)), u ⬝ᵥ ξ = 0 → v ⬝ᵥ ξ = 0 →
        let x := logarithmicPolarMap (t, ξ)
        let U := fderiv ℝ logarithmicPolarMap (t, ξ) (a, u)
        let V' := fderiv ℝ logarithmicPolarMap (t, ξ) (b, v)
        U ⬝ᵥ ((torpedoConformalMetric x) *ᵥ V') = C * (a * b + u ⬝ᵥ v) := by
  obtain ⟨C, hC, hEnd⟩ := torpedoConformalPotential_cylindricalEnd
  refine ⟨C, hC, ?_⟩
  intro t ξ ht hξ a b u v hu hv x U V'
  let r := Real.exp t
  let s := quadraticRadialDenominator 0 x
  let scale := Real.exp (2 * torpedoConformalPotential s)
  have hs : s = r^2 := quadraticRadius_logarithmicPolar t ξ hξ
  have hr : 1 < r := Real.one_lt_exp_iff.mpr ht
  have hLarge : 1 < s := by
    rw [hs]
    nlinarith [sq_nonneg (r - 1)]
  have hScale : scale * s = C := hEnd s hLarge
  have hCross : ξ ⬝ᵥ v = 0 := (dotProduct_comm ξ v).trans hv
  have hDot : (u + a • ξ) ⬝ᵥ (v + b • ξ) = a * b + u ⬝ᵥ v := by
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hξ, hu, hCross, mul_zero, add_zero, zero_add, mul_one]
    ring
  change (fderiv ℝ logarithmicPolarMap (t, ξ) (a, u)) ⬝ᵥ
    ((scale • (1 : Matrix I I ℝ)) *ᵥ (fderiv ℝ logarithmicPolarMap (t, ξ) (b, v))) = _
  rw [logarithmicPolarMap_fderiv, logarithmicPolarMap_fderiv, smul_mulVec, one_mulVec,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, hDot]
  change r * (scale * (r * (a * b + u ⬝ᵥ v))) = _
  calc
    _ = (scale * r^2) * (a * b + u ⬝ᵥ v) := by ring
    _ = _ := by rw [← hs, hScale]

end

end Uniruledness.AbelianCover
