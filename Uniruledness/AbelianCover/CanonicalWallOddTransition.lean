import Uniruledness.AbelianCover.ExplicitComplexKummerCanonical
import Uniruledness.AbelianCover.OddCircleSquareRoot

/-!
# The actual exceptional-wall canonical transitions have odd circle degree
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory LaurentPolynomial Uniruledness.AppendixA

noncomputable section

/-- Evaluate a complex Laurent polynomial on the period-one unit circle parametrization. -/
def complexLaurentOnCircle (u : LaurentPolynomial ℂ) (t : ℝ) : ℂ :=
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 z (Complex.exp_ne_zero _)) u

theorem complexLaurentOnCircle_monomial (a : ℂ) (n : ℤ) (t : ℝ) :
    complexLaurentOnCircle (LaurentPolynomial.C a * LaurentPolynomial.T n) t =
      a * Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * t) := by
  have hPow (z : ℂˣ) (m : ℤ) : ((z ^ m : ℂˣ) : ℂ) = (z : ℂ) ^ m := by
    cases m with
    | ofNat k =>
      change ((z ^ (k : ℤ) : ℂˣ) : ℂ) = (z : ℂ) ^ (k : ℤ)
      simpa only [zpow_natCast] using Units.val_pow_eq_pow_val z k
    | negSucc k => simp only [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  unfold complexLaurentOnCircle
  rw [LaurentPolynomial.eval₂_C_mul_T, hPow]
  change a * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t) ^ n = _
  rw [← Complex.exp_int_mul, ← mul_assoc]

/-- The circle restriction of a Laurent unit with odd order has no
continuous period-one square root. -/
theorem laurentUnit_no_continuous_periodic_squareRoot_of_odd
    (u : (LaurentPolynomial ℂ)ˣ) (hu : Odd (orderAtChartOrigin ℂ u)) :
    ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
      ∀ t, f t ^ 2 = complexLaurentOnCircle u t := by
  obtain ⟨a, n, ha, hMonomial⟩ := laurentUnit_monomial ℂ u
  rw [hMonomial, orderAtChartOrigin_C_mul_T ℂ a ha] at hu
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  rintro ⟨f, hf, hp, hF⟩
  apply no_continuous_periodic_squareRoot_odd n hu
  refine ⟨fun t => f t / r, hf.div_const r, fun t => congrArg (· / r) (hp t), ?_⟩
  intro t
  rw [div_pow, hF, hMonomial, complexLaurentOnCircle_monomial, hr, mul_comm a, mul_div_cancel_right₀ _ ha]

local instance oddTransitionBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On every lifted exceptional wall the actual canonical cube has a
transition whose restriction to the circle has no continuous periodic
square root, in any choice of affine frames. -/
theorem hBranchComplexKummer_canonicalCube_no_periodicSquareRoot :
    letI := hBranchToricFunctionField_charZero ℂ
    let Z := toricKummerCover ℂ (hBranchRatio ℂ)
    let p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
    let M := schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3
    ∃ c : CoverCharacter → (wallCurve ℂ 0 ⟶ Z),
      (∀ a, IsClosedImmersion (c a)) ∧ (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj M)),
        ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
          ∀ t, f t ^ 2 = complexLaurentOnCircle
            (specStructureModuleIsoUnit
              ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))) t := by
  letI := hBranchToricFunctionField_charZero ℂ
  obtain ⟨c, hc, hp, hDeg⟩ := hBranchComplexKummer_canonicalCube_liftedWallDegrees
  refine ⟨c, hc, hp, fun a E => ?_⟩
  obtain ⟨F, hF, _⟩ := hDeg a
  apply laurentUnit_no_continuous_periodic_squareRoot_of_odd
  change Odd (wallLineBundleDegree ℂ E)
  rw [wallLineBundleDegree_eq ℂ E F, hF]
  exact ⟨-2, by norm_num⟩

end

end Uniruledness.AbelianCover
