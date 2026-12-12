import Uniruledness.AbelianCover.NormalizationComplexDeckAction
import Uniruledness.AbelianCover.NormalizationComplexFiberCard

/-!
# Deck orbits over the branch complement
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev G := NormalizationComplexDeckGroup
private abbrev F (p : toricComplexPoints) :=
  {q : normalizationComplexPoints // normalizationComplexProjection q = p}

/-- The analytic deck group has order 27. -/
theorem normalizationComplexDeckGroup_card : Nat.card G = 27 := by
  let ξ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hξ : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  change Nat.card (Fin 3 → rootsOfUnity 3 ℂ) = 27
  rw [Nat.card_fun, Nat.card_fin, hξ.card_rootsOfUnity]
  decide

/-- The deck transformations give every point in an unramified fiber exactly once. -/
def normalizationComplexDeckFiberEquiv (q : normalizationComplexPoints)
    (hq : normalizationComplexProjection q ∈ toricComplexBranchComplement) :
    G ≃ F (normalizationComplexProjection q) := by
  let f (g : G) : F (normalizationComplexProjection q) :=
    ⟨g • q, normalizationComplexDeck_proj g q⟩
  have hCard := normalizationComplexProjection_fiber_card_eq_twentySeven _ hq
  letI : Finite (F (normalizationComplexProjection q)) := Nat.finite_of_card_ne_zero (by rw [hCard]; decide)
  have hInj : Function.Injective f := by
    intro g k h
    have hAt : g • q = k • q := congrArg Subtype.val h
    have hFix : (k⁻¹ * g) • q = q := by
      rw [mul_smul, hAt, ← mul_smul, inv_mul_cancel, one_smul]
    have hOne : k⁻¹ * g = 1 := normalizationComplexDeck_eq_one_of_smul_eq_self _ q hq hFix
    exact (inv_mul_eq_one.mp hOne).symm
  exact Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hInj, normalizationComplexDeckGroup_card.trans hCard.symm⟩)

end

end Uniruledness.AbelianCover
