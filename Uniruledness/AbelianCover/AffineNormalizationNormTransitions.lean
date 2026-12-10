import Uniruledness.AbelianCover.AffineNormalizationNorm

/-!
# Descent of local line-section coefficients by the field norm
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable [FiniteDimensional X.functionField L]

private abbrev p := fieldNormalizationMap X L
private abbrev N := fieldNormalization X L
private abbrev B (U : X.Opens) := Γ(N X L, p X L ⁻¹ᵁ U)

set_option maxHeartbeats 5600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A pulled-back line transition between regular normalization
coefficients descends to that transition raised to the field degree. -/
theorem affineNormalizationNorm_transition (U V W : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    [Nonempty U] [Nonempty V] [Nonempty W]
    [IsIntegrallyClosed Γ(X, U)] [IsIntegrallyClosed Γ(X, V)] [IsIntegrallyClosed Γ(X, W)]
    (hWU : W ≤ U) (hWV : W ≤ V) (a : Γ(X, W)) (x : B X L U) (y : B X L V)
    (h : (N X L).presheaf.map (homOfLE ((p X L).preimage_mono hWU)).op x =
      (p X L).app W a * (N X L).presheaf.map (homOfLE ((p X L).preimage_mono hWV)).op y) :
    X.presheaf.map (homOfLE hWU).op (affineNormalizationNorm X L U hU x) =
      a ^ Module.finrank X.functionField L *
        X.presheaf.map (homOfLE hWV).op (affineNormalizationNorm X L V hV y) := by
  rw [affineNormalizationNorm_restrict X L U hU W hW hWU,
    affineNormalizationNorm_restrict X L V hV W hW hWV, h]
  exact affineNormalizationNorm_mul_pullback X L W hW _ _

end

end Uniruledness.AbelianCover
