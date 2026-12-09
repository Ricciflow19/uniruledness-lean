import Uniruledness.AbelianCover.CoverCoordinateSplitting

/-!
# The use of the deck action in the augmentation splitting
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {F V W : Type*} [Field F] [CharZero F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A deck-invariant combination of the exceptional sheets with
zero coefficient sum is zero, by the diagonal intersection pairings. -/
theorem exceptionalAugmentation_eq_zero_of_deck_invariant
    (A : CoverCharacter → W) (D : CoverCharacter → W →ₗ[F] W) (l : CoverCharacter → W →ₗ[F] F)
    (hD : ∀ g a, D g (A a) = A (g + a))
    (hPair : ∀ g a, l g (A a) = if a = g then -2 else 0)
    (u : characterAugmentation F)
    (hu : ∀ g, D g (exceptionalCombination A u) = exceptionalCombination A u) :
    u = 0 := by
  have hConst (g : CoverCharacter) : u.val g = u.val 0 := by
    have hz := congrArg (l g) (hu g)
    change l g (D g (∑ a, u.val a • A a)) = l g (∑ a, u.val a • A a) at hz
    simp only [map_sum, map_smul, hD, hPair, smul_eq_mul] at hz
    have hL : (∑ a : CoverCharacter, u.val a * (if g + a = g then (-2 : F) else 0)) =
        u.val 0 * (-2) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro a _ ha
        have hga : g + a ≠ g := fun h => ha (add_left_cancel (by simpa only [add_zero] using h))
        simp [hga]
      · simp
    have hR : (∑ a : CoverCharacter, u.val a * (if a = g then (-2 : F) else 0)) =
        u.val g * (-2) := by
      rw [Finset.sum_eq_single g]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    rw [hL, hR] at hz
    exact (mul_right_cancel₀ (by norm_num : (-2 : F) ≠ 0) hz).symm
  have hSum : (∑ a, u.val a) = 0 := u.property
  simp only [hConst, Finset.sum_const, Finset.card_univ, coverCharacter_card, nsmul_eq_mul] at hSum
  have hz : u.val 0 = 0 := (mul_eq_zero.mp hSum).resolve_left (by norm_num)
  exact Subtype.ext (funext fun g => (hConst g).trans hz)

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A deck-invariant averaging map takes all sheets to the same base
class, so the ordinary coordinate splitting applies directly. -/
def coverCoordinateEquiv_of_deck [FiniteDimensional F V] [FiniteDimensional F W]
    (pullback : V →ₗ[F] W) (average : W →ₗ[F] V) (A : CoverCharacter → W)
    (D : CoverCharacter → W →ₗ[F] W) (pairing : CoverCharacter → W →ₗ[F] F)
    (hPullback : ∀ v, average (pullback v) = v)
    (hD : ∀ g a, D g (A a) = A (g + a))
    (hFixed : ∀ g w, average (D g w) = average w)
    (hPairing : ∀ i j, pairing i (A j) = if j = i then -2 else 0)
    (hBase : Module.finrank F V = 3) (hCover : Module.finrank F W = 29) :
    (V × characterAugmentation F) ≃ₗ[F] W := by
  apply coverCoordinateEquiv pullback average A pairing (average (A 0)) hPullback _ hPairing hBase hCover
  intro a
  have h := hD a 0
  rw [add_zero] at h
  rw [← h, hFixed]

end

end Uniruledness.AbelianCover
