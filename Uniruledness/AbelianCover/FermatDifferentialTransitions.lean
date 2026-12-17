import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Module

/-!
# Cyclic changes between the affine Fermat charts
-/

namespace Uniruledness.AbelianCover

universe u v w

variable {K : Type u} {R : Type v} {M : Type w} [CommRing K] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

/-- The Fermat differential in cyclic affine coordinates. -/
def fermatDifferential (D : Derivation K R M) (x y : R) : M := y • D x - x • D y

/-- The differential of the cubic equation gives the relation between
the two affine coordinate differentials. -/
theorem fermatDifferential_relation (D : Derivation K R M)
    (hThree : IsUnit (3 : R)) {x y : R} (h : x ^ 3 + y ^ 3 = -1) :
    x ^ 2 • D x + y ^ 2 • D y = 0 := by
  have hDiff := congrArg D h
  have hThreeDiff : (3 : R) • (x ^ 2 • D x + y ^ 2 • D y) = 0 := by
    rw [show (3 : R) • (x ^ 2 • D x + y ^ 2 • D y) =
      (3 : ℕ) • (x ^ 2 • D x + y ^ 2 • D y) from Nat.cast_smul_eq_nsmul R _ _, smul_add]
    simpa only [map_add, map_neg, Derivation.map_one_eq_zero, neg_zero, Derivation.leibniz_pow,
      Nat.reduceSub] using hDiff
  obtain ⟨u, hu⟩ := hThree
  have hCancel := congrArg (fun a : M => (↑u⁻¹ : R) • a) hThreeDiff
  rw [← hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, smul_zero] at hCancel
  exact hCancel

/-- On the open where the first affine coordinate is a unit, the
differential is unchanged in the cyclic coordinates `(y/x, 1/x)`. -/
theorem fermatDifferential_change_first (D : Derivation K R M)
    (hThree : IsUnit (3 : R)) (x : Rˣ) (y : R) (h : (x : R) ^ 3 + y ^ 3 = -1) :
    fermatDifferential D (y * (↑x⁻¹ : R)) (↑x⁻¹ : R) =
      fermatDifferential D (x : R) y := by
  let a := (x : R)
  let b := (↑x⁻¹ : R)
  have hRel := fermatDifferential_relation D hThree h
  have hFrame : a ^ 2 • fermatDifferential D a y = D y := by
    unfold fermatDifferential
    calc
      _ = (-(a ^ 3 + y ^ 3) : R) • D y +
        y • (a ^ 2 • D a + y ^ 2 • D y) := by module
      _ = _ := by
        change (-(a ^ 3 + y ^ 3) : R) • D y + y • (a ^ 2 • D a + y ^ 2 • D y) = _
        rw [show a ^ 3 + y ^ 3 = -1 from h, show a ^ 2 • D a + y ^ 2 • D y = 0 from hRel,
          neg_neg, one_smul, smul_zero, add_zero]
  change fermatDifferential D (y * b) b = fermatDifferential D a y
  calc
    _ = b ^ 2 • D y := by rw [fermatDifferential, Derivation.leibniz]; module
    _ = _ := by
      have hUnit : b * a = 1 := by
        change (↑x⁻¹ : R) * (x : R) = 1
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [← hFrame, smul_smul, ← mul_pow, hUnit, one_pow, one_smul]

/-- On the second standard overlap, the cyclic coordinates
`(1/y, x/y)` give the same differential. -/
theorem fermatDifferential_change_second (D : Derivation K R M)
    (hThree : IsUnit (3 : R)) (x : R) (y : Rˣ) (h : x ^ 3 + (y : R) ^ 3 = -1) :
    fermatDifferential D (↑y⁻¹ : R) (x * (↑y⁻¹ : R)) =
      fermatDifferential D x (y : R) := by
  have hSwap (a b : R) : fermatDifferential D a b = -fermatDifferential D b a := by
    unfold fermatDifferential
    abel
  rw [hSwap (↑y⁻¹ : R) (x * (↑y⁻¹ : R)), hSwap x (y : R)]
  exact congrArg Neg.neg (fermatDifferential_change_first D hThree y x (by rw [add_comm]; exact h))

end Uniruledness.AbelianCover
