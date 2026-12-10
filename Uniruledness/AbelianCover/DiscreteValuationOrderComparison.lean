import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Comparing orders from isomorphic discrete valuation rings in a common field
-/

namespace Uniruledness.AbelianCover

open WithZero
open scoped nonZeroDivisors

variable {A B F : Type*} [CommRing A] [CommRing B] [Field F]
variable [IsDomain A] [IsDomain B] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
variable [Algebra A F] [Algebra B F] [IsFractionRing A F] [IsFractionRing B F]

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of DVRs commuting with their embeddings in a common
fraction field identifies the two orders of every field element. -/
theorem dvrFractionOrder_eq_of_compatible_equiv (e : A ≃+* B)
    (he : ∀ a, algebraMap B F (e a) = algebraMap A F a) (z : F) :
    Ring.ordFrac A z = Ring.ordFrac B z := by
  have hIntegral (a : A) : Ring.ordFrac A (algebraMap A F a) = Ring.ordFrac B (algebraMap A F a) := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    have hπ' : Irreducible (e π) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hπ
    let v := u.map e.toMonoidHom
    have hv : e a = (v : B) * e π ^ n := by rw [hu, map_mul, map_pow] <;> rfl
    have hA : Ring.ord A a = (n : ℕ∞) := by
      rw [Ring.ord_eq_addVal]
      exact IsDiscreteValuationRing.addVal_def a u hπ n hu
    have hB : Ring.ord B (e a) = (n : ℕ∞) := by
      rw [Ring.ord_eq_addVal]
      exact IsDiscreteValuationRing.addVal_def (e a) v hπ' n hv
    have ha' : e a ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
    have hA' := Ring.ordMonoidWithZeroHom_eq_coe A (mem_nonZeroDivisors_iff_ne_zero.mpr ha) hA
    have hB' := Ring.ordMonoidWithZeroHom_eq_coe B (mem_nonZeroDivisors_iff_ne_zero.mpr ha') hB
    calc
      Ring.ordFrac A (algebraMap A F a) = Multiplicative.ofAdd (n : ℤ) := by
        rw [Ring.ordFrac_eq_ord]
        exact hA'
      _ = Ring.ordFrac B (algebraMap B F (e a)) := by
        rw [Ring.ordFrac_eq_ord]
        exact hB'.symm
      _ = Ring.ordFrac B (algebraMap A F a) := congrArg (Ring.ordFrac B) (he a)
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  rw [map_div₀, map_div₀, hIntegral a, hIntegral b]

variable {L : Type*} [Field L] [Algebra A L] [IsFractionRing A L]

/-- The order in a DVR is preserved by changing the chosen fraction field. -/
theorem dvrFractionOrder_eq_of_fractionFieldEquiv (e : F ≃ₐ[A] L) (z : F) :
    Ring.ordFrac A (e z) = Ring.ordFrac A z := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  simp only [map_div₀, AlgEquiv.commutes, Ring.ordFrac_eq_ord]

end Uniruledness.AbelianCover
