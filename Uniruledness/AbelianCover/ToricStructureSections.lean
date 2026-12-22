import Uniruledness.AppendixA.ToricSections
import Mathlib.Tactic.NormNum

/-!
# Global sections in the trivial character of the toric base
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- The character cone dual to all six rays of the complete toric fan is zero. -/
theorem character_eq_zero_of_nonnegative_rayPairings (m : Character)
    (h : ∀ a : Fin 6, 0 ≤ rayPairing a m) : m = 0 := by
  have hx := h 0
  have hnx := h 5
  norm_num [rayPairing, ray, v0, v5] at hx hnx
  have h₀ : m 0 = 0 := by omega
  have hy := h 2
  have hny := h 1
  norm_num [rayPairing, ray, v2, v1, h₀] at hy hny
  have h₁ : m 1 = 0 := by omega
  have hz := h 3
  have hnz := h 4
  norm_num [rayPairing, ray, v3, v4, h₀, h₁] at hz hnz
  have h₂ : m 2 = 0 := by omega
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The Laurent expansion of a regular function on the toric base
consists of its constant coefficient. -/
theorem toricStructureSection_toTorus_constant (K : Type*) [CommRing K]
    (s : ToricSection K (0 : InvariantDivisor)) :
    s.toTorus = AddMonoidAlgebra.single 0 (s.toTorus.coeff 0) := by
  classical
  have h := (ToricSection.mem_range_toTorus_iff (d := (0 : InvariantDivisor)) s.toTorus).mp
    ⟨s, rfl⟩
  have hSupport {m : Character} (hm : m ∈ s.toTorus.coeff.support) : m = 0 := by
    apply character_eq_zero_of_nonnegative_rayPairings
    intro a
    simpa using h m hm a
  apply AddMonoidAlgebra.coeff_injective
  ext m
  by_cases hm : m = 0
  · subst m
    simp [AddMonoidAlgebra.coeff_single]
  · have hn : s.toTorus.coeff m = 0 := by
      by_contra hCoeff
      exact hm (hSupport (Finsupp.mem_support_iff.mpr hCoeff))
    simp [AddMonoidAlgebra.coeff_single, hn, hm, Ne.symm hm]

end Uniruledness.AbelianCover
