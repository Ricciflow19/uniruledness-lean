import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Recovering a line frame from one rational lattice generator
-/

namespace Uniruledness.AbelianCover

variable {A L M V : Type*} [CommRing A] [Field L]
variable [AddCommGroup M] [Module A M] [AddCommGroup V] [Module L V]

/-- An injective rational evaluation whose image consists of the
regular multiples of a nonzero vector gives a unique frame above that vector. -/
theorem rationalLineFrame_of_range (q : A →+* L) (hq : Function.Injective q) (F : M →ₛₗ[q] V)
    (hF : Function.Injective F) (w : V) (hw : w ≠ 0)
    (hRange : Set.range F = Set.range (fun a : A => q a • w)) :
    ∃ s : M, F s = w ∧ Function.Bijective (fun a : A => a • s) := by
  have hwRange : w ∈ Set.range F := by
    rw [hRange]
    refine ⟨1, ?_⟩
    change q 1 • w = w
    rw [map_one, one_smul]
  obtain ⟨s, hs⟩ := hwRange
  refine ⟨s, hs, ?_, ?_⟩
  · intro a b h
    have h' : q a • w = q b • w := by
      have he := congrArg F h
      simpa only [F.map_smulₛₗ, hs] using he
    have hZero : (q a - q b) • w = 0 := by rw [sub_smul, h', sub_self]
    exact hq (sub_eq_zero.mp ((smul_eq_zero.mp hZero).resolve_right hw))
  · intro x
    have hx : F x ∈ Set.range (fun a : A => q a • w) := by
      rw [← hRange]
      exact ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, hF ?_⟩
    rw [F.map_smulₛₗ, hs]
    exact ha

end Uniruledness.AbelianCover
