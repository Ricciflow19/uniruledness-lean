import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Operations

/-!
# Descent of a submodule inside a fixed rational module
-/

namespace Uniruledness.AbelianCover

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

/-- A vector belongs to a submodule when its denominators can be
cleared on principal opens which cover the affine spectrum. -/
theorem submodule_mem_of_principal_cover (M : Submodule A V) (s : Set A)
    (hCover : Ideal.span s = ⊤) (x : V)
    (hLocal : ∀ r ∈ s, ∃ n : ℕ, r ^ n • x ∈ M) : x ∈ M := by
  let I : Ideal A := M.comap (LinearMap.toSpanSingleton A V x)
  have hRadical : Ideal.span s ≤ I.radical := by
    apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨n, hn⟩ := hLocal r hr
    exact Ideal.mem_radical.mpr ⟨n, hn⟩
  have hOne : 1 ∈ I.radical := hRadical (by rw [hCover]; exact Submodule.mem_top)
  obtain ⟨n, hn⟩ := Ideal.mem_radical.mp hOne
  change (1 : A) ^ n • x ∈ M at hn
  simpa only [one_pow, one_smul] using hn

/-- If two lattices inside a fixed module have the same localized
membership on a principal cover, they agree on the whole affine. -/
theorem submodule_eq_of_principal_cover (M N : Submodule A V) (s : Set A)
    (hCover : Ideal.span s = ⊤)
    (hLocal : ∀ r ∈ s, ∀ x : V,
      (∃ n : ℕ, r ^ n • x ∈ M) ↔ ∃ n : ℕ, r ^ n • x ∈ N) : M = N := by
  ext x
  constructor
  · intro hx
    exact submodule_mem_of_principal_cover N s hCover x (fun r hr =>
      (hLocal r hr x).mp ⟨0, by simpa only [pow_zero, one_smul] using hx⟩)
  · intro hx
    exact submodule_mem_of_principal_cover M s hCover x (fun r hr =>
      (hLocal r hr x).mpr ⟨0, by simpa only [pow_zero, one_smul] using hx⟩)

end Uniruledness.AbelianCover
