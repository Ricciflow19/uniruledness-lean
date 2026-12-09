import Uniruledness.AppendixA.ToricDescendedLineBundles
import Uniruledness.AppendixA.ToricGeometricSections

/-!
# Vanishing of global sections of the negative multiples of H
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K]

/-- The toric line bundle with invariant divisor `-k D₅`. -/
noncomputable def negativeHLineBundle (k : ℤ) : (toricScheme K).Modules :=
  cocycleGluedModule K (divisorUnitCocycle K (liftCoordinates ⟨0, 0, -k⟩))

/-- The negative multiple of H has no nonzero global section. -/
theorem negativeHGlobalSection_eq_zero (k : ℤ) (hk : 0 < k)
    (s : Γ(negativeHLineBundle K k, ⊤)) : s = 0 := by
  let c := divisorUnitCocycle K (liftCoordinates ⟨0, 0, -k⟩)
  let M := cocycleGluedModule K c
  change (s : Γ(M, ⊤)) = 0
  by_contra h
  have he := lineBundleCoordinates_effective_of_nonzero_section K M
    (cocycleGluedModule_hasLocalFrames K c) s h
  change 0 ≤ (effectiveCoordinates (lineBundleCoordinates K (cocycleGluedModule K c)
    (cocycleGluedModule_hasLocalFrames K c))).x ∧ _ at he
  rw [cocycleGluedModule_lineBundleCoordinates] at he
  have hc : c.coordinates = ⟨0, 0, -k⟩ :=
    (ToricUnitCocycle.coordinates_divisor _).trans (classCoordinates_lift _)
  rw [hc] at he
  exact (not_le.mpr hk) (by simpa [effectiveCoordinates] using he.1)

end Uniruledness.AbelianCover
