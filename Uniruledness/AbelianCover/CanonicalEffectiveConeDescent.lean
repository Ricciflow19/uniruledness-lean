import Uniruledness.AppendixA.ToricGeometricCones

/-!
# Descending the obstruction to pseudoeffectivity
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u v

noncomputable section

variable (K : Type u) [Field K]
variable {V : Type v} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

set_option backward.isDefEq.respectTransparency false in
/-- A continuous descent map sending effective classes to the base effective
cone rules out pseudoeffectivity of a class mapping to a positive multiple of 3L. -/
theorem notMem_closure_of_canonical_effective_descent (E : Set V) (z : V)
    (N : V →L[ℝ] RealCartierCoordinates)
    (hEff : Set.MapsTo N E (realEffectiveLineBundleCone K : Set RealCartierCoordinates))
    (d : ℝ) (hd : 0 < d) (hz : N z = d • threeL.toRealCoordinates) :
    z ∉ closure E := by
  intro he
  have hc := (realEffectiveLineBundleCone_isClosed K).preimage N.continuous
  have h : N z ∈ (realEffectiveLineBundleCone K : Set RealCartierCoordinates) :=
    closure_minimal hEff hc he
  rw [hz, realEffectiveLineBundleCone_eq] at h
  have hL : threeL = ⟨-3, 0, 2⟩ := by decide
  rw [hL] at h
  change (d * (-3), d * 0, d * 2) ∈ realEffectiveBoundaryCone at h
  have h₂ := ((mem_realEffectiveBoundaryCone_iff _ _ _).mp h).2.1
  linarith

end

end Uniruledness.AbelianCover
