import Uniruledness.AbelianCover.BranchAlgebraGround
import Uniruledness.AbelianCover.NormalizationMixedChart

/-!
# Smoothness of a transverse mixed branch algebra
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

variable {K A : Type u} [Field K] [CharZero K] [CommRing A] [Algebra K A]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Smoothness of the mixed coordinates transfers to the branch
algebra over the ground field. -/
theorem mixedBranchAlgebra_smooth (s : Fin 4 → A)
    (π : Equiv.Perm (Fin 4)) (v : Aˣ) (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (J : Finset (Fin 3))
    (hr : ∀ i ∈ J, r i = branchLocalRatio (s ∘ π) v i)
    (hUnit : ∀ i ∉ J, IsUnit (branchLocalRatio (s ∘ π) v i))
    [Etale (cubeChartCoordinateMap K A r)] :
    Algebra.Smooth K (BranchAlgebra s) := by
  let b := branchLocalRatio (s ∘ π) v
  let P := CubicRootAlgebra b
  have h₃ : IsUnit (3 : A) := by
    have h : IsUnit (algebraMap K A (3 : K)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (3 : K) ≠ 0)).map (algebraMap K A)
    simpa only [map_ofNat] using h
  letI : Algebra.Smooth K P := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp (mixedChart_smooth K A b r J hr hUnit h₃))
  let E : BranchAlgebra s ≃ₐ[K] P := (branchMixedModelEquiv s π v hv).restrictScalars K
  exact Algebra.Smooth.of_equiv E.symm

end Uniruledness.AbelianCover
