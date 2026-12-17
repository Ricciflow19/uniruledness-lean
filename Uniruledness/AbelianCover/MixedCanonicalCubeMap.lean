import Uniruledness.AbelianCover.FractionCanonicalCubeMap
import Uniruledness.AbelianCover.MixedCanonicalFractionLattice

/-!
# The image of the mixed chart's canonical cube
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Module
open scoped BigOperators TensorProduct

universe u

noncomputable section

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]
variable (s : Fin 4 → A) (π : Equiv.Perm (Fin 4)) (v : Aˣ)

private abbrev P := CubicRootAlgebra (branchLocalRatio (s ∘ π) v)

variable (L : Type u) [Field L] [Algebra K L]
variable [IsDomain (P A s π v)] [Algebra (P A s π v) L]
variable [IsScalarTower K (P A s π v) L] [IsFractionRing (P A s π v) L]

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual mixed chart cube embeds in the fraction field. The
pulled-back base wedge with the branch correction generates its image. -/
theorem mixedCanonicalCubeMap_injective_range (hv : s (π 3) = (v : A))
    (r : Fin 3 → A) (J : Finset (Fin 3)) (hr : ∀ j ∈ J, r j = branchLocalRatio (s ∘ π) v j)
    (hUnit : ∀ j ∉ J, IsUnit (branchLocalRatio (s ∘ π) v j)) (h3 : IsUnit (3 : A))
    [Etale (cubeChartCoordinateMap K A r)] (b : Basis (Fin 3) A Ω[A⁄K])
    (he : ∀ j, algebraMap A (P A s π v) (s j) ≠ 0) :
    let B := P A s π v
    let W := ⋀[L]^3 Ω[L⁄K]
    let V := W ⊗[L] (W ⊗[L] W)
    letI : Module B V := Module.compHom V (algebraMap B L)
    let Φ := fractionCanonicalCubeMap K B L 3
    let p := KaehlerDifferential.mapBaseChange K A B
    let w := exteriorPower.ιMulti L 3 (fun j =>
      KaehlerDifferential.map K K B L (p ((b.baseChange B) j)))
    let e := (∏ j : Fin 4, algebraMap A B (s j)) ^ 2
    Function.Injective Φ ∧ Φ.range =
      Submodule.span B {((algebraMap B L e)⁻¹) • (w ⊗ₜ[L] (w ⊗ₜ[L] w))} := by
  obtain ⟨c, hc⟩ := mixedCanonicalFractionLattice_eq K A s π v L hv r J hr hUnit h3 b he
  obtain ⟨hInj, hRange⟩ := fractionCanonicalCubeMap_injective_range K (P A s π v) L c
  refine ⟨hInj, hRange.trans ?_⟩
  rw [topExteriorPowerCubeEquiv_apply_one]
  exact hc

end

end Uniruledness.AbelianCover
