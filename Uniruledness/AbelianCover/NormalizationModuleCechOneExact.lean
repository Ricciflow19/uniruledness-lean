import Uniruledness.AbelianCover.ExplicitNormalizationCechExactness
import Uniruledness.AbelianCover.ToricModuleCechLiftingComparison

/-!
# Intrinsic first Čech exactness on the normalization's pullback cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Čech cochains of a pushforward on a cover are exactly the cochains of
the original module on the preimage cover. -/
theorem pushforward_moduleCechOneExact_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*}
    (U : ι → Y.Opens) (M : X.Modules) :
    ModuleCechOneExact U ((Scheme.Modules.pushforward f).obj M) ↔
      ModuleCechOneExact (fun i => f ⁻¹ᵁ U i) M := by
  rfl

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationModuleCechBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 3300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The structure module of the normalization satisfies the intrinsic
degree-one Čech criterion on the pullbacks of the eight toric charts. -/
theorem normalization_structureModule_moduleCechOneExact {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    let N := toricKummerCover K (hBranchRatio K)
    let f := toricKummerCoverMap K (hBranchRatio K)
    ModuleCechOneExact (fun i => f ⁻¹ᵁ toricCechChartOpen K i) (structureModule N) := by
  let N := toricKummerCover K (hBranchRatio K)
  let f := toricKummerCoverMap K (hBranchRatio K)
  let M := structureModule N
  apply (pushforward_moduleCechOneExact_iff f (toricCechChartOpen K) M).mp
  apply toricModuleCechOneExact_of_section_complex K
  exact normalizationCech_exact_one K hζ

end Uniruledness.AbelianCover
