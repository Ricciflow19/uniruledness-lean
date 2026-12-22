import Uniruledness.AbelianCover.ToricCartierChernCocycles
import Uniruledness.AppendixA.LaurentOrders
import Uniruledness.AppendixA.WallTransitions

/-!
# Logarithmic differentials of wall transition units
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential LaurentPolynomial Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

/-- The logarithmic differential is additive on the group of units
with multiplication written as addition. -/
def unitDLogAddHom {A : Type*} [CommRing A] [Algebra K A] :
    Additive Aˣ →+ Ω[A⁄K] where
  toFun u := unitDLog K u.toMul
  map_zero' := unitDLog_one K
  map_add' u v := unitDLog_mul K u.toMul v.toMul

theorem unitDLog_zpow {A : Type*} [CommRing A] [Algebra K A] (u : Aˣ) (n : ℤ) :
    unitDLog K (u ^ n) = n • unitDLog K u :=
  map_zsmul (unitDLogAddHom K) n (Additive.ofMul u)

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The logarithmic differential of a Laurent transition unit is the
order of that unit times the logarithmic differential of the coordinate. -/
theorem laurentUnit_dlog_eq_order (u : (LaurentPolynomial K)ˣ) :
    unitDLog K u = orderAtChartOrigin K (u : LaurentPolynomial K) •
      unitDLog K (laurentAxisUnits K (Multiplicative.ofAdd (1 : ℤ))) := by
  obtain ⟨c, n, hc, hu⟩ := laurentUnit_monomial K u
  let A := LaurentPolynomial K
  let C₀ := Units.map (algebraMap K A).toMonoidHom (Units.mk0 c hc)
  let ax := laurentAxisUnits K
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hC : unitDLog K C₀ = 0 := by
    change (↑C₀⁻¹ : A) • D K A (algebraMap K A c) = 0
    rw [Derivation.map_algebraMap, smul_zero]
  have hAx : ax (Multiplicative.ofAdd n) = ax z ^ n := by
    have hn : Multiplicative.ofAdd n = z ^ n := by
      change n = n • (1 : ℤ)
      simp
    rw [hn, map_zpow]
  have hUnit : u = C₀ * ax (Multiplicative.ofAdd n) := by
    apply Units.ext
    change (u : A) = algebraMap K A c * T n
    rw [← LaurentPolynomial.C_eq_algebraMap]
    exact hu
  have hOrder : orderAtChartOrigin K (u : A) = n := by
    rw [hu, orderAtChartOrigin_C_mul_T K c hc n]
  rw [hOrder, hUnit, unitDLog_mul, hC, zero_add, hAx, unitDLog_zpow] <;> rfl

end

end Uniruledness.AbelianCover
