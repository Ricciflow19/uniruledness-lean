import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Height

/-!
# Local rings of normal integral curves are valuation rings
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Order

/-- In a domain of Krull dimension at most one, every nonzero prime is maximal. -/
theorem domain_dimensionLEOne_of_krullDimLEOne (R : Type*) [CommRing R] [IsDomain R]
    [Ring.KrullDimLE 1 R] : Ring.DimensionLEOne R := by
  have hDim : ringKrullDim R ≤ (1 : WithBot ℕ∞) := (Ring.krullDimLE_iff (R := R)).mp inferInstance
  letI : FiniteRingKrullDim R := finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr ⟨
    (fun hh => by
      have hp := ringKrullDim_nonneg_of_nontrivial (R := R)
      change ringKrullDim R = ⊥ at hh
      rw [hh] at hp
      norm_num at hp),
    (fun hh => by
      change ringKrullDim R = ⊤ at hh
      rw [hh] at hDim
      norm_num at hDim
      exact ENat.natCast_ne_top 1 (WithBot.coe_inj.mp hDim))⟩
  exact ⟨fun {p} hp hPrime => by
    letI := hPrime
    have hp1 : (1 : ℕ∞) ≤ p.height := Order.one_le_iff_ne_zero.mpr
      (fun hh => hp (Ideal.height_eq_zero_iff_eq_bot.mp hh))
    have hle := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
    have he : (p.height : WithBot ℕ∞) = ringKrullDim R :=
      le_antisymm hle (hDim.trans (WithBot.coe_le_coe.mpr hp1))
    exact Ideal.isMaximal_of_height_eq_ringKrullDim he⟩

/-- A one-dimensional or zero-dimensional Noetherian integrally
closed local domain is a valuation ring, with the field case allowed. -/
theorem normalLocalDomain_valuationRing (R : Type*) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [IsIntegrallyClosed R] :
    ValuationRing R := by
  by_cases hfield : IsField R
  · letI : Field R := hfield.toField
    exact ValuationRing.of_field R
  · letI : Ring.DimensionLEOne R := domain_dimensionLEOne_of_krullDimLEOne R
    letI : IsDedekindRing R := IsDedekindRing.mk
    letI : IsDedekindDomain R := IsDedekindDomain.mk
    exact ((IsDiscreteValuationRing.TFAE R hfield).out 3 2).mp (inferInstance : IsDedekindDomain R)

/-- Integrally closed stalks of an integral locally Noetherian curve
satisfy the valuation-ring hypothesis needed to extend its rational
functions. -/
theorem normalIntegralCurve_stalk_valuationRing
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X]
    (hDim : ∀ x : X, coheight x ≤ 1)
    (hNormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  letI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le (hDim x)
  letI := hNormal x
  exact normalLocalDomain_valuationRing (X.presheaf.stalk x)

end Uniruledness.AbelianCover
