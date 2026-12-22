import Uniruledness.AppendixA.CartierCocycles

/-!
# Cartier classes modulo changes of chart frames

Units on a maximal chart are scalars. Consequently the frame changes of
rank-one cocycles preserve character exponents. This gives a classification
of cocycles on the maximal-chart cover in the integral basis `P, Q, H`.
-/

namespace Uniruledness.AppendixA

universe u
variable (R : Type u) [CommRing R] [IsDomain R]

theorem maximalChartUnit_exponent_eq_zero (i : MaximalChart) (z : (ChartRing R (chartFacets i))ˣ) :
    chartUnitExponent R z = 0 := by
  apply character_eq_of_chartPairings_eq i
  intro a ha
  rw [chartUnitExponent_vanishes R z a ha, map_zero]

theorem maximalChartUnit_eq_scalar (i : MaximalChart) (z : (ChartRing R (chartFacets i))ˣ) :
    z = chartMonomialUnit R ⟨chartUnitScalar R z, 0, by simp⟩ := by
  apply ToricUnitCocycle.unit_eq_of_scalar_of_exponent
  · rw [chartUnitScalar_monomial]
  · rw [chartUnitExponent_monomial, maximalChartUnit_exponent_eq_zero]

namespace ToricUnitCocycle

variable {R}

/-- Isomorphism by rescaling the local frames by units of the maximal charts.
Those units are constant by `maximalChartUnit_eq_scalar`. -/
def ScalarGauge (c d : ToricUnitCocycle R) : Prop :=
  ∃ a : MaximalChart → Rˣ, ∀ i j,
    c.unit i j = chartMonomialUnit R ⟨a i / a j, 0, by simp⟩ * d.unit i j

theorem scalarGauge_iff_exponents (c d : ToricUnitCocycle R) :
    ScalarGauge c d ↔ ∀ i j, c.exponent i j = d.exponent i j := by
  constructor
  · rintro ⟨u, hu⟩ i j
    simpa only [exponent, chartUnitExponent_mul, chartUnitExponent_monomial, zero_add] using
      congrArg (chartUnitExponent R) (hu i j)
  · intro he
    refine ⟨fun i => c.scalar i 0 / d.scalar i 0, fun i j => ?_⟩
    apply unit_eq_of_scalar_of_exponent
    · rw [chartUnitScalar_mul, chartUnitScalar_monomial]
      change c.scalar i j =
        (c.scalar i 0 / d.scalar i 0) / (c.scalar j 0 / d.scalar j 0) * d.scalar i j
      rw [c.scalar_eq_div i j, d.scalar_eq_div i j]
      symm
      calc
        _ = (c.scalar i 0 / c.scalar j 0) *
            ((d.scalar i 0 / d.scalar i 0) * (d.scalar j 0 / d.scalar j 0)) := by
          simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
          ac_rfl
        _ = _ := by simp
    · simpa only [exponent, chartUnitExponent_mul, chartUnitExponent_monomial, zero_add] using he i j

noncomputable def coordinates (c : ToricUnitCocycle R) : Ray := classCoordinates c.invariantDivisor

theorem exponents_eq_iff_coordinates (c d : ToricUnitCocycle R) :
    (∀ i j, c.exponent i j = d.exponent i j) ↔ c.coordinates = d.coordinates := by
  constructor
  · intro h
    apply congrArg classCoordinates
    funext a
    unfold invariantDivisor
    rw [h]
  · intro h i j
    obtain ⟨m, hm⟩ := (classCoordinates_eq_iff_principalDifference d.invariantDivisor c.invariantDivisor).mp h
    rw [← c.exponent_invariantDivisor, ← d.exponent_invariantDivisor, exponent_divisor, exponent_divisor, hm]
    simp only [divisorLocalCharacter_add, divisorLocalCharacter_principal]
    abel

theorem scalarGauge_iff_coordinates (c d : ToricUnitCocycle R) :
    c.ScalarGauge d ↔ c.coordinates = d.coordinates :=
  (scalarGauge_iff_exponents c d).trans (exponents_eq_iff_coordinates c d)

theorem scalarGauge_invariantDivisor (c : ToricUnitCocycle R) :
    c.ScalarGauge (divisorUnitCocycle R c.invariantDivisor) :=
  ⟨fun i => c.scalar i 0, c.unit_eq_scalar_mul_invariantDivisor⟩

@[simp] theorem coordinates_divisor (d : InvariantDivisor) :
    (divisorUnitCocycle R d).coordinates = classCoordinates d :=
  classCoordinates_invariantDivisor_divisor d

theorem scalarGauge_divisor_iff_principalDifference (d e : InvariantDivisor) :
    (divisorUnitCocycle R e).ScalarGauge (divisorUnitCocycle R d) ↔
      ∃ m : Character, e = d + principalCharacterCoefficients m := by
  rw [scalarGauge_iff_coordinates, coordinates_divisor, coordinates_divisor,
    classCoordinates_eq_iff_principalDifference]

noncomputable def tensor (c d : ToricUnitCocycle R) : ToricUnitCocycle R where
  unit i j := c.unit i j * d.unit i j
  cocycle i j k s hi hj hk := by
    simp only [map_mul]
    rw [mul_mul_mul_comm, c.cocycle i j k hi hj hk, d.cocycle i j k hi hj hk]

@[simp] theorem exponent_tensor (c d : ToricUnitCocycle R) (i j : MaximalChart) :
    (c.tensor d).exponent i j = c.exponent i j + d.exponent i j :=
  chartUnitExponent_mul R _ _

theorem invariantDivisor_tensor (c d : ToricUnitCocycle R) :
    (c.tensor d).invariantDivisor = c.invariantDivisor + d.invariantDivisor := by
  funext a
  simp only [invariantDivisor, exponent_tensor, map_add, Pi.add_apply]

theorem coordinates_tensor (c d : ToricUnitCocycle R) :
    (c.tensor d).coordinates =
      ⟨c.coordinates.x + d.coordinates.x, c.coordinates.y + d.coordinates.y, c.coordinates.z + d.coordinates.z⟩ := by
  simp only [coordinates, invariantDivisor_tensor, classCoordinates, Pi.add_apply, Ray.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem scalarGauge_tensor {c c' d d' : ToricUnitCocycle R}
    (hc : c.ScalarGauge c') (hd : d.ScalarGauge d') :
    (c.tensor d).ScalarGauge (c'.tensor d') := by
  rw [scalarGauge_iff_coordinates] at hc hd ⊢
  rw [coordinates_tensor, coordinates_tensor, hc, hd]

end ToricUnitCocycle

def chartCocycleSetoid : Setoid (ToricUnitCocycle R) where
  r := ToricUnitCocycle.ScalarGauge
  iseqv := ⟨fun c => (c.scalarGauge_iff_coordinates c).mpr rfl,
    fun {c d} h => (d.scalarGauge_iff_coordinates c).mpr ((c.scalarGauge_iff_coordinates d).mp h).symm,
    fun {a b c} h₁ h₂ => (a.scalarGauge_iff_coordinates c).mpr
      (((a.scalarGauge_iff_coordinates b).mp h₁).trans ((b.scalarGauge_iff_coordinates c).mp h₂))⟩

/-- Cartier classes represented by gluing rank-one frames on the maximal chart cover. -/
abbrev ChartCartierClass := Quotient (chartCocycleSetoid R)

noncomputable def chartCartierCoordinates : ChartCartierClass R → Ray :=
  Quotient.lift ToricUnitCocycle.coordinates (fun _ _ h => (ToricUnitCocycle.scalarGauge_iff_coordinates _ _).mp h)

theorem chartCartierCoordinates_injective : Function.Injective (chartCartierCoordinates R) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun a b h => ?_)
  exact Quotient.sound ((a.scalarGauge_iff_coordinates b).mpr h)

theorem chartCartierCoordinates_surjective : Function.Surjective (chartCartierCoordinates R) := by
  intro p
  refine ⟨Quotient.mk _ (divisorUnitCocycle R (liftCoordinates p)), ?_⟩
  change (divisorUnitCocycle R (liftCoordinates p)).coordinates = p
  rw [ToricUnitCocycle.coordinates_divisor, classCoordinates_lift]

/-- The quotient of chart cocycles by changes of frame has exactly three integer coordinates. -/
noncomputable def chartCartierCoordinatesEquiv : ChartCartierClass R ≃ Ray :=
  Equiv.ofBijective (chartCartierCoordinates R)
    ⟨chartCartierCoordinates_injective R, chartCartierCoordinates_surjective R⟩

end Uniruledness.AppendixA
