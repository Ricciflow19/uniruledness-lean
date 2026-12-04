import Mathlib.Tactic.Group
import Uniruledness.AppendixA.ChartUnits
import Uniruledness.AppendixA.EffectiveDivisors

/-!
# Cartier classes on the toric chart cover

Transition units of a line bundle trivialized on the eight maximal charts
have scalar and character components. Taking exponent differences against
one chart recovers an invariant divisor. The scalar component is a change
of the chosen chart frames.
-/

namespace Uniruledness.AppendixA

universe u

variable (R : Type u) [CommRing R]

abbrev chartOverlap (i j : MaximalChart) : Finset (Fin 6) :=
  chartFacets i ∩ chartFacets j

/-- Restrict a unit on the overlap to a face contained in both charts. -/
noncomputable def restrictOverlapUnit {i j : MaximalChart} {s : Finset (Fin 6)}
    (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j) :
    (ChartRing R (chartOverlap i j))ˣ →* (ChartRing R s)ˣ :=
  Units.map (restrictChartRing R (Finset.subset_inter hi hj)).toMonoidHom

/-- Rank-one gluing data in the chosen trivializations on the maximal charts. -/
structure ToricUnitCocycle where
  unit (i j : MaximalChart) : (ChartRing R (chartOverlap i j))ˣ
  cocycle (i j k : MaximalChart) {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i)
      (hj : s ⊆ chartFacets j) (hk : s ⊆ chartFacets k) :
    restrictOverlapUnit R hi hj (unit i j) * restrictOverlapUnit R hj hk (unit j k) =
      restrictOverlapUnit R hi hk (unit i k)

/-- The rank-one cocycle of an invariant divisor. -/
noncomputable def divisorUnitCocycle (d : InvariantDivisor) : ToricUnitCocycle R where
  unit i j := divisorTransition R d Finset.inter_subset_left Finset.inter_subset_right
  cocycle i j k s hi hj hk := by
    simp only [restrictOverlapUnit, divisorTransition_restrict]
    exact divisorTransition_cocycle R d hi hj hk

namespace ToricUnitCocycle

variable {R} [IsDomain R]

noncomputable def exponent (c : ToricUnitCocycle R) (i j : MaximalChart) : Character :=
  chartUnitExponent R (c.unit i j)

noncomputable def scalar (c : ToricUnitCocycle R) (i j : MaximalChart) : Rˣ :=
  chartUnitScalar R (c.unit i j)

theorem exponent_cocycle (c : ToricUnitCocycle R) (i j k : MaximalChart) :
    c.exponent i j + c.exponent j k = c.exponent i k := by
  have h := c.cocycle i j k (s := ∅) (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
  simpa only [exponent, restrictOverlapUnit, chartUnitExponent_mul, chartUnitExponent_restrict] using
    congrArg (chartUnitExponent R) h

theorem scalar_cocycle (c : ToricUnitCocycle R) (i j k : MaximalChart) :
    c.scalar i j * c.scalar j k = c.scalar i k := by
  have h := c.cocycle i j k (s := ∅) (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
  simpa only [scalar, restrictOverlapUnit, chartUnitScalar_mul, chartUnitScalar_restrict] using
    congrArg (chartUnitScalar R) h

theorem exponent_eq_sub (c : ToricUnitCocycle R) (i j : MaximalChart) :
    c.exponent i j = c.exponent i 0 - c.exponent j 0 :=
  eq_sub_of_add_eq (c.exponent_cocycle i j 0)

theorem scalar_eq_div (c : ToricUnitCocycle R) (i j : MaximalChart) :
    c.scalar i j = c.scalar i 0 / c.scalar j 0 := by
  rw [← c.scalar_cocycle i j 0]
  group

theorem rayPairing_exponent_eq_zero (c : ToricUnitCocycle R) (i j : MaximalChart)
    {a : Fin 6} (ha : a ∈ chartOverlap i j) : rayPairing a (c.exponent i j) = 0 :=
  chartUnitExponent_vanishes R (c.unit i j) a ha

theorem exponent_weights_agree (c : ToricUnitCocycle R) {i j : MaximalChart}
    {a : Fin 6} (hi : a ∈ chartFacets i) (hj : a ∈ chartFacets j) :
    rayPairing a (c.exponent i 0) = rayPairing a (c.exponent j 0) := by
  have hz := c.rayPairing_exponent_eq_zero i j (Finset.mem_inter.mpr ⟨hi, hj⟩)
  rw [c.exponent_eq_sub i j, map_sub, sub_eq_zero] at hz
  exact hz

/-- The divisor obtained from the compatible ray weights of the cocycle. -/
noncomputable def invariantDivisor (c : ToricUnitCocycle R) : InvariantDivisor :=
  fun a => rayPairing a (c.exponent (exists_maximalChart_ray a).choose 0)

theorem invariantDivisor_eq_weight (c : ToricUnitCocycle R) (i : MaximalChart)
    {a : Fin 6} (ha : a ∈ chartFacets i) :
    c.invariantDivisor a = rayPairing a (c.exponent i 0) :=
  c.exponent_weights_agree (exists_maximalChart_ray a).choose_spec ha

theorem localCharacter_invariantDivisor (c : ToricUnitCocycle R) (i : MaximalChart) :
    divisorLocalCharacter c.invariantDivisor i = c.exponent i 0 := by
  apply character_eq_of_chartPairings_eq i
  intro a ha
  rw [divisorLocalCharacter_pairing _ i ha, c.invariantDivisor_eq_weight i ha]

@[simp] theorem exponent_divisor (d : InvariantDivisor) (i j : MaximalChart) :
    (divisorUnitCocycle R d).exponent i j = divisorLocalCharacter d i - divisorLocalCharacter d j := by
  unfold exponent divisorUnitCocycle divisorTransition
  exact chartUnitExponent_characterUnit R _ _

@[simp] theorem scalar_divisor (d : InvariantDivisor) (i j : MaximalChart) :
    (divisorUnitCocycle R d).scalar i j = 1 := by
  unfold scalar divisorUnitCocycle divisorTransition
  exact chartUnitScalar_characterUnit R _ _

theorem invariantDivisor_divisor_principal (d : InvariantDivisor) :
    d = (divisorUnitCocycle R d).invariantDivisor +
      principalCharacterCoefficients (divisorLocalCharacter d 0) := by
  funext a
  obtain ⟨i, hi⟩ := exists_maximalChart_ray a
  change d a = (divisorUnitCocycle R d).invariantDivisor a +
    rayPairing a (divisorLocalCharacter d 0)
  rw [invariantDivisor_eq_weight _ i hi, exponent_divisor, map_sub, divisorLocalCharacter_pairing _ i hi]
  abel

theorem classCoordinates_invariantDivisor_divisor (d : InvariantDivisor) :
    classCoordinates (divisorUnitCocycle R d).invariantDivisor = classCoordinates d :=
  ((classCoordinates_eq_iff_principalDifference _ _).mpr
    ⟨_, invariantDivisor_divisor_principal (R := R) d⟩).symm

theorem exponent_invariantDivisor (c : ToricUnitCocycle R) (i j : MaximalChart) :
    (divisorUnitCocycle R c.invariantDivisor).exponent i j = c.exponent i j := by
  rw [exponent_divisor, c.localCharacter_invariantDivisor, c.localCharacter_invariantDivisor,
    c.exponent_eq_sub i j]

theorem unit_eq_of_scalar_of_exponent {s : Finset (Fin 6)} {z w : (ChartRing R s)ˣ}
    (hs : chartUnitScalar R z = chartUnitScalar R w) (he : chartUnitExponent R z = chartUnitExponent R w) :
    z = w := by
  let a := (chartUnitEquiv R).symm z
  let b := (chartUnitEquiv R).symm w
  apply (chartUnitEquiv R).symm.injective
  change a = b
  have h₁ : a.scalar = b.scalar := hs
  have h₂ : a.exponent = b.exponent := he
  cases a
  cases b
  congr

/-- The cocycle of any chart-trivialized bundle is the invariant-divisor cocycle
after rescaling the frames by the scalar components relative to chart zero. -/
theorem unit_eq_scalar_mul_invariantDivisor (c : ToricUnitCocycle R) (i j : MaximalChart) :
    c.unit i j = chartMonomialUnit R ⟨c.scalar i 0 / c.scalar j 0, 0, by simp⟩ *
      (divisorUnitCocycle R c.invariantDivisor).unit i j := by
  apply unit_eq_of_scalar_of_exponent
  · change c.scalar i j = _
    rw [chartUnitScalar_mul, chartUnitScalar_monomial]
    change c.scalar i j = (c.scalar i 0 / c.scalar j 0) * (divisorUnitCocycle R c.invariantDivisor).scalar i j
    rw [scalar_divisor, mul_one, c.scalar_eq_div]
  · change c.exponent i j = _
    rw [chartUnitExponent_mul, chartUnitExponent_monomial]
    change c.exponent i j = 0 + (divisorUnitCocycle R c.invariantDivisor).exponent i j
    rw [zero_add, exponent_invariantDivisor]

end ToricUnitCocycle

end Uniruledness.AppendixA
