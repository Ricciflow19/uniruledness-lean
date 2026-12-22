import Uniruledness.AppendixA.CartierClasses
import Uniruledness.AppendixA.ChartGeneration

/-!
# Sections of arbitrary chart cocycles

Rescaling chart frames transports compatible sections. The effective and
chart-generating classes therefore depend only on the three Cartier
coordinates.
-/

namespace Uniruledness.AppendixA

universe u
variable {R : Type u} [CommRing R]

theorem chartMonomialUnit_zero_exponent (c : Rˣ) (s : Finset (Fin 6)) :
    (chartMonomialUnit R (s := s) ⟨c, 0, by simp⟩ : ChartRing R s) = algebraMap R (ChartRing R s) (c : R) :=
  chartMonomialUnit_val R ⟨c, 0, by simp⟩

namespace ToricUnitCocycle

variable [IsDomain R]

/-- Compatible regular functions in the frames of an arbitrary chart cocycle. -/
structure Section (c : ToricUnitCocycle R) where
  onChart (i : MaximalChart) : ChartRing R (chartFacets i)
  compatible (i j : MaximalChart) :
    (c.unit i j : ChartRing R (chartOverlap i j)) *
        restrictChartRing R Finset.inter_subset_right (onChart j) =
      restrictChartRing R Finset.inter_subset_left (onChart i)

variable {c d : ToricUnitCocycle R}

/-- Change coordinates in each chart frame by its prescribed scalar unit. -/
noncomputable def Section.changeFrame (a : MaximalChart → Rˣ)
    (h : ∀ i j, c.unit i j = chartMonomialUnit R ⟨a i / a j, 0, by simp⟩ * d.unit i j)
    (σ : Section d) : Section c where
  onChart i := algebraMap R _ (a i : R) * σ.onChart i
  compatible i j := by
    let S := ChartRing R (chartOverlap i j)
    let ρ : R →+* S := algebraMap R S
    rw [h i j, Units.val_mul, chartMonomialUnit_zero_exponent, map_mul, map_mul,
      AlgHom.commutes, AlgHom.commutes]
    have ha : ((a i / a j : Rˣ) : R) * (a j : R) = (a i : R) := by
      rw [← Units.val_mul, div_mul_cancel]
    change (ρ ↑(a i / a j) * (d.unit i j : S)) *
        (ρ (a j : R) * restrictChartRing R Finset.inter_subset_right (σ.onChart j)) =
      ρ (a i : R) * restrictChartRing R Finset.inter_subset_left (σ.onChart i)
    calc
      _ = (ρ ↑(a i / a j) * ρ (a j : R)) *
          ((d.unit i j : S) * restrictChartRing R Finset.inter_subset_right (σ.onChart j)) := by ac_rfl
      _ = _ := by rw [← map_mul, ha, σ.compatible]

noncomputable def Section.scale (σ : Section c) (k : R) : Section c where
  onChart i := algebraMap R _ k * σ.onChart i
  compatible i j := by
    rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mul_left_comm, σ.compatible]

def HasNonzeroSection (c : ToricUnitCocycle R) : Prop :=
  ∃ σ : Section c, ∃ i, σ.onChart i ≠ 0

def HasChartGenerators (c : ToricUnitCocycle R) : Prop :=
  ∀ i, ∃ σ : Section c, σ.onChart i = 1

theorem ScalarGauge.hasNonzeroSection (h : c.ScalarGauge d) (hd : d.HasNonzeroSection) :
    c.HasNonzeroSection := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨σ, i, hi⟩ := hd
  refine ⟨σ.changeFrame a ha, i, ?_⟩
  exact mul_ne_zero (Units.ne_zero (Units.map (algebraMap R (ChartRing R (chartFacets i))).toMonoidHom (a i))) hi

theorem ScalarGauge.symm {c d : ToricUnitCocycle R} (h : c.ScalarGauge d) : d.ScalarGauge c :=
  (d.scalarGauge_iff_coordinates c).mpr ((c.scalarGauge_iff_coordinates d).mp h).symm

theorem ScalarGauge.hasNonzeroSection_iff (h : c.ScalarGauge d) :
    c.HasNonzeroSection ↔ d.HasNonzeroSection :=
  ⟨h.symm.hasNonzeroSection, h.hasNonzeroSection⟩

omit [IsDomain R] in
theorem ScalarGauge.hasChartGenerators (h : c.ScalarGauge d) (hd : d.HasChartGenerators) :
    c.HasChartGenerators := by
  obtain ⟨a, ha⟩ := h
  intro i
  obtain ⟨σ, hi⟩ := hd i
  refine ⟨(σ.changeFrame a ha).scale (↑(a i)⁻¹ : R), ?_⟩
  change algebraMap R _ (↑(a i)⁻¹ : R) * (algebraMap R _ (a i : R) * σ.onChart i) = 1
  rw [hi, mul_one, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

theorem ScalarGauge.hasChartGenerators_iff (h : c.ScalarGauge d) :
    c.HasChartGenerators ↔ d.HasChartGenerators :=
  ⟨h.symm.hasChartGenerators, h.hasChartGenerators⟩

/-- For an invariant divisor, the generic cocycle section is the toric Cartier section. -/
def divisorSectionEquiv (d : InvariantDivisor) :
    Section (divisorUnitCocycle R d) ≃ ToricSection R d where
  toFun σ := ⟨σ.onChart, σ.compatible⟩
  invFun σ := ⟨σ.onChart, σ.compatible⟩
  left_inv σ := by cases σ; rfl
  right_inv σ := by cases σ; rfl

omit [IsDomain R] in
theorem divisor_hasNonzeroSection_iff (d : InvariantDivisor) :
    (divisorUnitCocycle R d).HasNonzeroSection ↔ ∃ σ : ToricSection R d, σ.toTorus ≠ 0 := by
  constructor
  · rintro ⟨σ, i, h⟩
    let τ := divisorSectionEquiv d σ
    refine ⟨τ, fun hz => h ?_⟩
    apply sectionOnTorus_injective R d i (chartFacets i)
    change sectionOnTorus R d i _ (τ.onChart i) = _
    rw [τ.toTorus_onChart, hz, map_zero]
  · rintro ⟨σ, h⟩
    refine ⟨(divisorSectionEquiv d).symm σ, 0, fun hz => h ?_⟩
    change σ.onChart 0 = 0 at hz
    unfold ToricSection.toTorus
    rw [hz, map_zero]

omit [IsDomain R] in
theorem divisor_hasChartGenerators_iff (d : InvariantDivisor) :
    (divisorUnitCocycle R d).HasChartGenerators ↔ ∀ i, ∃ σ : ToricSection R d, σ.onChart i = 1 := by
  constructor
  · intro h i
    obtain ⟨σ, hs⟩ := h i
    exact ⟨divisorSectionEquiv d σ, hs⟩
  · intro h i
    obtain ⟨σ, hs⟩ := h i
    exact ⟨(divisorSectionEquiv d).symm σ, hs⟩

theorem hasNonzeroSection_iff_effective (c : ToricUnitCocycle R) :
    c.HasNonzeroSection ↔ ∃ e : InvariantDivisor, (∀ a, 0 ≤ e a) ∧ classCoordinates e = c.coordinates :=
  c.scalarGauge_invariantDivisor.hasNonzeroSection_iff.trans
    ((divisor_hasNonzeroSection_iff c.invariantDivisor).trans
      (ToricSection.exists_nonzero_iff_effective R c.invariantDivisor))

theorem hasNonzeroSection_iff_effectiveCoordinates (c : ToricUnitCocycle R) :
    c.HasNonzeroSection ↔
      0 ≤ (effectiveCoordinates c.coordinates).x ∧
      0 ≤ (effectiveCoordinates c.coordinates).y ∧ 0 ≤ (effectiveCoordinates c.coordinates).z :=
  c.hasNonzeroSection_iff_effective.trans (exists_effectiveRepresentative_iff c.coordinates)

theorem hasChartGenerators_iff_coordinates (c : ToricUnitCocycle R) :
    c.HasChartGenerators ↔ 0 ≤ c.coordinates.x ∧ 0 ≤ c.coordinates.y ∧ 0 ≤ c.coordinates.z :=
  c.scalarGauge_invariantDivisor.hasChartGenerators_iff.trans
    ((divisor_hasChartGenerators_iff c.invariantDivisor).trans
      (ToricSection.exists_one_on_each_chart_iff R c.invariantDivisor))

theorem hasChartGenerators_iff_wallDegrees (c : ToricUnitCocycle R) :
    c.HasChartGenerators ↔ ∀ w, 0 ≤ wallCombinationDegree R c.invariantDivisor w :=
  c.scalarGauge_invariantDivisor.hasChartGenerators_iff.trans
    ((divisor_hasChartGenerators_iff c.invariantDivisor).trans
      (ToricSection.exists_one_on_each_chart_iff_wallDegrees R c.invariantDivisor))

theorem scalarGauge_effectiveRepresentative (c : ToricUnitCocycle R) (hc : c.HasNonzeroSection) :
    c.ScalarGauge (divisorUnitCocycle R (effectiveRepresentative (effectiveCoordinates c.coordinates))) ∧
      ∀ a, 0 ≤ effectiveRepresentative (effectiveCoordinates c.coordinates) a := by
  refine ⟨(c.scalarGauge_iff_coordinates _).mpr ?_, (effectiveRepresentative_nonneg_iff _).mpr ?_⟩
  · rw [coordinates_divisor, classCoordinates_effectiveCoordinates]
  · exact c.hasNonzeroSection_iff_effectiveCoordinates.mp hc

end ToricUnitCocycle

end Uniruledness.AppendixA
