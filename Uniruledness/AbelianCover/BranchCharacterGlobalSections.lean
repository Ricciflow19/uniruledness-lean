import Uniruledness.AbelianCover.ExplicitBranchCharacterTransitions
import Uniruledness.AbelianCover.ToricStructureSections

/-!
# Only constant functions glue in the explicit character algebra
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (K : Type*) [CommRing K]

/-- Every regular Laurent coefficient of a section of a negative multiple
of H vanishes. -/
theorem negativeHToricSection_toTorus_eq_zero (k : ℤ) (hk : 0 < k)
    (s : ToricSection K (liftCoordinates ⟨0, 0, -k⟩)) : s.toTorus = 0 := by
  classical
  let d := liftCoordinates ⟨0, 0, -k⟩
  have hd (a : Fin 6) : d a ≤ 0 := by
    fin_cases a <;> simp [d, liftCoordinates, hk.le]
  have hSupp (m : Character) (hm : m ∈ s.toTorus.coeff.support) : False := by
    have h m₀ := s.weight_nonneg m hm m₀
    have hz : m = 0 := character_eq_zero_of_nonnegative_rayPairings m (by
      intro a
      have ha := h a
      have hda := hd a
      change 0 ≤ rayPairing a m + d a at ha
      omega)
    have hn := h 5
    simpa [hz, d, liftCoordinates, not_le.mpr hk] using hn
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro m
  have hm : s.toTorus.coeff m = 0 := by
    by_contra h
    exact hSupp m (Finsupp.mem_support_iff.mpr h)
  simpa using hm

private theorem toricSection_cast_onChart {d e : InvariantDivisor} (h : d = e)
    (s : ToricSection K d) (i : MaximalChart) :
    (h ▸ s : ToricSection K e).onChart i = s.onChart i := by
  cases h
  rfl

/-- In a compatible family, all nontrivial character coordinates vanish and
the trivial character is one ground-ring constant on every chart. -/
theorem hBranchChartFamily_coordinates_constant (x : HBranchChartFamily K) :
    ∃ c : K, ∀ i : MaximalChart,
      branchAlgebraCoordinates _ (x.onChart i) 0 = algebraMap K (ChartRing K (chartFacets i)) c ∧
      ∀ a : CoverCharacter, a ≠ 0 → branchAlgebraCoordinates _ (x.onChart i) a = 0 := by
  let σ := hBranchChartFamilyEquiv K x
  have hDeg : characterDegree 0 = 0 := by decide
  have hD₀ : branchCharacterDivisor 0 = 0 := by rw [branchCharacterDivisor, hDeg, zero_nsmul, neg_zero]
  let s₀ : ToricSection K (0 : InvariantDivisor) := hD₀ ▸ σ 0
  let c := s₀.toTorus.coeff 0
  refine ⟨c, ?_⟩
  intro i
  constructor
  · change (σ 0).onChart i = _
    rw [← toricSection_cast_onChart K hD₀ (σ 0) i]
    apply sectionOnTorus_injective K 0 i (chartFacets i)
    rw [s₀.toTorus_onChart, toricStructureSection_toTorus_constant]
    have hZero : divisorLocalCharacter (0 : InvariantDivisor) i = 0 :=
      divisorLocalCharacter_eq_of_zero_on_chart 0 i (fun _ _ => rfl)
    change AddMonoidAlgebra.single 0 c =
      sectionOnTorus K 0 i (chartFacets i) (AddMonoidAlgebra.single 0 c)
    simp [sectionWeight, hZero]
  · intro a ha
    have hk : 0 < (characterDegree a : ℤ) := by
      rcases characterDegree_eq_one_or_two a ha with h | h <;> rw [h] <;> decide
    let e := branchCharacterDivisor_eq_lift a
    let s : ToricSection K (liftCoordinates ⟨0, 0, -(characterDegree a : ℤ)⟩) := e ▸ σ a
    change (σ a).onChart i = 0
    rw [← toricSection_cast_onChart K e (σ a) i]
    apply sectionOnTorus_injective K _ i (chartFacets i)
    rw [s.toTorus_onChart, map_zero]
    exact negativeHToricSection_toTorus_eq_zero K _ hk s

end Uniruledness.AbelianCover
